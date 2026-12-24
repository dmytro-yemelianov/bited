//! The cleaning phase for the reference table (ADR 0024). The table holds the diff's
//! cells, which are derived from both inputs, so the job clears it through the cleanup
//! pool before it finishes. A table that is not fully cleared cannot finish the job,
//! and a refused step leaves the scan as it was.

use vdiff_contracts::coordinator::JobRef;
use vdiff_kernel::cleanup_cells::scrub_cells;
use vdiff_kernel::coordinator as kernel;

use crate::{JobCoordinator, WorkspaceFailure};

impl JobCoordinator {
    /// Enters the cleaning phase and borrows the reference table for a cell scan. Only
    /// a fully cleared table finishes the job.
    pub fn clean_reference(&mut self) -> Result<JobTableCleaning<'_>, WorkspaceFailure> {
        self.start_cleanup()?;
        let job = self.job;
        Ok(JobTableCleaning {
            table: self.pending.table.as_mut_slice(),
            next: 0,
            coordinator: &mut self.coordinator,
            job,
            budget_fault: None,
            reference_clean: &mut self.reference_clean,
        })
    }
}

/// The cleaning scan over the reference table. Each advance reserves from the cleanup
/// pool, clears cells and settles the cells actually cleared.
pub struct JobTableCleaning<'a> {
    table: &'a mut [usize],
    next: usize,
    coordinator: &'a mut kernel::Coordinator,
    job: JobRef,
    budget_fault: Option<vdiff_contracts::coordinator::CoordinatorError>,
    reference_clean: &'a mut bool,
}

impl<'a> JobTableCleaning<'a> {
    /// Cells in the table.
    pub fn len(&self) -> usize {
        self.table.len()
    }

    /// Cells cleared so far; the table is clean when this equals `len`.
    pub fn scrubbed(&self) -> usize {
        self.next
    }

    /// The cells as they stand, for inspection.
    pub fn cells(&self) -> &[usize] {
        &*self.table
    }

    /// Clears at most `requested` cells, within the cleanup pool, and settles the work
    /// used. A finished scan charges nothing.
    pub fn advance(mut self, requested: usize) -> (Result<usize, WorkspaceFailure>, Self) {
        if let Some(error) = self.budget_fault {
            return (Err(WorkspaceFailure::Coordinator(error)), self);
        }
        if self.next == self.table.len() {
            return (Ok(0), self);
        }
        let grant = match kernel::reserve(self.coordinator, self.job, requested, 1) {
            Ok(grant) => grant,
            Err(error) => return (Err(WorkspaceFailure::Coordinator(error)), self),
        };
        let (used, next) = scrub_cells(self.table, self.next, grant);
        self.next = next;
        match kernel::settle(self.coordinator, self.job, used) {
            Ok(()) => (Ok(used), self),
            Err(error) => {
                self.budget_fault = Some(error);
                (Err(WorkspaceFailure::Coordinator(error)), self)
            }
        }
    }

    /// Leaves the cleaning phase only when every cell is cleared. An incomplete scan or
    /// a latched budget fault returns the scan unchanged.
    pub fn finish(self) -> Result<(), (WorkspaceFailure, Self)> {
        if let Some(error) = self.budget_fault {
            return Err((WorkspaceFailure::Coordinator(error), self));
        }
        if self.next < self.table.len() {
            return Err((WorkspaceFailure::CleanupIncomplete, self));
        }
        match kernel::finish(self.coordinator, self.job) {
            Ok(()) => {
                *self.reference_clean = true;
                Ok(())
            }
            Err(error) => Err((WorkspaceFailure::Coordinator(error), self)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vdiff_contracts::coordinator::Phase;
    use vdiff_contracts::initialization::InitOutcome;
    use vdiff_contracts::slicing::DiffOutcome;
    use vdiff_contracts::workspace::WorkspaceLimits;

    fn job() -> JobRef {
        JobRef {
            job: 7,
            request: 3,
            generation: 1,
        }
    }

    fn limits() -> WorkspaceLimits {
        WorkspaceLimits {
            cells: 100,
            spans: 20,
            bytes: 4096,
        }
    }

    /// Admits, initializes and diffs the inputs to completion, so the reference table
    /// holds the diff's cells, and leaves the job in the diffing phase.
    fn diffed(source: &[u8], target: &[u8], cleanup: usize) -> JobCoordinator {
        let mut job =
            JobCoordinator::admit(job(), source.len(), target.len(), limits(), 5000, cleanup)
                .unwrap_or_else(|_| panic!("admit"));
        loop {
            let report = job
                .initialize(usize::MAX)
                .unwrap_or_else(|_| panic!("initialize"));
            match report.outcome {
                InitOutcome::Yield => {}
                InitOutcome::Complete => break,
                InitOutcome::Failed => panic!("initialization failed"),
            }
        }
        job.enter_diffing().unwrap_or_else(|_| panic!("diffing"));
        let mut execution = job
            .start_diffing(source, target)
            .unwrap_or_else(|_| panic!("start diffing"));
        loop {
            let (report, next) = execution.advance(usize::MAX);
            execution = next;
            match report.unwrap_or_else(|_| panic!("diff advance")).outcome {
                DiffOutcome::Yield => {}
                DiffOutcome::Complete(_) => break,
                DiffOutcome::Failed(_) => panic!("diff failed"),
            }
        }
        drop(execution.into_candidate());
        job
    }

    /// The table is cleared through the cleanup pool, one charge per cell, and the job
    /// finishes only after every cell is cleared. A partial scan cannot finish.
    #[test]
    fn the_table_is_cleared_through_the_pool_and_finishes_the_job() {
        let mut job = diffed(b"abc", b"abd", 100);
        let mut cleaning = job.clean_reference().unwrap_or_else(|_| panic!("clean"));
        let cells = cleaning.len();
        assert!(
            cleaning.cells().iter().any(|c| *c != 0),
            "the diff left nonzero cells"
        );
        let (report, next) = cleaning.advance(4);
        cleaning = next;
        assert_eq!(report.unwrap_or_else(|_| panic!("first")), 4);
        assert_eq!(cleaning.scrubbed(), 4);
        let (error, mut cleaning) = match cleaning.finish() {
            Err(refusal) => refusal,
            Ok(()) => panic!("an incomplete table cannot finish"),
        };
        assert!(matches!(error, WorkspaceFailure::CleanupIncomplete));
        let (report, next) = cleaning.advance(usize::MAX);
        cleaning = next;
        assert_eq!(report.unwrap_or_else(|_| panic!("rest")), cells - 4);
        assert!(
            cleaning.cells().iter().all(|c| *c == 0),
            "every cell is cleared"
        );
        assert!(
            cleaning.finish().is_ok(),
            "a cleared table finishes the job"
        );
        assert!(matches!(job.snapshot().phase, Phase::Done));
        assert_eq!(
            job.snapshot().fuel.cleanup,
            100 - cells,
            "one charge per cleared cell"
        );
    }

    /// A cleanup pool smaller than the table stops the scan with a typed refusal, and
    /// the job does not finish.
    #[test]
    fn a_cleanup_pool_smaller_than_the_table_refuses_to_finish() {
        let mut job = diffed(b"abc", b"abd", 4);
        let mut cleaning = job.clean_reference().unwrap_or_else(|_| panic!("clean"));
        let cells = cleaning.len();
        assert!(cells > 4, "the table is larger than the pool");
        let (report, next) = cleaning.advance(usize::MAX);
        cleaning = next;
        assert_eq!(report.unwrap_or_else(|_| panic!("first")), 4);
        let (report, next) = cleaning.advance(usize::MAX);
        cleaning = next;
        assert!(matches!(report, Err(WorkspaceFailure::Coordinator(_))));
        assert_eq!(cleaning.scrubbed(), 4, "the refused step cleared nothing");
        // A refused reservation is not a latched fault, so the scan is simply incomplete.
        assert!(matches!(
            cleaning.finish(),
            Err((WorkspaceFailure::CleanupIncomplete, _))
        ));
        assert!(matches!(job.snapshot().phase, Phase::Cleaning));
    }

    #[test]
    fn a_byte_scan_cannot_finish_with_a_dirty_reference_table() {
        for length in [0, 3] {
            let mut job = diffed(b"abc", b"abd", 100);
            let table = job.pending.table.clone();
            assert!(table.iter().any(|cell| *cell != 0));
            let mut buffer = vec![0xa5; length];
            let scan = job
                .clean(&mut buffer)
                .unwrap_or_else(|_| panic!("byte scan"));
            let (used, scan) = scan.advance(usize::MAX);
            assert_eq!(used.ok(), Some(length));
            assert!(matches!(
                scan.finish(),
                Err((WorkspaceFailure::CleanupIncomplete, _))
            ));
            assert!(matches!(job.snapshot().phase, Phase::Cleaning));
            assert_eq!(job.snapshot().fuel.cleanup, 100 - length);
            assert_eq!(job.pending.table, table);
            assert!(buffer.iter().all(|byte| *byte == 0));

            let scan = job
                .clean_reference()
                .unwrap_or_else(|_| panic!("table scan"));
            let (used, scan) = scan.advance(usize::MAX);
            assert_eq!(used.ok(), Some(table.len()));
            assert!(scan.finish().is_ok());
            assert!(matches!(job.snapshot().phase, Phase::Done));
            assert!(job.pending.table.iter().all(|cell| *cell == 0));
        }
    }

    #[test]
    fn a_partial_table_scan_cannot_be_finished_through_a_byte_scan() {
        let mut job = diffed(b"abc", b"abd", 100);
        let scan = job
            .clean_reference()
            .unwrap_or_else(|_| panic!("table scan"));
        let (used, scan) = scan.advance(4);
        assert_eq!(used.ok(), Some(4));
        drop(scan);
        assert!(job.pending.table.iter().any(|cell| *cell != 0));
        assert!(matches!(
            job.clean(&mut [])
                .unwrap_or_else(|_| panic!("byte scan"))
                .finish(),
            Err((WorkspaceFailure::CleanupIncomplete, _))
        ));
        assert!(matches!(job.snapshot().phase, Phase::Cleaning));
        assert_eq!(job.snapshot().fuel.cleanup, 96);
    }
}
