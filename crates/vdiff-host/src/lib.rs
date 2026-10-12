//! Native allocation/orchestration, outside the extracted computational core.
#![forbid(unsafe_code)]

use vdiff_check::plan::{validate, ValidatedPlan};
use vdiff_contracts::diff::DiffError;
use vdiff_contracts::fuel::{FuelError, FuelSnapshot};
use vdiff_contracts::initialization::{InitOutcome, InitReport, InitializationSink};
use vdiff_contracts::plan::{PlanError, PolicyId};
use vdiff_contracts::slicing::{DiffOutcome, DiffReport};
use vdiff_contracts::span::{Kind, Span};
use vdiff_contracts::workspace::{
    ReferenceStorage, StorageError, WorkspaceLayout, WorkspaceLimits,
};
use vdiff_engine::sliced;
use vdiff_kernel::workspace::reference_storage;
use vdiff_kernel::{fuel, initialization};

pub enum WorkspaceFailure {
    Admission(StorageError),
    Allocation,
    Initialization,
    InputLengths,
    Engine(DiffError),
    Plan(PlanError),
    Fuel(FuelError),
    CleanupPhase,
}

/// Reserved, private buffers. Only completed preparation can expose a workspace.
pub struct PendingWorkspace {
    source_len: usize,
    target_len: usize,
    storage: ReferenceStorage,
    table: Vec<usize>,
    spans: Vec<Span>,
    initialization: initialization::Initialization,
    budget_fault: Option<FuelError>,
}

/// Private initialized buffers bound to admitted input lengths.
pub struct ReferenceWorkspace {
    source_len: usize,
    target_len: usize,
    storage: ReferenceStorage,
    table: Vec<usize>,
    spans: Vec<Span>,
}

fn native_layout() -> WorkspaceLayout {
    WorkspaceLayout {
        cell_bytes: size_of::<usize>(),
        span_bytes: size_of::<Span>(),
        allocation_max: isize::MAX as usize,
    }
}

// A private seam exercises both allocator failures without exhausting memory.
trait Reserve {
    fn reserve<T>(&mut self, buffer: &mut Vec<T>, count: usize) -> Result<(), ()>;
}

struct SystemReserve;
impl Reserve for SystemReserve {
    fn reserve<T>(&mut self, buffer: &mut Vec<T>, count: usize) -> Result<(), ()> {
        buffer.try_reserve_exact(count).map_err(|_| ())
    }
}

struct BufferSink<'a> {
    table: &'a mut Vec<usize>,
    spans: &'a mut Vec<Span>,
    cells_limit: usize,
    spans_limit: usize,
}

impl InitializationSink for BufferSink<'_> {
    fn push_cell(&mut self) -> bool {
        if self.table.len() >= self.cells_limit || self.table.len() >= self.table.capacity() {
            return false;
        }
        self.table.push(0);
        true
    }

    fn push_span(&mut self) -> bool {
        if self.spans.len() >= self.spans_limit || self.spans.len() >= self.spans.capacity() {
            return false;
        }
        self.spans.push(Span {
            kind: Kind::Keep,
            len: 0,
        });
        true
    }
}

fn computation_grant(
    ledger: &mut fuel::Ledger,
    requested: usize,
) -> Result<usize, WorkspaceFailure> {
    if fuel::snapshot(ledger).cleaning {
        return Err(WorkspaceFailure::CleanupPhase);
    }
    fuel::reserve(ledger, requested, 1).map_err(WorkspaceFailure::Fuel)
}

impl PendingWorkspace {
    fn with_reserver<R: Reserve>(
        n: usize,
        m: usize,
        limits: WorkspaceLimits,
        reserve: &mut R,
    ) -> Result<Self, WorkspaceFailure> {
        let storage = reference_storage(n, m, native_layout(), limits)
            .map_err(WorkspaceFailure::Admission)?;
        let mut table = Vec::new();
        reserve
            .reserve(&mut table, storage.cells)
            .map_err(|_| WorkspaceFailure::Allocation)?;
        let mut spans = Vec::new();
        reserve
            .reserve(&mut spans, storage.spans)
            .map_err(|_| WorkspaceFailure::Allocation)?;
        Ok(Self {
            source_len: n,
            target_len: m,
            storage,
            table,
            spans,
            initialization: initialization::start(storage.cells, storage.spans),
            budget_fault: None,
        })
    }

    pub fn storage(&self) -> ReferenceStorage {
        self.storage
    }

    /// One push per unit. Both capacity and admitted request bound every push.
    pub fn initialize(&mut self, grant: usize) -> InitReport {
        if self.budget_fault.is_some() {
            return InitReport {
                work_used: 0,
                outcome: InitOutcome::Failed,
            };
        }
        let mut sink = BufferSink {
            table: &mut self.table,
            spans: &mut self.spans,
            cells_limit: self.storage.cells,
            spans_limit: self.storage.spans,
        };
        initialization::advance(&mut self.initialization, &mut sink, grant)
    }

    /// Reuse the caller's existing ledger; no budget is created or replenished.
    pub fn initialize_budgeted(
        &mut self,
        ledger: &mut fuel::Ledger,
        requested: usize,
    ) -> Result<InitReport, WorkspaceFailure> {
        if let Some(error) = self.budget_fault {
            return Err(WorkspaceFailure::Fuel(error));
        }
        let status = initialization::outcome(&self.initialization);
        if !matches!(status, InitOutcome::Yield) {
            return Ok(InitReport {
                work_used: 0,
                outcome: status,
            });
        }
        let grant = computation_grant(ledger, requested)?;
        let report = self.initialize(grant);
        if let Err(error) = fuel::settle(ledger, report.work_used) {
            self.budget_fault = Some(error);
            return Err(WorkspaceFailure::Fuel(error));
        }
        Ok(report)
    }

    /// An incomplete or failed preparation retains ownership for recovery.
    pub fn into_workspace(self) -> Result<ReferenceWorkspace, Self> {
        if self.budget_fault.is_some()
            || !matches!(
                initialization::outcome(&self.initialization),
                InitOutcome::Complete
            )
            || self.table.len() != self.storage.cells
            || self.spans.len() != self.storage.spans
        {
            return Err(self);
        }
        Ok(ReferenceWorkspace {
            source_len: self.source_len,
            target_len: self.target_len,
            storage: self.storage,
            table: self.table,
            spans: self.spans,
        })
    }
}

impl ReferenceWorkspace {
    /// Reserve admitted capacity without initializing it.
    pub fn reserve(
        n: usize,
        m: usize,
        limits: WorkspaceLimits,
    ) -> Result<PendingWorkspace, WorkspaceFailure> {
        PendingWorkspace::with_reserver(n, m, limits, &mut SystemReserve)
    }

    /// Synchronous low-level convenience, driven by the same initializer.
    /// A job with a cumulative ledger uses reserve/initialize_budgeted instead.
    pub fn new(n: usize, m: usize, limits: WorkspaceLimits) -> Result<Self, WorkspaceFailure> {
        Self::with_reserver(n, m, limits, &mut SystemReserve)
    }

    fn with_reserver<R: Reserve>(
        n: usize,
        m: usize,
        limits: WorkspaceLimits,
        reserve: &mut R,
    ) -> Result<Self, WorkspaceFailure> {
        let mut pending = PendingWorkspace::with_reserver(n, m, limits, reserve)?;
        loop {
            match pending.initialize(usize::MAX).outcome {
                InitOutcome::Yield => {}
                InitOutcome::Failed => return Err(WorkspaceFailure::Initialization),
                InitOutcome::Complete => {
                    return pending
                        .into_workspace()
                        .map_err(|_| WorkspaceFailure::Initialization)
                }
            }
        }
    }

    pub fn storage(&self) -> ReferenceStorage {
        self.storage
    }

    fn start<'a>(
        &'a mut self,
        source: &'a [u8],
        target: &'a [u8],
    ) -> Result<sliced::Session<'a>, WorkspaceFailure> {
        if source.len() != self.source_len || target.len() != self.target_len {
            return Err(WorkspaceFailure::InputLengths);
        }
        sliced::start(source, target, &mut self.table, &mut self.spans)
            .map_err(WorkspaceFailure::Engine)
    }

    pub fn start_budgeted<'a>(
        &'a mut self,
        source: &'a [u8],
        target: &'a [u8],
        ledger: &'a mut fuel::Ledger,
    ) -> Result<ReferenceExecution<'a>, WorkspaceFailure> {
        let budget = fuel::snapshot(ledger);
        if budget.cleaning {
            return Err(WorkspaceFailure::CleanupPhase);
        }
        if budget.active {
            return Err(WorkspaceFailure::Fuel(FuelError::ActiveGrant));
        }
        Ok(ReferenceExecution {
            session: self.start(source, target)?,
            source,
            target,
            ledger,
            latest: DiffOutcome::Yield,
            budget_fault: None,
        })
    }

    /// Synchronous compatibility path. Strict checking is not yet sliced.
    pub fn run<'a>(
        &'a mut self,
        source: &'a [u8],
        target: &'a [u8],
    ) -> Result<ValidatedPlan<'a>, WorkspaceFailure> {
        let mut session = self.start(source, target)?;
        loop {
            let (report, next) = sliced::advance(session, usize::MAX);
            session = next;
            match report.outcome {
                DiffOutcome::Yield => {}
                DiffOutcome::Failed(e) => return Err(WorkspaceFailure::Engine(e)),
                DiffOutcome::Complete(_) => break,
            }
        }
        let spans = sliced::into_output(session).ok_or(WorkspaceFailure::Initialization)?;
        validate(source, target, spans, PolicyId::DpDeleteFirstV1).map_err(WorkspaceFailure::Plan)
    }
}

/// The workspace stays with its owner; execution borrows it and the same budget.
pub struct ReferenceExecution<'a> {
    session: sliced::Session<'a>,
    source: &'a [u8],
    target: &'a [u8],
    ledger: &'a mut fuel::Ledger,
    latest: DiffOutcome,
    budget_fault: Option<FuelError>,
}

impl<'a> ReferenceExecution<'a> {
    pub fn fuel_snapshot(&self) -> FuelSnapshot {
        fuel::snapshot(self.ledger)
    }

    pub fn advance(mut self, requested: usize) -> (Result<DiffReport, WorkspaceFailure>, Self) {
        if let Some(error) = self.budget_fault {
            return (Err(WorkspaceFailure::Fuel(error)), self);
        }
        if !matches!(self.latest, DiffOutcome::Yield) {
            let report = DiffReport {
                work_used: 0,
                outcome: self.latest,
            };
            return (Ok(report), self);
        }
        let grant = match computation_grant(self.ledger, requested) {
            Ok(grant) => grant,
            Err(error) => return (Err(error), self),
        };
        let (report, session) = sliced::advance(self.session, grant);
        self.session = session;
        // Settlement precedes observing/returning completion or failure.
        match fuel::settle(self.ledger, report.work_used) {
            Ok(()) => {
                self.latest = report.outcome;
                (Ok(report), self)
            }
            Err(error) => {
                self.budget_fault = Some(error);
                (Err(WorkspaceFailure::Fuel(error)), self)
            }
        }
    }

    /// Consuming incomplete execution cancels it without exposing partial spans.
    /// The candidate carries its input binding and the existing exclusive ledger.
    pub fn into_candidate(self) -> Option<ReferenceCandidate<'a>> {
        if self.budget_fault.is_some() {
            return None;
        }
        let spans = sliced::into_output(self.session)?;
        Some(ReferenceCandidate {
            source: self.source,
            target: self.target,
            spans,
            ledger: self.ledger,
        })
    }
}

/// Candidate data, not a validated plan or publication authority.
pub struct ReferenceCandidate<'a> {
    source: &'a [u8],
    target: &'a [u8],
    spans: &'a [Span],
    ledger: &'a mut fuel::Ledger,
}

impl<'a> ReferenceCandidate<'a> {
    pub fn into_parts(self) -> (&'a [u8], &'a [u8], &'a [Span], &'a mut fuel::Ledger) {
        (self.source, self.target, self.spans, self.ledger)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct FaultReserve {
        fail_at: usize,
        calls: usize,
    }
    impl Reserve for FaultReserve {
        fn reserve<T>(&mut self, buffer: &mut Vec<T>, count: usize) -> Result<(), ()> {
            self.calls += 1;
            if self.calls == self.fail_at {
                Err(())
            } else {
                SystemReserve.reserve(buffer, count)
            }
        }
    }

    fn limits() -> WorkspaceLimits {
        WorkspaceLimits {
            cells: 100,
            spans: 20,
            bytes: 4096,
        }
    }

    #[test]
    fn admission_precedes_both_allocations() {
        let mut reserve = FaultReserve {
            fail_at: 1,
            calls: 0,
        };
        for (n, m, limits) in [
            (
                2,
                2,
                WorkspaceLimits {
                    cells: 8,
                    ..limits()
                },
            ),
            (
                2,
                2,
                WorkspaceLimits {
                    spans: 3,
                    ..limits()
                },
            ),
            (
                2,
                2,
                WorkspaceLimits {
                    bytes: 1,
                    ..limits()
                },
            ),
            (usize::MAX, 0, limits()),
        ] {
            assert!(matches!(
                ReferenceWorkspace::with_reserver(n, m, limits, &mut reserve),
                Err(WorkspaceFailure::Admission(_))
            ));
            assert_eq!(reserve.calls, 0);
        }
    }

    #[test]
    fn either_allocation_can_fail_without_returning_a_workspace() {
        for fail_at in [1, 2] {
            let mut reserve = FaultReserve { fail_at, calls: 0 };
            assert!(matches!(
                ReferenceWorkspace::with_reserver(2, 2, limits(), &mut reserve),
                Err(WorkspaceFailure::Allocation)
            ));
            assert_eq!(reserve.calls, fail_at);
        }
    }

    #[test]
    fn actual_layout_exact_budget_and_reuse() {
        for (source, target) in [
            (b"".as_slice(), b"".as_slice()),
            (b"ab", b"bb"),
            (b"", b"insert"),
            (b"delete", b""),
        ] {
            let cells = (source.len() + 1) * (target.len() + 1);
            let spans = source.len() + target.len();
            let bytes = cells * size_of::<usize>() + spans * size_of::<Span>();
            let limit = WorkspaceLimits {
                cells,
                spans,
                bytes,
            };
            let mut w = ReferenceWorkspace::new(source.len(), target.len(), limit)
                .unwrap_or_else(|_| panic!("exact admission"));
            assert_eq!(
                (w.storage().cells, w.storage().spans, w.storage().bytes),
                (cells, spans, bytes)
            );
            let before = (
                w.table.as_ptr(),
                w.table.capacity(),
                w.spans.as_ptr(),
                w.spans.capacity(),
            );
            for _ in 0..2 {
                let plan = w.run(source, target).unwrap_or_else(|_| panic!("run"));
                assert_eq!(plan.source(), source);
                assert_eq!(plan.target(), target);
                assert!(matches!(plan.policy(), PolicyId::DpDeleteFirstV1));
            }
            assert_eq!(
                before,
                (
                    w.table.as_ptr(),
                    w.table.capacity(),
                    w.spans.as_ptr(),
                    w.spans.capacity()
                )
            );
            assert!(matches!(
                ReferenceWorkspace::new(
                    source.len(),
                    target.len(),
                    WorkspaceLimits {
                        bytes: bytes - 1,
                        ..limit
                    }
                ),
                Err(WorkspaceFailure::Admission(StorageError::ByteLimit))
            ));
        }
    }

    #[test]
    fn mismatched_input_lengths_preserve_buffers() {
        let mut w = ReferenceWorkspace::new(2, 2, limits()).unwrap_or_else(|_| panic!("new"));
        w.table.fill(123);
        for (source, target) in [(b"a".as_slice(), b"bb".as_slice()), (b"aa", b"b")] {
            assert!(matches!(
                w.run(source, target),
                Err(WorkspaceFailure::InputLengths)
            ));
            assert!(w.table.iter().all(|&x| x == 123));
            assert!(w.spans.iter().all(|s| s.len == 0));
        }
        assert!(w.run(b"aa", b"bb").is_ok());
    }
}

#[cfg(test)]
mod preparation_tests {
    use super::*;

    fn limits() -> WorkspaceLimits {
        WorkspaceLimits {
            cells: 100,
            spans: 20,
            bytes: 4096,
        }
    }

    fn snapshot(s: FuelSnapshot) -> (usize, usize, usize, bool, bool) {
        (s.computation, s.cleanup, s.grant, s.active, s.cleaning)
    }

    fn init_outcome(o: InitOutcome) -> u8 {
        match o {
            InitOutcome::Yield => 0,
            InitOutcome::Complete => 1,
            InitOutcome::Failed => 2,
        }
    }

    #[test]
    fn reservation_is_empty_and_every_step_initializes_exactly_one_slot() {
        let pending =
            ReferenceWorkspace::reserve(2, 2, limits()).unwrap_or_else(|_| panic!("reserve"));
        assert_eq!((pending.table.len(), pending.spans.len()), (0, 0));
        let mut pending = match pending.into_workspace() {
            Err(p) => p,
            Ok(_) => panic!("premature readiness"),
        };
        let buffers = (
            pending.table.as_ptr(),
            pending.table.capacity(),
            pending.spans.as_ptr(),
            pending.spans.capacity(),
        );
        let zero = pending.initialize(0);
        assert_eq!((zero.work_used, init_outcome(zero.outcome)), (0, 0));
        for done in 1usize..=13 {
            let report = pending.initialize(1);
            assert_eq!(report.work_used, 1);
            assert_eq!(init_outcome(report.outcome), u8::from(done == 13));
            assert_eq!(
                (pending.table.len(), pending.spans.len()),
                (done.min(9), done.saturating_sub(9))
            );
            assert!(pending.table.iter().all(|v| *v == 0));
            assert!(pending
                .spans
                .iter()
                .all(|s| s.len == 0 && matches!(s.kind, Kind::Keep)));
            assert_eq!(
                buffers,
                (
                    pending.table.as_ptr(),
                    pending.table.capacity(),
                    pending.spans.as_ptr(),
                    pending.spans.capacity()
                )
            );
        }
        let report = pending.initialize(usize::MAX);
        assert_eq!((report.work_used, init_outcome(report.outcome)), (0, 1));
        let mut ready = pending.into_workspace().unwrap_or_else(|_| panic!("ready"));
        assert!(ready.run(b"ab", b"bb").is_ok());
    }

    #[test]
    fn insufficient_physical_capacity_latches_before_any_growth() {
        for fail_cells in [true, false] {
            let mut pending =
                ReferenceWorkspace::reserve(1, 0, limits()).unwrap_or_else(|_| panic!("reserve"));
            if fail_cells {
                pending.table = Vec::new();
            } else {
                pending.spans = Vec::new();
            }
            let before = (pending.table.capacity(), pending.spans.capacity());
            let report = pending.initialize(100);
            assert_eq!(
                (report.work_used, init_outcome(report.outcome)),
                (if fail_cells { 1 } else { 3 }, 2)
            );
            assert_eq!(
                (pending.table.len(), pending.spans.len()),
                (if fail_cells { 0 } else { 2 }, 0)
            );
            let report = pending.initialize(100);
            assert_eq!((report.work_used, init_outcome(report.outcome)), (0, 2));
            assert_eq!(before, (pending.table.capacity(), pending.spans.capacity()));
            assert!(pending.into_workspace().is_err());
        }
    }

    #[test]
    fn one_ledger_covers_preparation_and_dp_without_replenishment() {
        let mut budget = fuel::new_ledger(29, 4).unwrap_or_else(|_| panic!("budget"));
        let mut pending =
            ReferenceWorkspace::reserve(2, 2, limits()).unwrap_or_else(|_| panic!("reserve"));
        let mut init_work = 0;
        for request in [0, 2, 5, 100] {
            let report = pending
                .initialize_budgeted(&mut budget, request)
                .unwrap_or_else(|_| panic!("initialize"));
            init_work += report.work_used;
            assert_eq!(
                snapshot(fuel::snapshot(&budget)),
                (25 - init_work, 4, 0, false, false)
            );
        }
        assert_eq!(init_work, 13);
        let report = pending
            .initialize_budgeted(&mut budget, usize::MAX)
            .unwrap_or_else(|_| panic!("terminal init"));
        assert_eq!((report.work_used, init_outcome(report.outcome)), (0, 1));
        let mut ready = pending.into_workspace().unwrap_or_else(|_| panic!("ready"));
        let mut execution = ready
            .start_budgeted(b"ab", b"bb", &mut budget)
            .unwrap_or_else(|_| panic!("start"));
        let mut diff_work = 0;
        for request in [0, 3, 2, 100] {
            let (report, next) = execution.advance(request);
            execution = next;
            let report = report.unwrap_or_else(|_| panic!("advance"));
            diff_work += report.work_used;
            assert_eq!(
                snapshot(execution.fuel_snapshot()),
                (12 - diff_work, 4, 0, false, false)
            );
        }
        assert_eq!(diff_work, 12);
        let (report, execution) = execution.advance(usize::MAX);
        let report = report.unwrap_or_else(|_| panic!("terminal diff"));
        assert_eq!(report.work_used, 0);
        assert!(matches!(report.outcome, DiffOutcome::Complete(3)));
        let candidate = execution
            .into_candidate()
            .unwrap_or_else(|| panic!("candidate"));
        let (source, target, spans, budget) = candidate.into_parts();
        assert_eq!((source, target), (b"ab".as_slice(), b"bb".as_slice()));
        assert!(validate(source, target, spans, PolicyId::DpDeleteFirstV1).is_ok());
        assert_eq!(snapshot(fuel::snapshot(budget)), (0, 4, 0, false, false));
        assert!(fuel::start_cleanup(budget).is_ok());
        assert_eq!(snapshot(fuel::snapshot(budget)), (0, 4, 0, false, true));
    }

    #[test]
    fn exhaustion_zero_requests_and_cleanup_preserve_pending_buffers() {
        let mut budget = fuel::new_ledger(7, 2).unwrap_or_else(|_| panic!("budget"));
        let mut pending =
            ReferenceWorkspace::reserve(2, 2, limits()).unwrap_or_else(|_| panic!("reserve"));
        let first = pending
            .initialize_budgeted(&mut budget, 2)
            .unwrap_or_else(|_| panic!("first"));
        let second = pending
            .initialize_budgeted(&mut budget, 100)
            .unwrap_or_else(|_| panic!("second"));
        assert_eq!((first.work_used, second.work_used), (2, 3));
        assert_eq!((pending.table.len(), pending.spans.len()), (5, 0));
        let before = snapshot(fuel::snapshot(&budget));
        assert!(matches!(
            pending.initialize_budgeted(&mut budget, 1),
            Err(WorkspaceFailure::Fuel(FuelError::Exhausted))
        ));
        assert_eq!(snapshot(fuel::snapshot(&budget)), before);
        let zero = pending
            .initialize_budgeted(&mut budget, 0)
            .unwrap_or_else(|_| panic!("zero"));
        assert_eq!((zero.work_used, init_outcome(zero.outcome)), (0, 0));
        assert!(fuel::start_cleanup(&mut budget).is_ok());
        assert!(matches!(
            pending.initialize_budgeted(&mut budget, 1),
            Err(WorkspaceFailure::CleanupPhase)
        ));
        assert_eq!(snapshot(fuel::snapshot(&budget)), (0, 2, 0, false, true));
        assert_eq!((pending.table.len(), pending.spans.len()), (5, 0));
        assert!(pending.into_workspace().is_err());
    }

    #[test]
    fn exhausted_diff_never_exposes_partial_candidates() {
        let mut ready = ReferenceWorkspace::new(2, 2, limits()).unwrap_or_else(|_| panic!("new"));
        let mut budget = fuel::new_ledger(2, 1).unwrap_or_else(|_| panic!("budget"));
        let execution = ready
            .start_budgeted(b"ab", b"bb", &mut budget)
            .unwrap_or_else(|_| panic!("start"));
        let (report, execution) = execution.advance(10);
        let report = report.unwrap_or_else(|_| panic!("first"));
        assert_eq!(report.work_used, 1);
        assert!(matches!(report.outcome, DiffOutcome::Yield));
        let before = snapshot(execution.fuel_snapshot());
        let (report, execution) = execution.advance(1);
        assert!(matches!(
            report,
            Err(WorkspaceFailure::Fuel(FuelError::Exhausted))
        ));
        assert_eq!(snapshot(execution.fuel_snapshot()), before);
        assert!(execution.into_candidate().is_none());
        assert_eq!(snapshot(fuel::snapshot(&budget)), (0, 1, 0, false, false));
    }

    #[test]
    fn active_or_cleanup_ledgers_cannot_start_computation() {
        let mut ready = ReferenceWorkspace::new(0, 0, limits()).unwrap_or_else(|_| panic!("new"));
        let mut budget = fuel::new_ledger(3, 1).unwrap_or_else(|_| panic!("budget"));
        assert!(fuel::reserve(&mut budget, 1, 1).is_ok());
        assert!(matches!(
            ready.start_budgeted(b"", b"", &mut budget),
            Err(WorkspaceFailure::Fuel(FuelError::ActiveGrant))
        ));
        assert!(fuel::settle(&mut budget, 0).is_ok());
        assert!(fuel::start_cleanup(&mut budget).is_ok());
        assert!(matches!(
            ready.start_budgeted(b"", b"", &mut budget),
            Err(WorkspaceFailure::CleanupPhase)
        ));
        assert_eq!(snapshot(fuel::snapshot(&budget)), (2, 1, 0, false, true));
    }

    #[test]
    fn admitted_limit_binds_before_surplus_capacity() {
        let mut pending =
            ReferenceWorkspace::reserve(1, 1, limits()).unwrap_or_else(|_| panic!("reserve"));
        assert_eq!((pending.storage().cells, pending.storage().spans), (4, 2));
        // Surplus physical capacity beyond the admitted request.
        pending.table.reserve(10);
        pending.spans.reserve(10);
        assert!(pending.table.capacity() > 4);
        assert!(pending.spans.capacity() > 2);
        let report = pending.initialize(usize::MAX);
        assert_eq!((report.work_used, init_outcome(report.outcome)), (6, 1));
        // The admitted request, not the physical capacity, bounds every push.
        assert_eq!((pending.table.len(), pending.spans.len()), (4, 2));
        let report = pending.initialize(usize::MAX);
        assert_eq!((report.work_used, init_outcome(report.outcome)), (0, 1));
        let mut ready = pending.into_workspace().unwrap_or_else(|_| panic!("ready"));
        assert!(ready.run(b"a", b"b").is_ok());
    }

    #[test]
    fn failed_preparation_report_settles_actual_work() {
        let mut budget = fuel::new_ledger(10, 2).unwrap_or_else(|_| panic!("budget"));
        let mut pending =
            ReferenceWorkspace::reserve(1, 1, limits()).unwrap_or_else(|_| panic!("reserve"));
        let first = pending
            .initialize_budgeted(&mut budget, 3)
            .unwrap_or_else(|_| panic!("first"));
        assert_eq!((first.work_used, init_outcome(first.outcome)), (3, 0));
        assert_eq!(snapshot(fuel::snapshot(&budget)), (5, 2, 0, false, false));
        // The provider rejects the next cell; the failed attempt is still charged.
        pending.table = Vec::new();
        let failed = pending
            .initialize_budgeted(&mut budget, 5)
            .unwrap_or_else(|_| panic!("failed"));
        assert_eq!((failed.work_used, init_outcome(failed.outcome)), (1, 2));
        assert_eq!(snapshot(fuel::snapshot(&budget)), (4, 2, 0, false, false));
        // Failure is latched: terminal calls charge nothing and expose no workspace.
        let again = pending
            .initialize_budgeted(&mut budget, 5)
            .unwrap_or_else(|_| panic!("again"));
        assert_eq!((again.work_used, init_outcome(again.outcome)), (0, 2));
        assert_eq!(snapshot(fuel::snapshot(&budget)), (4, 2, 0, false, false));
        assert!(pending.into_workspace().is_err());
        // The protected cleanup pool is untouched.
        assert!(fuel::start_cleanup(&mut budget).is_ok());
        assert_eq!(snapshot(fuel::snapshot(&budget)), (4, 2, 0, false, true));
    }

    #[test]
    fn failed_engine_report_settles_actual_work() {
        let mut ready = ReferenceWorkspace::new(2, 2, limits()).unwrap_or_else(|_| panic!("new"));
        // Force output-capacity failure on the first traceback transition.
        ready.spans.truncate(0);
        let mut budget = fuel::new_ledger(40, 2).unwrap_or_else(|_| panic!("budget"));
        let mut execution = ready
            .start_budgeted(b"ab", b"bb", &mut budget)
            .unwrap_or_else(|_| panic!("start"));
        let (report, next) = execution.advance(usize::MAX);
        execution = next;
        let report = report.unwrap_or_else(|_| panic!("advance"));
        // Nine cell units plus the charged failing transition.
        assert_eq!(report.work_used, 10);
        assert!(matches!(
            report.outcome,
            DiffOutcome::Failed(DiffError::OutputCapacity)
        ));
        assert_eq!(
            snapshot(execution.fuel_snapshot()),
            (28, 2, 0, false, false)
        );
        // The failed report settled; repeated terminal calls charge nothing.
        let (report, execution) = execution.advance(usize::MAX);
        let report = report.unwrap_or_else(|_| panic!("terminal"));
        assert_eq!(report.work_used, 0);
        assert!(matches!(report.outcome, DiffOutcome::Failed(_)));
        assert_eq!(
            snapshot(execution.fuel_snapshot()),
            (28, 2, 0, false, false)
        );
        assert!(execution.into_candidate().is_none());
        assert_eq!(snapshot(fuel::snapshot(&budget)), (28, 2, 0, false, false));
    }

    #[test]
    fn tampered_readiness_and_latched_faults_are_rejected() {
        let mut pending =
            ReferenceWorkspace::reserve(1, 1, limits()).unwrap_or_else(|_| panic!("reserve"));
        // A completed outcome with short buffers is not ready.
        pending.initialization = initialization::start(0, 0);
        let mut pending = match pending.into_workspace() {
            Err(p) => p,
            Ok(_) => panic!("premature readiness"),
        };
        // A latched budget fault blocks every entry point.
        pending.budget_fault = Some(FuelError::Overreported);
        let report = pending.initialize(10);
        assert_eq!((report.work_used, init_outcome(report.outcome)), (0, 2));
        let mut budget = fuel::new_ledger(5, 1).unwrap_or_else(|_| panic!("budget"));
        assert!(matches!(
            pending.initialize_budgeted(&mut budget, 1),
            Err(WorkspaceFailure::Fuel(FuelError::Overreported))
        ));
        assert_eq!(snapshot(fuel::snapshot(&budget)), (4, 1, 0, false, false));
        assert!(pending.into_workspace().is_err());
    }
}
