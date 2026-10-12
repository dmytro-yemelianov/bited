//! Native allocation/orchestration, outside the extracted computational core.
#![forbid(unsafe_code)]

use vdiff_check::plan::{validate, ValidatedPlan};
use vdiff_contracts::diff::DiffError;
use vdiff_contracts::plan::{PlanError, PolicyId};
use vdiff_contracts::span::{Kind, Span};
use vdiff_contracts::workspace::{
    ReferenceStorage, StorageError, WorkspaceLayout, WorkspaceLimits,
};
use vdiff_kernel::workspace::reference_storage;

pub enum WorkspaceFailure {
    Admission(StorageError),
    Allocation,
    InputLengths,
    Engine(DiffError),
    Plan(PlanError),
}

/// Private, reusable reference buffers bound to admitted input lengths.
/// Requested element bytes are budgeted; allocator overhead and input snapshots
/// are not. Initialization and execution are currently synchronous and unsliced.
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

impl ReferenceWorkspace {
    pub fn new(n: usize, m: usize, limits: WorkspaceLimits) -> Result<Self, WorkspaceFailure> {
        Self::with_reserver(n, m, limits, &mut SystemReserve)
    }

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
        table.resize(storage.cells, 0);
        spans.resize(
            storage.spans,
            Span {
                kind: Kind::Keep,
                len: 0,
            },
        );
        Ok(Self {
            source_len: n,
            target_len: m,
            storage,
            table,
            spans,
        })
    }

    pub fn storage(&self) -> ReferenceStorage {
        self.storage
    }

    /// Borrowed immutable inputs must match the lengths used for admission.
    /// The returned plan borrows both inputs and prevents workspace reuse until
    /// it is released. No buffer is allocated or grown by this method.
    pub fn run<'a>(
        &'a mut self,
        source: &'a [u8],
        target: &'a [u8],
    ) -> Result<ValidatedPlan<'a>, WorkspaceFailure> {
        if source.len() != self.source_len || target.len() != self.target_len {
            return Err(WorkspaceFailure::InputLengths);
        }
        let used = vdiff_engine::diff(source, target, &mut self.table, &mut self.spans)
            .map_err(WorkspaceFailure::Engine)?;
        validate(
            source,
            target,
            &self.spans[..used],
            PolicyId::DpDeleteFirstV1,
        )
        .map_err(WorkspaceFailure::Plan)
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
