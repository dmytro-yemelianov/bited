# M1e reference table cleaning

Status: implementation slice; M1e remains open.

## Decision

The diff's reference table holds cells derived from both inputs. Before the diff's
lifecycle commits, the job clears that table through its cleanup pool, so the table is
zero when the job finishes. The job finishes only after every cell is cleared. The
phase-level `finish` of `JobCoordinator` does not check the scan, so it is kept for the
coordinator's own tests; the only routes to `Done` are the byte and table scans.
Starting any DP session marks the owned reference table dirty. A byte scan's completion
also checks that table's clean flag, so scrubbing an unrelated or empty byte buffer cannot
finish a job after DP. Only completing the table scan restores the flag. Preparation
only pushes zeros, so jobs that never start DP can still finish through a byte scan.

- `vdiff_kernel::cleanup_cells::scrub_cells` is the word version of the byte scan of ADR
  0016: it zeroes at most `grant` cells from the cursor, one cell per unit, and reports the
  work used and the new cursor. Cells before the cursor are zero, and the rest are unchanged.
- `vdiff_host::cleaning` adds `JobCoordinator::clean_reference`, which enters the cleaning
  phase and borrows the table. `JobTableCleaning::advance` reserves from the cleanup pool
  with minimum 1, clears the cells granted, and settles the cells actually cleared. A
  budget fault latches, as in the byte scan. `finish` leaves the cleaning phase only when
  every cell is cleared; an incomplete table is refused with `CleanupIncomplete` and the
  scan is kept.
- The workflow runs the cleaning on every exit after admission, refused runs included, and
  before the lifecycle commits.
  The cleanup pool is at least the table's cells: `diff` takes the larger of the policy's
  cleanup quota and `(n + 1) * (m + 1)`, so every table the cell quota admits fits in the pool
  whatever the policy's cleanup quota is. The job's total budget must also cover the pool; it
  does under `Policy::standard` (2^32). A table larger than the total is refused at admission,
  as a coordinator error, not a budget error.
  The kernel's `finish` checks only the phase. The guarantee that the table is clear holds
  because the host types keep the coordinator private and finish only through the scans.
- `apply` has no reference table, so the cleaning phase does not apply to it.

## What is not cleared

The spans are the diff's output script. They are not cleared: the patch itself carries the
target's literal bytes, so the spans add nothing a holder of the patch does not already
have. The claim is about the reference table only.

The claim is that the table's cells are zero before the job finishes. It is not a claim
about memory: the allocator may retain freed copies of the old values, and this
implementation does not overwrite freed memory.

## Obligations

- `cleanup-cells-loop` and `cleanup-cells-refines`: one scan step over the table agrees with
  the specification's scan (`VerifiedDiff.Spec.Cleanup.scrub`) in the cells, the work and the
  cursor, and its work stays within the grant and the cells remaining. The refinement is the
  byte scan's refinement (ADR 0016) over `Usize` cells, with the same specification.

## Acceptance

- Kernel: `crates/vdiff-kernel/tests/cleanup_cells.rs` drives the scan with grant patterns
  over every length from zero to forty, and 64 and 255, checks that every cell is zeroed and that the work
  equals the cells remaining, and checks that partitions reach the same final cells and that
  a zero grant does nothing.
- Host: `crates/vdiff-host/src/cleaning.rs` has four tests. One diffs real inputs, clears the
  table through the pool, refuses an incomplete finish, and checks the phase and one charge
  per cell. The other gives a pool smaller than the table, and checks that the scan stops
  with a typed refusal and the job does not finish. The regressions also check that empty
  and nonempty byte scans cannot bypass table cleanup, including after a partial table scan.
  `cleanup_mutations` disables the clean flag guard or its invalidation at DP start;
  each must fail these native host tests.
- Mutants, `tools/mutations.py::reference_cleanup_mutations`: three kernel mutants (a stored
  value of one, an overrun grant, a skipped last cell), each rejected by the Lean build of the
  refinement and by a kernel test. For the stored value the elaborator reports heartbeat
  exhaustion and an unknown constant, a proof-shape failure rather than a refuted goal, so the
  kernel test carries the semantic kill; the other two are reported by the elaborator's
  semantic markers. Two host mutants (the completion check removed, and the
  settlement charging nothing), each rejected by a host test. The focused runner
  `evidence/m1e-reference-cleanup-runner.py` records the clean control, the mutants, the
  restore and the restored verify.

## Not in this slice

Clearing of the spans, and of the memory the allocator may have retained, is not claimed.
Persisting the table across jobs is out of scope.
