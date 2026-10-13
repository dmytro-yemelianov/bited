# M1e checking phase under the job coordinator

Status: implementation slice; M1e remains open.

## Decision

Drive the bounded strict checking session (ADR 0013) through the job's owned
ledger. The checking phase is a native host orchestration over the extracted
session API, in the same discipline as the preparation and DP phases:

- `JobCoordinator::start_checking(source, target, spans)` accepts any candidate
  plan, so rejection is reachable. It requires the coordinator to be in the
  checking phase; otherwise it returns a typed phase error.
- `JobCandidate::begin_checking` is the composed path from DP. It consumes the
  candidate, enters the checking phase through the coordinator and starts a
  session over the candidate's spans. The candidate's borrows of the coordinator
  and the workspace are disjoint, so no borrow overlaps the next phase.
- `JobChecking::advance(requested)` reserves a grant from the owned ledger,
  performs at most that many units with `plan::advance`, and settles the work
  reported. A settlement fault latches; a terminal session charges nothing.
- `JobChecking::into_plan` yields the validated handle only from a completed
  session. An incomplete session yields `None` and cannot be resumed. A latched
  budget fault is reported before any plan.

The engine's `Complete` outcome alone never issues a `ValidatedPlan`: a DP
candidate must still pass the checking phase, and only that phase issues the
handle.

## Decisions taken without a further review round

- The phase is not advanced to encoding in this slice. The coordinator remains
  in checking after a successful plan, so that encoding (not implemented here)
  enters through the existing `enter_encoding`. This keeps the phase machine
  unchanged and its proofs untouched.
- A plan rejection is a checking outcome, not a worker fault: the coordinator is
  not latched as failed. The caller decides whether to fail or clean up, and
  cleanup stays reachable from checking.
- The host is not extracted. Its guarantees are native tests and the kernel
  proofs it relies on: correlation, reservation, settlement, and the proved
  session semantics of ADR 0013.

## Acceptance

Native tests drive one coordinator through preparation, DP and checking under
one ledger, with no replenishment. They check that checking's total work equals
the plan's units, that the candidate and plan bind the original inputs, that a
rejected plan reports its typed error after the work it performed, that wrong
phases and budget exhaustion are typed and charge nothing, and that incomplete
sessions yield no plan. Native mutants must fail the same tests: settlement
skipped, settlement uncharged, the phase guard removed and checking entry
skipped.

## Not in this slice

Encoding, digest and cleanup scans, job-wide snapshot and staging, decoder
latching, lifecycle and capabilities, publication, CLI, the full historical
mutation suite and independent review remain part of the M1e goal.
