# M1e bounded strict checking

Status: implementation slice; M1e remains open.

## Decision

Replace the synchronous strict checker's loops with an owned, borrowed checking
session in `vdiff-check::plan`. Each work unit is one of three kinds:

- `inspect`: one span. It runs the existing precedence (zero length, adjacent
  kind, source bounds, target bounds). DELETE and INSERT finish inside the unit.
  KEEP establishes both ranges and enters byte mode with zero bytes compared.
- `compare`: exactly one KEEP byte. An unequal byte latches `UnequalKeep`; the
  last byte of a KEEP completes that span and advances both cursors.
- `finish`: after the final span, checks source then target remainder and
  completes. It is a unit even for an empty plan.

Errors latch. Terminal sessions are unchanged by further calls and charge no
work. A failed unit is charged. `advance(session, grant)` performs at most
`grant` units and reports the work used and the outcome. `into_plan` consumes a
terminal session and yields the handle on success or the typed error; a
nonterminal session yields `None` and cannot be resumed.

`validate` keeps its public signature and statement. It runs `unit` until the
session is terminal and then concludes it. Its termination is proved against a
Lean `Nat` rank of the remaining work, so the proof needs no bound on the
combined span count and input lengths. The model's `Slice` guarantees only
`length ≤ Usize.max` per slice, which is not enough for a `usize::MAX` grant
argument.

The old `equal_range`, `equal_range_loop`, `check_span`, `check_loop` and `check`
are removed rather than kept beside the session. Keeping them would leave a
second, unbounded byte comparison. Their five proof-map obligations are replaced
by session obligations.

## Decisions taken without a further review round

- The session lives in `vdiff-check::plan`, next to `ValidatedPlan`, so the
  private handle fields stay private. `PlanReport` and `PlanOutcome` live in
  `vdiff-contracts::plan`, beside the other reports.
- Coordinator integration ("wire checking after the engine under the same
  ledger") is deferred to the next slice (ADR 0014). This slice proves the
  checker's semantics; the coordinator's phase accounting still applies to
  the reference diff only.
- The specification model is an independent unit machine (`Spec/Checking.lean`)
  whose meaning is `Plan.checkFrom` on the remaining plan. Equivalence to the
  synchronous specification and the partition and completion results come from
  the generic lemmas in `Spec/Slicing.lean`.
- Mutants are shape-preserving: they change an error value, a constant or an
  assigned cursor field, and never delete a branch, so every failure is a
  semantic goal. This follows the lesson recorded for the coordinator slice.

## Not in this slice

Coordinator-driven checking, checked codec and digest scans, cleanup, job-wide
snapshot and staging, decoder latching, lifecycle and capabilities, native
publication, CLI, the full historical mutation suite and independent review
remain part of the M1e goal.
