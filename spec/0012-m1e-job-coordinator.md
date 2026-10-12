# M1e job coordinator with an owned cumulative ledger

Status: implemented and claimed in this slice; M1e remains open.

## Decision

Add a pure, allocation-free `vdiff-kernel::coordinator` machine. The kernel
crate reserves job transitions for later slices; this is that slice. A
`Coordinator` is admitted once per job and owns exactly one `fuel::Ledger`
(ADR 0009) for the job's whole life. Admission binds the job/request/
generation correlation triple and the total/cleanup split, and creates the
ledger. The ledger is never swapped, reset, cloned or replenished; after
admission the coordinator is its only writer. This prevents swapping or
resetting ledgers across preparation and all subsequent job phases (ADR
0011).

Every transition checks the correlation triple; a mismatch is a typed error
that preserves the entire state. This is checked identity only. The later
lifecycle slice adds generational capabilities, cancellation and identity
exhaustion on top of this correlation.

The phase machine fixes the job lifecycle. Computation phases advance in
order `Preparing -> Diffing -> Checking -> Encoding`. `start_cleanup` is
enterable from every computation phase and from a latched failure, because
the protected cleanup pool is the job's exit and must always be reachable.
It requires no outstanding grant and is irreversible; `Cleaning` draws only
on the cleanup pool. `finish` ends the job in terminal `Done`. A worker
fault latches `Failed`: computation reservations are rejected and cleanup
remains reachable. `Done` and `Failed` are terminal for computation.

Dispatch is ledger delegation with phase and correlation checks.
`reserve(who, requested, minimum)` is available in every nonterminal phase
and draws on the pool the ledger has selected; it is rejected in `Done` and
`Failed`. `settle(who, used)` charges actual work. A reservation blocks
phase changes and further dispatch until settled. On a worker fault the
adapter settles the full outstanding grant conservatively before latching
failure, and must not redispatch a worker while an earlier invocation can
still execute (ADR 0009).

The ledger never leaves the coordinator: no operation exposes the ledger or
a loan of it. Phase services receive only the granted amount and report
actual work; the coordinator settles. The Checking and Encoding phases are
part of the fixed order now; their bounded scans land in the follow-on
slice (ADR 0013). This slice's native adapter drives the already-bounded
services: preparation (ADR 0011) and the DP session (ADR 0010).

Shared types live in `vdiff-contracts::coordinator`: the `JobRef`
correlation triple, `Phase`, `CoordinatorError` and the read-only
`CoordinatorSnapshot`. The machine lives in the kernel; the native adapter
lives in the host.

Error precedence:

- admission: `CleanupLimit`;
- reserve: `Correlation`, `Terminal`, then the ledger's `ActiveGrant`,
  `ZeroMinimum`, zero-request success, `Exhausted`, `BelowMinimum`, success;
- settle: `Correlation`, then the ledger's `NoGrant`, `Overreported`, success;
- phase entry: `Correlation`, `Phase`, success;
- start cleanup: `Correlation`, `Terminal`, then the ledger's `ActiveGrant`,
  success;
- fail: `Correlation`, `Phase`, then the ledger's `ActiveGrant`, success;
- finish: `Correlation`, `Phase`, then the ledger's `ActiveGrant`, success.

Every error preserves the entire coordinator. Queries expose a read-only
snapshot. All operations take constant work with no input-dependent scans.
They are job accounting overhead, distinct from service work units.

## Native boundary and budgets

`vdiff-host::JobCoordinator` owns the kernel coordinator and the job
workspace. Admission admits storage (ADR 0008) and the ledger before either
fallible reservation; a failed reservation drops partial buffers with a
typed error and leaves no coordinator behind.

A phase execution borrows the coordinator exclusively for its lifetime,
the same discipline as `ReferenceExecution` borrowing the caller's ledger:
the DP execution holds the borrowed session and reserves and settles
through the coordinator on every advance. The workspace stays with its
owner; there is no self-referential native owner and no unsafe code.

The compatibility helpers (`ReferenceWorkspace::new/run` and the
caller-ledger `initialize_budgeted`/`start_budgeted`) keep driving the same
initialization and engine machines; the coordinator path is the job-wide
path. No second eager implementation may remain. Settlement faults latch;
incomplete or faulty state cannot expose a candidate. The candidate handoff
goes through the coordinator and requires completed preparation and DP; it
transfers the bound inputs and spans while the ledger stays owned by the
coordinator.

Dispatch accounting is constant overhead. Work counts are not wall-clock
deadlines or allocator/I/O bounds. Allocation/deallocation and
standard-library correctness remain native trust boundaries.

## Acceptance

Define an independent Nat coordinator model and transition contract before
Rust. Prove admission, correlation rejection, phase order, cleanup
reachability from every phase and from failure, owned-ledger cumulative
settlement across phases (the sum of both balances decreases by exactly
`work_used` on every successful settlement, in any phase), no
replenishment through any finite action sequence, cleanup isolation,
terminal identity and error atomicity. Refine every extracted operation,
including precise errors and unchanged state. Bind the claims in
Statements/Contract and the proof map.

Share transition fixtures between Rust and Lean: phase sequences,
correlation mismatch, a reservation blocking a phase change, conservative
fault settlement, cleanup from each phase, repeated terminal calls and
zero grants. Native tests drive one coordinator through preparation and DP
under one ledger without replenishment, inject faults at each reservation
position, hand off a candidate, and keep the compatibility helpers green.
Semantic mutations must extract and fail proof goals, with native failures
and restored controls.

Bounded checker/codec/digest/cleanup scans (ADR 0013), job-wide
snapshots/staging, decoder latching, lifecycle/capabilities, publication
and CLI, full evidence and independent review remain in the active M1e
goal. This slice does not close any of those obligations.

## Implementation record and decisions

The independent Nat model (`Spec/Coordinator.lean`) has 44 specification
theorems; `Refinement/Coordinator.lean` refines the 15 extracted operations
(admission, correlation, phase entry, reservation, settlement, fault, cleanup,
finish and snapshot); six public claims in `Public.lean` cover admission
success and rejection, reservation success and bounds, exact settlement
charging across phases, and error atomicity. All 65 are bound in
`Statements.lean` and `Contract.lean`, and `evidence/proof-map.json` lists the
full 260-obligation map. `coverage()` and the `#audit_theorem` axiom audit pass
for all of them.

Decisions taken without a further review round, each cheapest to reverse:

- Refinement lemmas carry a `coordinator_` prefix. `finish_refines` already
  names a VDP1 decoder lemma in the same namespace, and the prefix matches the
  `fuel_` and `initialization_` convention.
- Settlement charges the work actually reported. It leaves cleanup and
  computation isolated by pool, exactly as the fuel ledger does. Reservations
  are rejected once the job is terminal and do not change the potential.
- No-replenishment over arbitrary finite action sequences is the specification
  theorem `run_bounded`; it is not restated on the extracted operations, which
  the per-step public claims already bound.
- `conformance/coordinator.tsv` has 15 traces. They are checked by the generated
  Lean module (`CoordinatorFixtures.lean`), and the native kernel test reads the
  same file. The task spec asks for shared transition fixtures, so the kernel
  test does not remain self-contained as first drafted.
- Eight kernel mutants (correlation generation, settlement terminal error,
  admission phase, reservation phase error, enter active error, fault latch,
  finish terminal error and cleanup phase) must each extract, fail a semantic
  refinement goal and fail the shared native traces. Each keeps the extracted
  branch structure and changes only an error value or an assigned phase; a
  mutant that deletes a check changes the proof shape and is rejected as a
  mechanical failure, so it is not counted. A weakened public claim must fail the
  Contract binding.

This slice does not close the obligations listed under the M1e goal: sliced
checking/codec/digest/cleanup scans, job-wide snapshot/staging, decoder
latching, lifecycle/capabilities, publication and CLI, the full historical
mutation suite and independent review.

