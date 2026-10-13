# Handover, 2026-10-12

## Where things stand

- **Location:** worktree `/Users/dmytro/.superset/worktrees/tooled/futuristic-breakfast-95b91c5f`, branch `casual-greeting-95b91c5f`. The repository has no remote. Nothing has been pushed, and `main` is untouched.
- **History:** the original handover is `c5545a1`; the M1d specification foundation is committed as `524e245`. The Rust validation slice is `3a90c5c`; the encoder-storage slice is `b3913c1`. The payload-spooling slice is `0bac1d3`; complete encoder finalization and milestone closure are at tag `m1d` on this branch. Local tags are `m0`, `m1a`, `m1b`, `m1c` and `m1d`.
- **Current work:** M1e has the engine/checker extraction boundary (commit `085aa2d`), pure configured table-cell admission (`7b81e9a`), byte workspace admission with native reference-buffer allocation (`f3c3784`), the cumulative fuel ledger (`efb67b9`), the bounded DP/traceback session (`a12e622`), and the bounded reference preparation described below; see the M1e sections below. The tools target M1e and keep it open with explicit pending obligations. The coordinator slice (spec/0012) is implemented, verified and recorded in the coordinator section below; it is committed locally on top of `0ef9e26`. Committed after `a4969e7`, locally: bounded header finalization (ADR 0019, `4fd00f4`), native SHA-256 (ADR 0020, `bb28f4c`), the commit lifecycle (ADR 0021, `d2cad32`), no-clobber publication (ADR 0022, `4bfaf6e`), the byte workflows and the `vdiff` CLI (ADR 0023, `c1a7778`), and the author's report with the reduced pending list (`5180ecd`). Closure is not done: the pending list in `tools/verify.py` still has the cleaning phase and the full evidence and independent review. The independent review was requested at `5180ecd`, in a disposable copy; its record is not yet in the repository.
- **Closed baseline gates:** M1d is closed at tag `m1d`. `cargo xtask evidence` passed the full historical and M1d suite; independent review is pinned and current, pending obligations are empty, and `evidence/m1d.json` reports `milestone_closed: true`. All source/configuration hashes and all 309 retained mutation-log hashes match. These are the historical M1d closure records; reproduce them from tag `m1d`. See `evidence/m1d-review.md` for the executed checks.

| Milestone | Scope | Records |
| --- | --- | --- |
| M0 | In-memory byte patch application | `spec/0001`, `evidence/m0*` |
| M1a | Span normalization | `spec/0002`, `evidence/m1a*` |
| M1b | VDP1 streaming decoder and application | `spec/0003`, `evidence/m1b*` |
| M1c | Bounded reference diff (`dp-delete-first-v1`) | `spec/0004`, `evidence/m1c*` |
| M1d | Proved strict Rust plan checking and complete bounded VDP1 encoding with host digest provider | `spec/0005`, `evidence/m1d*` |

Final M1d figures:

- 110 proof-map theorems;
- 40 Lean modules and 5,569 declarations, using only `propext`, `Classical.choice` and `Quot.sound`;
- 21 Rust tests and 19 shared finalized-encoding fixtures;
- 309 mutation steps, 153 of them required rejections;
- current independent review and no pending implementation obligations.

The successful full evidence run is recorded at `2026-10-12T00:22:23.015640+00:00`.
An earlier attempt was stopped after a historical mutation-log naming collision
was found. The repaired run repeated every step; only that complete run counts.
Full runs can be slow under concurrent machine load; keep input files unchanged.

The sections below preserve the results at each implementation checkpoint;
their historical counts and pending work are superseded by later sections.

## M1e engine/checker extraction boundary

The first M1e slice moves DP and its integration tests to `vdiff-engine`.
Checker and engine each depend only on contracts in production; the engine
uses checking through a test-only dependency. `same_kind` now lives in
`vdiff-contracts::span` and keeps the same refinement.

The pinned tools can extract both production crates into one model through
unpublished `vdiff-verify`, whose `roots` module contains nine thin calls.
Explicit Charon dependency starting points alone are insufficient: they put
bodies in LLBC, but Aeneas's `simplify_trait_calls` filters dependency leaves
that have no callers. The explicit calls keep all 82 existing definitions.
The generated file is now `Generated/VdiffVerify.lean`, with checker and engine
namespaces under `VerifiedDiffRust`; shared types occur once. Never rewrite
this generated file by hand.

`tools/verify.py` checks configuration/dependency directions for all four
crates and rejects missing proof-map definitions even when both extractors
succeed. All 110 obligations remain required. Historical mutation paths now
follow the engine and shared comparator. `extraction_boundary_mutations`
adds dependency, cfg, feature, build-script and missing-root cases to the
full gate. See `spec/0006-m1e-kernel-boundary.md` and `evidence/m1e-review.md`
for scope and executed validation. Fresh `cargo xtask verify` passes all 110
obligations, 40 modules and 5,578 declarations; `cargo xtask test` passes 21
tests. `evidence/m1e-boundary.json` retains 21 focused steps and 11 required
rejections with matching source/log hashes. Restored controls pass. The full
M1e suite/review remain pending, and `review-status` intentionally reports pending.

At that checkpoint, next was configured workspace admission and fuel/sliced execution before
implementing kernel transitions. Keep M1e open for all remaining obligations
below; do not tag or claim closure based on this architecture slice.

## M1e pure reference-table cell admission

`vdiff-kernel::admission::reference_cells(n, m, max_cells)` returns exactly
`(n + 1) * (m + 1)`, rejecting native overflow before the inclusive cell quota.
The kernel depends only on contracts. It is allocation-free; the count is a
request, not a reservation, capability or job token. A Lean bridge proves it
agrees with the separate engine's extracted `cells` function. The specification
uses Nat multiplication independently of the Rust division guard.

See `spec/0007-m1e-reference-admission.md`. Eight new proof-map obligations
cover specification characterization and errors, total Rust refinement,
termination, success, soundness, rejection and engine agreement. The root now
has ten thin calls and extraction/configuration gates cover five crates.
`conformance/admission.tsv` has 20 shared cases; 10 portable cases instantiate
the Rust refinement in Lean. MAX cases use the native 64-bit target and Nat
fixtures because Aeneas keeps usize width abstract. The native u128 oracle
checks 17,536 arithmetic/quota combinations without large allocations. A
cross-crate test uses an admitted table for diff and strict plan validation.

Fresh `cargo xtask verify` passes all 118 obligations, imports 44 project
modules and audits 5,741 declarations under the unchanged axiom allowlist.
All 24 Rust tests pass. The focused runner is
`python3 evidence/m1e-admission-runner.py`; it creates a unique disposable
directory under `.work/` and retains exact commands and log/source hashes.
`evidence/m1e-admission.json` and `evidence/m1e-admission-logs/` retain all 27
focused steps, including 13 required rejections. Every source/configuration and
log hash matches. Clean and restored full verification and native controls pass;
all three Rust mutants reject semantically and in native tests. The weakened
success statement fails Contract, and a kernel-to-engine dependency is rejected.
This is focused slice evidence; the full historical M1e mutation run is pending.

At that checkpoint, next was byte-size/workspace admission and native allocation,
followed by fuel/sliced execution. The current helper does
not enforce total workspace bytes or allocator success. Decoder error latching,
lifecycle/capability/cancellation/single-use commit transitions, native staging,
publication and CLI still remain. Full M1e evidence and separate independent
review are required before closure; no M1e tag is authorized by this slice.

## M1e byte workspace admission and native reference allocation

`vdiff-kernel::workspace::reference_storage` admits exact table cells and `n + m`
span slots, their byte counts under a supplied layout, both per-allocation bounds
and an inclusive combined byte quota. `buffer_bytes` guards multiplication,
including zero-sized layouts. The new `StorageError` preserves the earlier cell
API. Error precedence and the independent Nat contract are in ADR 0008.
Seven new Statements/Contract/proof-map obligations cover the arithmetic helper,
success characterization, full refinement, termination, success, soundness and
rejection. The extraction root has eleven calls; the host is not extracted.

`vdiff-host::ReferenceWorkspace::new` uses actual `usize`/`Span` sizes and
`isize::MAX`, calls admission before either `try_reserve_exact`, and returns a
typed allocation failure while dropping partial buffers. Private lengths/buffers
prevent forged workspaces. `run` binds both input lengths, runs the unsliced
reference diff and returns a strictly validated plan borrowing immutable inputs.
Native orchestration, ABI and allocator behavior are a tested host boundary,
not Lean axioms or an extracted proof claim. Quotas count requested element
bytes; allocator overhead/excess, snapshots and staging are excluded.

Fresh verification passes 125 obligations, 48 project modules and 6,181
declarations with the unchanged axiom allowlist. All 30 Rust tests pass.
Twenty-six shared workspace fixtures include 15 portable Rust-refinement
instances; the native u128 oracle checks 28,992 arithmetic/quota combinations.
Native fault injection covers both reservation failure points without exhausting
memory, no allocation on rejected admission, exact ABI byte budgets, both length
mismatches and repeated buffer reuse without growth. Configuration checks pin
native dependencies separately and prevent pure crates depending on the host.

`evidence/m1e-workspace.json` and `evidence/m1e-workspace-logs/` retain 55 focused
steps, including 27 required rejections, with matching source/configuration and
log hashes. Clean/restored full verification and native controls pass. The four
new core mutants extract and fail semantic goals in Workspace refinement plus
native tests. Three native-only mutants bypass admission or swallow either
reservation error and fail host tests. Both weakened success contracts and the
new dependency/configuration negatives are rejected. Reproduce with
`python3 evidence/m1e-workspace-runner.py` from the repository root; the runner
creates a unique disposable directory under `.work/`. This is focused evidence,
including the previous admission slice, not the full historical M1e suite.

Next: fuel accounting and sliced initialization/DP/traceback, then lifecycle
and job-wide snapshot/staging admission. Decoder latching, capabilities,
cancellation/single-use commit, filesystem publication and CLI also remain.
M1e remains open; full historical mutation evidence and separate independent
review are still required. Earlier focused records are historical checkpoints.

## M1e cumulative fuel ledger

ADR 0009 defines private, non-copyable `vdiff-kernel::fuel::Ledger` with separate
computation and cleanup allowances. `new_ledger` rejects cleanup above total;
`reserve` admits one outstanding grant, bounded by both request and selected
pool, with explicit zero/minimum/exhaustion precedence. `settle` charges actual
work, releases unused fuel and rejects overreporting without changing state.
`start_cleanup` is irreversible, idempotent after settlement and cannot transfer
computation fuel. All errors preserve the state. The snapshot is observation,
not additional spendable fuel or authority. A coordinator must own one ledger
per job; it has not yet been integrated into execution.

Independent Nat proofs establish state validity, useful positive grants, exact
charging, error atomicity, cleanup isolation and no replenishment through any
finite action sequence. Every extracted operation is refined; settlement's
precondition is the validity invariant established by construction and preserved
by all transitions. Twenty-seven new Statements/Contract/proof-map bindings
bring the total to 152. Fresh verification imports 52 project modules and audits
7,032 declarations under the unchanged axiom allowlist. All 33 Rust tests pass.
The 29 shared traces include 53 portable Rust-refinement transition instances.
An independent cumulative-spending u128 oracle checks 87,846 four-action traces
(351,384 transitions), and a long test spends 10,000 one-unit computation slices
before exhausting computation and then spending the protected cleanup allowance.

Focused evidence in `evidence/m1e-fuel.json` and `evidence/m1e-fuel-logs/`
retains 36 steps, including 19 required rejections. All 127 source/configuration
hashes and all 36 log hashes match. Each of nine core mutants extracts, fails
semantic goals directly in Fuel refinement and panics in the native fuel tests;
none relies on tactic-shape, identifier or heartbeat failures. A weakened
useful-grant success theorem fails Contract. Clean and restored fresh full
verification and native controls pass. Reproduce with
`python3 evidence/m1e-fuel-runner.py`. The full historical M1e mutation suite and
independent milestone review remain pending.

Next: bounded reference DP and host initialization, with named work units,
progress and partition equivalence. Existing `dp::cell`, `choose`, `advance`
and `push` have reusable refinement lemmas in `Refinement/Diff.lean`; row offsets
avoid nonlinear native arithmetic. The host's current `Vec::resize` and complete
`run` remain synchronous and must not be covered by the ledger claim. Later
checking/serialization/digest scans and cleanup also require bounded execution.
The ledger does not authenticate reports: the coordinator must correlate job,
request and service generation before settling; capability work remains pending.

Scratch preparation for the next slice is `.work/m1e-slicing-design.md` and
`.work/SlicingFoundation.lean`. The latter already passes `lake env lean` and
proves a generic bounded driver's work bound, positive progress, exact two-slice
composition, arbitrary finite partition equivalence and completion from a
strictly decreasing Nat rank. These are draft specification lemmas only, not
proof-map obligations or a Rust/DP slicing claim. Promote them under a reviewed
ADR and actual DP-state invariant before claiming the next implementation slice.

## M1e bounded DP and traceback session

ADR 0010 adds `vdiff-engine::sliced::{start, advance, into_output}` and contract
reports. Session privately borrows both immutable input slices and both mutable
workspace slices; it is neither Copy nor Clone. Construction is constant-work
and rejects short tables before writes. Each unit computes one distance cell
or attempts one trace transition; the failure attempt is charged. Phase and row
changes are included in the relevant cell unit. Output-capacity failure latches.
Zero and repeated terminal calls preserve the entire concrete session and use
zero fuel; consuming an incomplete/failed session exposes no span slice.

Aeneas rejected nested borrowed Session method signatures. Explicitly consuming
and returning session ownership extracts with the unchanged pinned tools.
Correspondence includes generated backward borrow functions. Independent
`Spec/Slicing` supplies bounded generic iteration, exact work/state composition,
positive progress and completion from a decreasing rank. `Spec/SlicedDiff` uses
remaining cell count and the semantic policy trace; it does not simulate the
Rust table. `SessionRel` links partial rows, cursors, trace prefix and output.
The relation and table predicates live in Abstraction, keeping Statements
independent from implementation proofs. Existing unsliced Diff proofs use the
same unchanged table predicates after moving their definitions.

The start, step, terminal, outcome, loop, advance and output operations are
refined. Proof-side `runSliced`/`observeSliced` compose actual extracted public
calls. Any equal-sum finite grant sequences give identical reported work,
status and optional completed script, even if their Nat sum exceeds usize.
Sufficient total fuel (cells plus trace length) completes with the exact
established policy iff it fits, otherwise exactly OutputCapacity. Twenty new
Statements/Contract/proof-map entries bring the total to 172. Clean fresh
verification imports 58 modules and audits 7,813 declarations under the same
axiom allowlist. All 37 Rust tests pass; 18 shared traces have Lean per-call
work/outcome witnesses and concrete extracted API instances. Native exhaustive
comparisons cover all 65,025 binary input pairs under three grant patterns,
plus capacity failures under two patterns and buffer sentinel checks.

Focused evidence in `evidence/m1e-sliced.json` and `evidence/m1e-sliced-logs/`
retains all 36 steps, including 19 required rejections. All 138 source/configuration
hashes and all 36 log hashes match. Nine Rust mutants extract and fail semantic
proof goals plus the shared native traces: workspace equality, input binding,
column and phase boundaries, failure latching, charging before work, grant
overshoot, terminal detection and failed output visibility. A weakened completion
theorem fails Contract. Clean/restored fresh full verification and native controls
pass. Reproduce with `python3 evidence/m1e-sliced-runner.py`.
Earlier preparatory attempts/probes in `.work/` are not closure evidence. The
full historical M1e suite and separate independent milestone review remain
pending. No M1e tag is present.

Next: bounded physical initialization and integrating the same ledger across
services. The existing native Vec::resize, host run, strict checker and codec
are still synchronous. Scratch `.work/m1e-host-initialization-next.md` records
API considerations. `.work/FuelSlicedBridge.lean` already proves settlement of
an actual sliced report succeeds against its matching valid active grant and
charges exactly that report, preserving the other pool. It is scratch only;
promote under the next ADR/coordinator implementation before claiming integration.
`.work/InitializationFoundation.lean` also proves exact initialization work
and completion for a bounded abstract slot counter.
`.work/m1e-sliced-checker-next.md` sketches one span-inspection unit, one KEEP
byte-comparison unit and a final exact-coverage unit; it is design only.
All other goal items remain tracked below.

## M1e bounded reference preparation and ledger adapters

ADR 0011 replaces eager physical initialization of admitted native reference
buffers with provider-backed, one-element preparation and exact ledger
settlement. `vdiff-contracts::initialization` defines `InitializationSink`,
`InitOutcome` and `InitReport`; `vdiff-kernel::initialization::{start, advance}`
keeps private remaining cell/span counts and a latched failure flag. Every
attempted callback, including rejection, costs one unit; zero and terminal
calls make no callbacks. Cell slots precede span slots, so no aggregate native
count is needed. Native allocation/deallocation latency and provider
correctness are explicit boundaries, not hidden Lean assumptions.

The independent `Spec/Initialization.lean` interprets a list of actions over
provider state. `Proofs/Initialization.lean` proves bounds, progress,
rank-based termination, partition equivalence and exact successful
work/storage effects. `Refinement/Initialization.lean` proves all extracted
helpers and public calls, concrete zero/terminal identity, and actual finite
call composition. `Refinement/Preparation.lean` promotes the settlement
bridge: actual bounded reports settle successfully against their matching
valid active grants, charge exactly their reported work, release the grant,
preserve validity and isolate the other budget pool. `runInitialization` and
`observeInitialization` in Abstraction compose actual extracted APIs.

`vdiff-host` reserves empty `PendingWorkspace` buffers; `BufferSink` checks
admitted length and actual capacity before each zero cell/zero-length KEEP
push. Consuming readiness requires completed preparation and exact buffer
lengths. No `resize`, `set_len`, uninitialized references or unsafe code was
introduced. `initialize_budgeted` and owned `ReferenceExecution::advance`
reserve from an existing ledger, dispatch, and settle actual work before
returning outcomes; the execution exclusively borrows its ledger and bound
input/workspace session. Settlement faults latch; incomplete or faulty state
cannot expose a candidate. `ReferenceCandidate::into_parts` transfers bound
inputs/spans and the same ledger loan; a candidate is not a validated plan or
authority token. Compatibility `ReferenceWorkspace::new/run` drive the same
initialization and sliced-DP machines synchronously; they still do not enforce
a job-wide budget, and later coordinator ownership must prevent
swapping/resetting ledgers across preparation and all subsequent job phases.

Twenty-three new Statements/Contract/proof-map entries bring the total to 195.
Clean fresh verification imports 63 project modules and audits 8,482
declarations under the unchanged three-axiom allowlist. All 50 Rust tests
pass. Seventeen shared traces pin per-call work/status, accepted cell/span
counts and callback history in native tests and kernel-checked Lean, with
concrete extracted constructor/call-sequence witnesses; they include admitted
limits with surplus physical capacity, forced capacity failure and latching,
settlement of failed preparation and engine reports, and rejection of tampered
readiness and latched faults. Native exhaustive comparison covers 20,412 small
four-grant traces against an independent closed-form oracle, plus MAX/MAX
counters without aggregate overflow or allocation.

Focused evidence in `evidence/m1e-initialization.json` and
`evidence/m1e-initialization-logs/` retains all 46 steps, including 23
required rejections. All 148 source/configuration hashes and all 46 log hashes
match. Each of eight kernel mutants extracts, fails semantic proof goals
(`unsolved goals`, `omega could not prove` or `scalar_tac failed`), and fails
the shared native traces: constructor field order, cell/span phase order, both
failure latches, outcome selection, work charging, grant equality and terminal
detection. Six native host mutants fail the full test gate: admission limits,
cell/span capacity guards, readiness length checks, cleanup exclusion and
exact settlement. A weakened public-success theorem fails its Contract
binding. The three historical workspace host fault mutants were rechecked
against the rewritten host and still reject;
`evidence/m1e-workspace-recheck.json` and `evidence/m1e-workspace-recheck-logs/`
retain that 8-step recheck with matching source/log hashes. Clean and restored
fresh full verification and native controls pass. Reproduce with
`python3 evidence/m1e-initialization-runner.py` and
`python3 evidence/m1e-workspace-recheck-runner.py`. Earlier failed attempts in
`.work/` are not closure evidence. The full historical M1e suite and separate
independent milestone review remain pending. No M1e tag is present.

Next: bounded checker/codec/digest/cleanup adapters with coordinator-owned
job-wide ledger integration, job-wide snapshot/staging admission, decoder
latching, lifecycle/capabilities/cancellation/single-use commit, native
publication/SHA-256/CLI, and full M1e evidence/review. Strict checking remains
synchronous in the host; the compatibility entry points do not enforce a
job-wide budget. All other goal items remain tracked below.

## M1e job coordinator with an owned cumulative ledger

ADR 0012 adds `vdiff-kernel::coordinator`, a pure, allocation-free machine.
`admit` binds the job/request/generation triple and the total/cleanup split and
creates the one `fuel::Ledger` for the job. The ledger is private and never
swapped, reset, cloned or replenished. Every transition checks the triple;
a mismatch is a typed error that preserves the entire coordinator. The fixed
phase order is preparing, diffing, checking, encoding, cleaning and done. A
worker fault latches failed. Cleanup is reachable from every computation phase
and from failure. A live reservation blocks phase changes and dispatch.
`vdiff-host::JobCoordinator` drives preparation and the DP session through the
owned ledger.

The Lean model (`Spec/Coordinator.lean`) has 44 specification theorems, with
no-replenishment over every finite action sequence in `run_bounded`. The 15
extracted operations are refined. Six public claims cover admission success and
rejection, reservation success and bounds, exact settlement charging across
phases, and error atomicity. All 65 are bound in `Statements.lean` and
`Contract.lean`. `evidence/proof-map.json` has 260 obligations, and
`coverage()` and the axiom audit pass for every one.

`conformance/coordinator.tsv` holds 15 transition traces. The generated Lean
module checks each step against the Spec and the extracted refinements, and the
native kernel test `shared_coordinator_traces` reads the same file. The traces
cover phase order and skips, cleanup from each computation phase and from
failure, correlation mismatch, a reservation blocking a phase change, a
conservative fault, zero grants, overreport, a grant blocking cleanup,
repeated terminal calls and a long cycle.

Decisions, taken without a further review round, are in ADR 0012. Refinement
lemmas carry a `coordinator_` prefix because `finish_refines` already names a
VDP1 lemma in the same namespace. The kernel test reads the shared TSV rather
than remaining self-contained, because the task asks for shared fixtures.

Focused evidence is in `evidence/m1e-coordinator.json` and
`evidence/m1e-coordinator-logs/`. Reproduce with
`PATH=/opt/homebrew/bin:$PATH /opt/homebrew/bin/python3.13 evidence/m1e-coordinator-runner.py`.
It has the clean and restored controls, eight kernel mutants that must extract,
fail a semantic refinement goal and fail the shared native traces, and a weakened
public claim that must fail its Contract binding. The M1e milestone is still
open. The sliced checking, codec, digest and cleanup scans, job-wide snapshot
and staging, decoder latching, lifecycle and capabilities, publication and CLI,
the full historical mutation suite and independent review remain pending. No
M1e tag is present.

## M1e bounded strict checking session

ADR 0013 replaces the synchronous strict checker's loops with an owned,
borrowed `vdiff-check::plan::CheckSession`. Each unit inspects one span, compares
one KEEP byte, or finishes coverage. Errors latch, a terminal session charges no
work, and a grant bounds the units performed. `advance` reports the work and the
outcome. `into_plan` consumes a terminal session and yields the validated handle
or the typed error. `validate` keeps its public signature and statement and now
drives the units to terminal. The old unbounded `equal_range`, `check_span`,
`check_loop` and `check` are removed, so no second implementation remains.

The Lean unit machine (`Spec/Checking.lean`) carries the strict reading through
a semantic invariant. Every unit preserves `meaning`, which is `Plan.checkFrom`
on the remaining plan. Driving the machine gives the same result as `Plan.check`
for any budget covering the rank, and grant partitions with equal sums are
observationally equal, from the generic slicing lemmas. The refinement module
(`Refinement/Checking.lean`) relates each extracted unit, the loops and the
session API to that machine; `validate` refines `Spec.Plan.check` as before.
Termination uses the Lean rank of remaining work, not a Rust `usize` bound,
because the model's `Slice` guarantees only `length ≤ Usize.max`.

Evidence is in `evidence/m1e-checking.json` and `evidence/m1e-checking-logs/`:
34 focused steps, with 9 semantic kernel mutants (each must fail a
refinement goal and the native plan tests), clean and restored controls, and
matching source and log hashes. Reproduce with
`PATH=/opt/homebrew/bin:$PATH /opt/homebrew/bin/python3.13 evidence/m1e-checking-runner.py`.
Each checker mutant also fails the native plan tests, including a session test
that compares every grant pattern with `validate`; the unmutated tree passes them.

Scope and decisions: coordinator-driven checking (`wire checking after the
engine under the same ledger`) is deferred to the next slice (ADR 0014); the
Lean machine is not yet integrated with the coordinator's phase accounting.
M1e remains open. Codec, digest and cleanup scans, job-wide snapshot and staging,
decoder latching, lifecycle and capabilities, publication, CLI, the full
historical mutation suite and independent review remain pending. No M1e tag is
present.

## M1e checking phase under the job coordinator

ADR 0014 drives the bounded checking session (ADR 0013) through the job's owned
ledger. `JobCandidate::begin_checking` consumes a completed DP candidate, enters
the checking phase through the coordinator and starts a session over its spans.
`JobCoordinator::start_checking` checks any candidate plan, which makes
rejection reachable, and requires the checking phase. `JobChecking::advance`
reserves a grant, runs the units and settles the work actually used. A latched
budget fault is reported first. `JobChecking::into_plan` yields the validated
handle only from a completed session, so the engine's `Complete` outcome alone
never issues a plan.

The coordinator stays in the checking phase after a successful plan. Encoding
enters through the existing `enter_encoding`, which keeps the phase machine and
its proofs unchanged. A plan rejection is a checking outcome, not a worker
fault, so the job is not latched as failed.

Native tests cover the composed DP-then-checking run under one ledger, with the
total checking work equal to the plan's units; a rejected plan that reports its
typed error after its work; exhaustion that is typed and yields no plan; and
the phase guard. Evidence is in `evidence/m1e-host-checking.json` and
`evidence/m1e-host-checking-logs/`: 7 steps, with three native mutants (settlement
charging nothing, the phase guard removed, checking entry skipped), each failing
the host tests with a panic in the host crate. The host is not extracted, so
these claims rest on native tests and the kernel proofs it relies on. M1e
remains open: codec, digest and cleanup scans, job-wide snapshot and staging,
decoder latching, lifecycle and capabilities, publication, CLI, the full
historical mutation suite and independent review remain pending. No M1e tag is
present.

## M1e latched decoder errors

ADR 0015 latches decoder errors in a public `Stream` handle. `stream(limits)`
opens it, `stream_next` advances it and latches the first error, and
`stream_finish` reports the latched error before the declared-length checks.
While latched, `stream_next` returns the same error with no progress, no event
and no state change. `Decoder`, `decoder`, `next` and `finish` are crate-private,
so no caller outside the crate can step past a failure. `apply_patch` keeps
driving the core directly; it returns on the first error and never latches.

The latch lives in the handle, not in `Decoder`. The closed core proofs are
unchanged, and the new obligations are wrapper claims: `vdp1-stream-decoder`,
`vdp1-stream-latched`, `vdp1-stream-next` and `vdp1-stream-finish`.
`stream_finish` is a pure check and does not latch: called on partial input it
reports `Truncated`, and more bytes may still be fed.

Public surface: `decoder`, `next` and `finish` are replaced by `stream`,
`stream_next` and `stream_finish`. `header_bytes` and `apply_event` take
`stream.decoder()`. A rejected header now reports `LimitExceeded` from
`stream_finish`; before, it reported `Truncated`, because errors did not latch.

Evidence is in `evidence/m1e-latched-decoder.json` and
`evidence/m1e-latched-decoder-logs/`: 19 steps. They cover the clean control,
four shape-preserving mutants (latched error, latched return, error not
recorded, finish report), each rejected by a Lean semantic goal and by the
native tests `latched_errors_repeat` and `limit_rejection_does_not_complete_the_header`, the restore, a weakened binding rejected at
the Contract build, and the restored verify. The native test feeds every failing
shared fixture to the handle until its first error, then feeds the whole patch
again twice. The full
`verify` and `test` gates pass. M1e remains open: codec, digest and cleanup
scans, job-wide snapshot and staging, lifecycle and capabilities, publication and
CLI, the full historical mutation suite and independent review remain pending.
No M1e tag is present.

## M1e bounded cleanup scan

ADR 0016 makes the cleanup scan of one job buffer accounted work, as the spec
requires for cleanup. `vdiff_kernel::cleanup::scrub` zeroes at most a grant of
bytes from a cursor, one byte per unit, and returns the work and the new cursor.
`JobCoordinator::clean(buffer)` enters the cleaning phase, which cannot be left
once entered, and returns a `JobCleaning`. Its `advance(requested)` reserves from
the protected cleanup pool, scrubs and settles the work used. A finished scan
charges nothing. An exhausted pool is typed (`Coordinator(Fuel(Exhausted))`) and
leaves the cursor in place. `finish` refuses an incomplete scan with
`WorkspaceFailure::CleanupIncomplete` and returns the scan, so the job can resume.

The Lean model is `Spec/Cleanup` (the cursor, the loop end, the zeroed range, one
scan and the sequence of scans with its closed form), `Proofs/Cleanup` (complete,
partition-equivalent and bounded sequences of scans) and `Refinement/Cleanup`,
which proves the extracted loop by well-founded recursion, then the one-step
`scrub`. Five obligations are in `evidence/proof-map.json`: `cleanup-scrub-refines`,
`cleanup-scrub-loop`, `cleanup-drive-complete`, `cleanup-partitions-equivalent`
and `cleanup-drive-bounded`. The sequence claims are about the specification's
sequence of scans. The host's composition of extracted steps is native, because
the host is not extracted.

Evidence is in `evidence/m1e-cleanup.json` and `evidence/m1e-cleanup-logs/`:
19 steps. They cover the clean control, three kernel mutants (grant comparison
admitting one extra byte, a stored byte of 1, and a scan stopping one byte early),
each rejected by a Lean goal in the scan refinement and by a native kernel test;
two host mutants (settlement charging nothing, and the completion check removed),
each failing a native host test; the restores; and the restored verify. The stored
byte mutant is rejected by heartbeat exhaustion in its proof rather than by a clean
unsolved goal. A cursor-step mutant was rejected for a rewrite-shape failure, so it
was replaced. M1e remains open: codec and digest scans, job-wide snapshot and
staging, lifecycle and capabilities, publication and CLI, the full historical
mutation suite and independent review remain pending. No M1e tag is present.

## M1e bounded encoding spool

ADR 0017 stages an admitted plan as a bounded session. `spool_start` admits the
plan exactly as `spool` does and yields a `SpoolState` of positions only.
`spool_advance` performs whole units while they fit the grant: the 144-byte
header clear (cost 144), then one span record (cost 9, plus the literal bytes of
an INSERT). Its work is at most the grant and equals the bytes written.
`spool_next_cost` is the next unit's cost, which the host requests as the
minimum, so an unfunded unit is a typed minimum error and never a partial write.
`JobCoordinator::start_encoding` admits first and then enters the encoding phase,
so a failed admission changes neither the buffer nor the phase. `JobEncoding`
reserves each advance from the computation pool and settles the bytes written;
`into_staged` yields the buffer only from a completed session.

The Lean side is `Refinement/SpoolSession` over `Proofs/SpoolSession`. The
invariant `SpoolInv` (in `Refinement/Abstraction`) ties the cursors to the records
they passed and the buffer to the staged prefix before the output cursor. Five
obligations are in `evidence/proof-map.json`: `encode-spool-start`,
`encode-spool-advance`, `encode-spool-next-cost`, `encode-spool-done` (a single
advance that completes the document stages the closed `spool`'s bytes) and
`encode-spool-records` (the record loop). The composition over a sequence of
advances is native: each advance preserves the invariant, which the host tests
exercise. The digest is not part of this slice; `DigestProvider` remains the
closed whole-slice contract, so digest scans and header finalization stay pending.

Evidence is in `evidence/m1e-encode.json` and `evidence/m1e-encode-logs/`: 15
steps. They cover the clean control, three shape-preserving mutants (header
length 143 for 144, record cost 8 for 9, and the clearing threshold `>` for
`>=`), each rejected by an unsolved Lean goal at the refinement and by the native
partition test `bounded_spool_matches_spool_under_every_grant_partition` (which
now includes the exact grant 144 that the threshold mutant needs), the restore,
and the restored verify. Native host tests cover a full encoding under one
ledger, the typed minimum, typed exhaustion and the phase guard. M1e remains
open: digest scans and header finalization, job-wide snapshot and staging,
lifecycle and capabilities, publication and CLI, the full historical mutation
suite and independent review remain pending. No M1e tag is present.

## M1e bounded digest scan

ADR 0018 accounts the digest work like the other scans. The verified part is the
scan cursor `vdiff_kernel::digest::Scan`: `advance(grant)` reports
`min(grant, remaining)` bytes and moves the offset by exactly that chunk, so no
chunk exceeds its grant and the chunks partition the input. The hash itself is a
host assumption: `StreamingDigest` (host only, not extracted) has `begin`,
`update` and `finish`, and it is fed only the chunks the scan reports, in order.
`JobCoordinator::start_digest` admits a digest only in the encoding phase, and
`JobDigest::advance` reserves each chunk from the computation pool and settles
the bytes fed. `into_digest` yields a value only once every byte has been fed.

Lean: `Spec/Digest` defines the chunks a scan reports and the bytes it feeds;
`Proofs/Digest` proves the feed is the input's prefix of the granted total
(`fed_eq`) and the whole input once the grants reach its length (`fed_complete`),
by induction over the grant sequence. `Refinement/Digest` proves the extracted
`advance` against the chunk specification. Three obligations are in
`evidence/proof-map.json`: `digest-scan-advance`, `digest-scan-partition` and
`digest-scan-complete`.

Evidence is in `evidence/m1e-digest.json` and `evidence/m1e-digest-logs/`: 15
steps, with two kernel mutants (the offset step, and the grant comparison) each
rejected by an unsolved Lean goal in the advance refinement and by the native
kernel test, and one host mutant (the wrong slice fed) rejected by the host test
`digest_feeds_each_input_once_in_order_under_one_ledger`.

Not in this slice: the digest values written into the header. That is the
encoding finalization, a bounded unit to follow, and the SHA-256 provider crate
(its dependency is not yet added). M1e remains open. No M1e tag is present.

## M1e bounded header finalization

ADR 0019 writes the 144-byte header over a staged payload as one bounded unit.
`vdiff_check::encoding::finalize` refuses an output shorter than `FINALIZE_COST`
(144) with `OutputCapacity` and changes no byte. Otherwise it writes the plan's
source, target and operation counts, the given payload length and the three
digests through the same `write_header` the closed encoder uses. The digests are
host inputs (the provider assumption of ADR 0005); the proof establishes that
exactly the digests given are written, in source, target, payload order.
`JobCoordinator::finalize` requires the encoding phase, reserves `FINALIZE_COST`
as both request and minimum from the computation pool, settles 144 on success and
0 on failure, and returns a typed `WorkspaceFailure`.

Lean: `Refinement/SpoolSession` proves `finalize_short_spec` (a short output is
refused and unchanged) and `finalize_header_spec` (the existential header form),
and `finalize_header_direct` restates the latter over `Spec.Vdp1.Header.encode`
with `spec_mono`. `Statements` has `FinalizeHeaderRefines` and
`FinalizeShortRefines`, bound in `Contract` as `encode_finalize_header` and
`encode_finalize_short`. The proof-map rows `encode-finalize-header` and
`encode-finalize-short` are required by `verify.py`'s coverage check.

Native: `finalize_writes_the_closed_header_and_refuses_short_output` in
`crates/vdiff-check/tests/encoding.rs` checks that a bounded spool followed by
finalize equals `encode` byte for byte, that a 143-byte output is refused and
keeps every byte, and that a 144-byte output receives exactly the closed header.
The host test `bounded_encoding_matches_the_closed_encode_end_to_end` finalizes
through the coordinator under one ledger.

Evidence is in `evidence/m1e-encode.json` and `evidence/m1e-encode-logs/`:
24 steps. The encode section now also runs three finalize mutants: the
capacity guard (`<=` for `<`) and two digest permutations (source and target
swapped; source and payload swapped). The guard is rejected by `scalar_tac` at the
capacity split; each permutation by a type mismatch at the final header equation.
Mutants that remove an accessor are not used, since the name-based proof would
fail before the claim. The restore and the restored verify pass.

Not in this slice: the streaming digest provider contract under the coordinator
(the host `StreamingDigest` assumption and its independent review), the SHA-256
provider crate, job-wide snapshot and staging, lifecycle and capabilities,
publication and CLI, the full historical mutation suite and the independent
review. M1e remains open. No M1e tag is present.

## M1e byte diff and apply workflows, and the `vdiff` CLI

ADR 0023 adds `vdiff_host::workflow` and the `vdiff` binary (`crates/vdiff-cli`). `diff`
takes the artifact identity and the destination identity from the host. It runs the
verified job pipeline under one coordinator ledger: admit under the policy's quotas,
initialize, reference diff, check, copy the checked spans out, encode into a buffer sized
by `encoding::storage`, digest the source, target and payload with the native SHA-256,
finalize the header, then apply its own patch with the verified applier, which checks all
three digests, and require the target. Only then does the lifecycle commit. The lifecycle
admits the expected length and seals the length actually produced. `apply` parses the
little-endian header, bounds the declared sizes, checks the source and payload digests
before the verified applier, and feeds the target digest check into the lifecycle as its
validation. Publication is `publish` (ADR 0022), so nothing overwrites.

Policy: `Policy::standard()` allows 64 KiB per input, a 1 MiB patch and at most 4 Mi reference
cells. The reference table holds `(n + 1) * (m + 1)` cells, so the cell quota is the effective
bound: about 2 KiB per input, not 64 KiB. A refusal names the quota kinds, not their values.

CLI exit codes: 0 written; 1 refused by a policy limit or workflow step; 2 usage or I/O;
3 destination exists; 4 written but not fully confirmed; 5 not written and not confirmed.
Arguments are OS strings, so a non-UTF-8 argument is a usage error. Each run takes one
identity from a fresh issuer; identities are not persisted across runs.

Tests: `crates/vdiff-host/tests/workflow.rs` (ten) and `crates/vdiff-cli/tests/cli.rs`
(seven), which run the built binary on real files, including a bare output name and a
non-UTF-8 argument.

Evidence is in `evidence/m1e-workflow.json` and `evidence/m1e-workflow-logs/`: 10
steps. Six mutants (the three apply digest checks, the target check made vacuous, the
inclusive input limit made exclusive, the digests handed to finalization swapped, and the diff
gate disabled together with a payload corruption) are each rejected by a panic in
`tests/workflow.rs`. The gate alone is not killable with a correct engine, so it is paired.

Gaps, stated in ADR 0023: inputs are in-memory bounded snapshots; staged bytes are not spooled to
files and inputs are not read from native file storage. The cleaning phase now runs for `diff`
(ADR 0024); `apply` has no reference table. These belong to the remaining job-wide storage item. M1e remains open. No M1e tag is present.

## M1e reference table cleaning

ADR 0024 closes the cleaning gap of ADR 0023. The diff's reference table holds cells derived
from both inputs, so the job clears it through its cleanup pool before the lifecycle commits.
`vdiff_kernel::cleanup_cells::scrub_cells` is the word version of the byte scan of ADR 0016:
one cell per unit, bounded by the grant. `vdiff_host::cleaning` adds
`JobCoordinator::clean_reference`, which enters the cleaning phase and borrows the table, and
`JobTableCleaning`, whose `finish` refuses an incomplete table with `CleanupIncomplete` and keeps
the scan. The cleanup pool is at least the table's cells, so every admissible table fits, and the
phase-level `finish` is test-only: the only routes to `Done` are the byte and table scans. The job's total budget must also cover the pool, which it does under `Policy::standard`. `apply` has no
reference table, so it has nothing to clean. The spans are not cleared; the claim is about the
table's cells, not about memory the allocator may retain (ADR 0024).

Lean: `Refinement/CleanupCells` proves the word scan refines `Spec.Cleanup.scrub`, as the byte
scan does, with keys `cleanup-cells-loop` and `cleanup-cells-refines`.

Tests: `crates/vdiff-kernel/tests/cleanup_cells.rs` (three), and two host tests in
`crates/vdiff-host/src/cleaning.rs` (the table is cleared through the pool, one charge per cell,
an incomplete finish refused; a pool smaller than the table refuses).

Evidence is in `evidence/m1e-reference-cleanup.json` and `evidence/m1e-reference-cleanup-logs/`:
19 steps. They cover the clean control, three kernel mutants (a stored value of one, an overrun
grant, a skipped last cell), each rejected by a Lean goal and a kernel test, two host mutants (the
completion check removed, and the settlement charging nothing), each rejected by a host test, the
restore, and the restored verify.

## M1e commit lifecycle

ADR 0021 adds the commit lifecycle of one sealed artifact as a pure kernel machine,
`vdiff_kernel::lifecycle::step(&State, Event) -> Result<State, Error>`. The host admits a
lifecycle with an identity and an expected length. Sealing needs the admitted length.
Final validation moves a sealed artifact to `Validated` or to the terminal `Rejected`. The
single-use authorization records the destination and is only available from `Validated`.
Cancellation is allowed before authorization and cut off once it is outstanding. Commit
needs the admitted identity and the authorized destination, and a second commit is
`Duplicate`. A refused event returns its error and no state. The state's fields are
private and it is not `Copy`, so only `admit` and `step` produce states. The `Issuer`
gives out identities in `first..last`, consumes itself on each issue, and refuses with
`Exhausted` when none remains.

Lean: `Spec/Lifecycle` defines the machine and the issuer. `Proofs/Lifecycle` proves that
commit needs authorization and names the admitted identity, that cancellation is allowed
only before authorization and cut off after it, that committed, rejected and cancelled
states are final, that authorization needs validation and validation needs a seal, that a
seal keeps the identity, and that issues are fresh, exhausted when expected, and strictly
increasing. `Refinement/LifecycleAbs` maps the extracted phases, events, errors, results
and issuer into the spec without importing proofs, and `Refinement/Lifecycle` proves the
extracted `step`, `admit` and `issue` agree with the spec. Fifteen claims are bound in
`Statements` and `Contract`, with proof-map rows `lifecycle-*`.

Deviation, recorded in ADR 0021: this slice does not use the shared trace fixtures of ADR
0012, because its claims are universal and the native table tests cover the transitions.

Evidence is in `evidence/m1e-lifecycle.json` and `evidence/m1e-lifecycle-logs/`:
24 steps. They cover the clean control (the project verify), the control tests,
six kernel mutants (the cutoff error label, a commit that drops the destination check, an
inverted length check, an issuer bound of `<=`, an issuer step of two, and an inverted
validation branch), each rejected by a Lean goal in the refinement or by a panic in
`tests/lifecycle.rs`, the restore, and the restored verify.

Not in this slice: identities persisted across processes, the host wrapper that holds a
lifecycle across a job, the full historical mutation suite and the independent review.
M1e remains open. No M1e tag is present.

## M1e native no-clobber publication

ADR 0022 adds `vdiff_host::publish::publish`, the host publication of a committed artifact.
`publish` takes the `Committed` token by value, so one commit publishes at most once, and
the token only exists from the byte workflows. The checks come before any filesystem
operation: the lifecycle must be `Committed`, the destination identity must be the one the
commit authorized, and the private stage name must fit 255 bytes. The steps are: create the
stage exclusively beside the destination, write and sync it through the same handle,
publish with a hard link (which never overwrites), remove the stage and sync the directory.
A bare name syncs the current directory. Each outcome is explicit: `Published`,
`PublishedNotDurable`, `PublishedWithStage`, `Exists`, `StagingFailed` or `Ambiguous`, and
the stage is removed on every outcome that does not publish it. The filesystem is behind a
`Storage` trait; `StdStorage` is the standard one. These are native claims with no Lean
obligation, since the filesystem is outside the verified core.

`crates/vdiff-host/tests/publish.rs` has nine tests. Evidence is in
`evidence/m1e-publish.json` and `evidence/m1e-publish-logs/`: 10 steps, covering the
clean control, the control tests, six host mutants (the exists outcome, the directory sync,
the failed-stage cleanup, the ambiguous cleanup, the destination binding and the name limit), each rejected by a panic in `tests/publish.rs`, the restore and the restored
verify.

Not in this slice: crash durability beyond the directory sync, which is not claimed, and
reclamation of stage files left by a crash. M1e remains open. No M1e tag is present.

## M1e native SHA-256 digest provider

ADR 0020 adds the native digest. `vdiff_host::sha256::Sha256` implements the closed
`DigestProvider` (used by the closed `encode` and the bounded finalization) and the
host `StreamingDigest` (driven by the coordinator's digest scan). It is a hand-written
FIPS 180-4 SHA-256 with no external crate. A pinned `sha2` was tried and withdrawn:
`tools/verify.py` pins each native crate's dependencies to its inward path crates,
so adding a crate is a policy change for the project owner (`NATIVE_CRATES`), not
something this slice decides. The digest is the SHA-256 of exactly the bytes supplied,
a host assumption (ADR 0005). No Lean obligation is added.

`crates/vdiff-host/tests/sha256.rs` has four tests under `--locked`: the FIPS 180-4
vectors (empty, `abc`, the 448- and 896-bit messages, one million `a` bytes); the
padding boundaries (55, 56, 63, 64, 65, 119, 120, 128 bytes, and a mixed 300-byte
message) against Python `hashlib`; streaming equal to one-shot under every chunking
in the list, including empty chunks; and the encoded header carrying the SHA-256 of
the source, target and staged payload at offsets 48, 80 and 112.

Evidence is in `evidence/m1e-sha256.json` and `evidence/m1e-sha256-logs/`:
8 steps. They cover the clean control (the project verify), the control
tests, four host mutants (a one-shot digest of half the bytes, a streaming update
that drops its last byte, a finish that flips the last digest byte, and a padding
loop that stops one byte early), each rejected by a panic in `tests/sha256.rs`, the
restore, and the restored verify.

Not in this slice: publication and the CLI, the staging files and native file
storage, lifecycle and capabilities, the full historical mutation suite and the
independent review. M1e remains open. No M1e tag is present.

## M1d foundation and Rust checker implemented

- `Spec/Plan.lean` and `Proofs/Plan.lean` define and prove strict checking, exact coverage, the bridge from M1c reconstruction to strict validity, and lowering to the existing VDP1 `Document`.
- `Plan.check_ok_iff` characterizes acceptance independently with `Plan.Valid`. `Plan.diff_valid` closes the M1c F1/N1 strict-reading obligation using `diff_covers` and `diff_meaning`.
- Lowering preserves the full semantic script, has exact payload size, produces valid admitted documents, strictly round-trips under the supplied digest provider, and reconstructs the target through document events. These are specification-level claims only.
- `plan::validate(source, target, spans, policy)` returns a private `ValidatedPlan` borrowing the original slices and preserving the policy label. Its implementation is extracted and refined against `Plan.check`, including exact errors, termination, success for every valid plan, and the bound fields/accessors. It does not allocate, enforce caller quotas, or claim optimality.
- `vdiff-contracts::plan` contains `PlanError`, `PolicyId::{Unspecified, DpDeleteFirstV1}`, and the `DP_DELETE_FIRST_V1` spelling constant. Policy labels are caller assertions, not proof provenance.
- `conformance/plan.tsv` has 26 cases, with seven successes pinning literals, payload bytes, headers, reconstruction, and strict round trips in Lean. Rust reads every row for validation under both policy labels, including exact errors and handle binding. `PlanPublicFixtures.lean` instantiates the Rust theorem on 25 cases; the 64-bit MAX count remains covered by the Nat fixture, the native target, and the general refinement theorem because Aeneas leaves `usize` width abstract.
- At the validation checkpoint, the proof map had 80 entries, including eleven Rust checker obligations. Its audits covered 33 modules and 4,712 declarations with the unchanged axiom allowlist. All 15 tests passed: the checker agrees with an independent iterator oracle on 184,500 candidate/input triples and accepts the diff for all 65,025 binary pairs.
- `tools/mutations.py::plan_spec_mutations` adds five specification mutants, each with a witness and restored control. All 21 isolated pre-test steps passed, including five required semantic rejections; logs are under `.work/m1d-foundation-mutations/`. Full historical mutations and the complete evidence command have not been rerun.
- `tools/mutations.py::plan_rust_mutations` adds eight Rust mutants with successful extraction, semantic proof rejection, and failures in the plan tests. All 37 isolated steps passed, including 16 required rejections and final restoration/extraction/proof/tests. Its runner is `.work/check_plan_mutations.py`; logs are under `.work/m1d-rust-plan-mutations/`.
- `tools/verify.py` records pending implementation obligations and prevents milestone closure while they remain. The M1c artifacts are untouched; no M1d review pin or full evidence record was written.

## Encoder storage admission implemented

- `encoding::storage` computes exact payload and document sizes from the bound
  plan and checks source, target, operation and payload quotas. The complete
  size, including the 144-byte header, must fit native `usize`.
- `encoding::preflight` additionally checks staging capacity. Both are pure,
  allocation-free and fully refined, including errors, precedence, normal
  termination, success for every fitting request, and the `Plan.Admitted`
  invariant. They do not write bytes or create a finalized document.
- The private arithmetic fold is proved for every represented span slice; the
  document-length bridge is a separate specification theorem. The proof map
  now has 91 entries and nine new statement/contract bindings.
- Fresh `cargo xtask verify` passes all 91 required theorem checks. Audits import
  all 37 modules and check 5,078 declarations against the unchanged axiom allowlist.
- `conformance/encoding.tsv` has 19 shared cases linked to the seven valid plan
  fixtures, with Rust and kernel-checked Lean outcomes. The native arithmetic
  test checks 2,700 combinations against `u128`, including exact `usize::MAX`
  boundaries without enormous allocations. There are 17 Rust tests total.
- `tools/mutations.py::encoding_mutations` covers eleven Rust arithmetic/quota/
  capacity mutants and two specification mutants with witnesses and controls.
  Its isolated runner is `.work/check_encoding_mutations.py`; logs are under
  `.work/m1d-encoding-mutations/`. All 49 Rust-section steps passed, with 22
  required rejections. The separate specification pre-test passed nine steps
  with two required rejections; its runner is
  `.work/check_encoding_spec_mutations.py` and its logs are under
  `.work/m1d-encoding-spec-mutations/`. Both sections are called by the full gate.
- Avoid naming Rust parameters `plan` when invoking its methods: the pinned
  extractor lets the generated parameter shadow the Lean `plan` namespace.

## Payload lowering and spooling implemented

- `encoding::spool` takes the bound validated handle, limits and actual output
  slice. It preflights before writes. Errors preserve the whole buffer; success
  clears the 144-byte header, writes the exact VDP1 payload at offset 144, and
  preserves the suffix after the admitted total. It allocates no literal pool.
- `Spec.Encoding.payloadFrom_eq` relates direct target traversal to the existing
  `Vdp1.payload (Plan.literals target spans) spans`. `Refinement/Spool.lean`
  proves u64 byte emission, opcode selection, per-span output/cursor advances,
  payload traversal and the public spool, including termination and errors.
- The refinement assumes `PlanWf`, which strict validation establishes for the
  private Rust handle. It does not assume quota or capacity admission. Success,
  rejection and termination have public statements and contract bindings. A
  separate specification theorem pins the invalid zero magic before finalization.
- All 19 shared encoding fixtures now check Rust/Lean staging bytes or complete
  error atomicity. Rust runs both policy labels. Additional native tests cover
  24 u64 byte/range combinations, multiple insertions, counts 256/257 and header
  reuse. There are 19 Rust tests and 103 proof-map obligations.
- Fresh `cargo xtask verify` passes all 103 obligations, with 38 imported
  modules and 5,394 declarations under the unchanged axiom allowlist. Logs are
  `.work/spool-verify.log` and `.work/spool-tests.log`.
- The integration test includes `apply.rs` as a private module so its included
  `encoding.rs` can call the same private `copy_bytes`; extracted sources still
  contain no conditional compilation or public unchecked helpers.
- `tools/mutations.py::spool_mutations` is wired into the full gate. Its isolated
  runners are `.work/check_spool_mutations.py`,
  `.work/check_spool_tail_mutations.py` and `.work/check_spool_header_mutations.py`,
  with corresponding `.work/m1d-spool*-mutations/` logs. It covers low-byte reduction, u64 division,
  INSERT opcode, length-field offset, KEEP cursor, literal offset, header byte
  and header clear length. All eight extract and fail both proof and native
  tests (16 required rejections). Pre-testing was split into three batches
  after hardening the proof scripts; all restored controls pass. The selected
  38 successful steps are in `.work/spool-mutation-summary.json`. The full
  historical mutation/evidence run and independent review are still pending.
- A shifted length field now has an explicit arithmetic proof obligation.
  The staging theorem uses a local `maxRecDepth 4096` so the 143-byte-clear
  mutation reaches false byte equality instead of an elaborator depth error.
  Keep semantic rejection markers strict; do not accept mechanical failures.

## Complete header/digest finalization implemented

- `vdiff-contracts::encoding::DigestProvider` defines immutable host digest
  evaluation returning `[u8; 32]`. Its correctness and normal termination are
  explicit assumptions, not a SHA-256 implementation or a logical axiom.
- `encoding::encode` spools the bound plan into the actual output, then digests
  the complete source, complete target and exact `out[144..total]` in order.
  It writes the complete header only after all three calls. Provider panic or
  divergence returns no successful encoding; discard staging. Production VDP1
  requires SHA-256 because the wire algorithm remains 1.
- Private `write_header` and the complete encoder are refined in
  `Refinement/Finalize.lean`. `encode_refines` pins `Plan.lower ... .encode`,
  unchanged slice length and detached policy. Public success is nonvacuous and
  preserves the suffix. Public `encode_rejects` assumes no provider contract:
  admission failures leave the whole buffer unchanged without evaluating it.
- Detached `Encoded` contains exact `Storage` and the handle's policy label.
  This does not certify provenance/optimality or authorize publication.
- `conformance/finalized.tsv` has all 19 admission rows: eight complete byte
  encodings and eleven errors. `FinalizedFixtures.lean` has a total toy-provider
  witness and instantiates the extracted encoder for every row. Native tests
  run both policies, record exact digest arguments/order, require zero calls
  on errors, decode/apply produced patches, check wide counts and all 96 varying
  digest bytes, and inject provider panic at each call.
- `cargo xtask test` passes all 21 tests (`.work/final-tests.log`). Fresh
  `cargo xtask verify` passes all 110 obligations, imports 40 project modules,
  and audits 5,568 declarations under the unchanged axiom allowlist
  (`.work/final-verify.log`).
- Nine finalization mutants are wired into `tools/mutations.py`; isolated
  pre-testing uses `.work/check_finalize_mutations.py` and the tail runner
  `.work/check_finalize_tail_mutations.py`, with corresponding
  `.work/m1d-finalize*-mutations/` logs. The first five pass proof/native checks.
  The initial shifted-payload attempt hit elaboration depth and was not counted.
  `encode_refines` now explicitly proves the slice length equals admitted
  payload length, uses local `maxRecDepth 4096`, and tolerates removal of the
  policy accessor so a policy mutant reaches its false postcondition. The tail
  run rejected shifted payload semantically, but a swapped digest exhausted
  heartbeats and was not counted. Final header composition now runs only
  after the actual header rewrite succeeds. The last three are pre-tested
  by `.work/check_finalize_metadata_mutations.py`; swapped digests now reject
  semantically and natively. No Rust/API/statement change was needed.
  The full gate also adds a vacuous `encode_success` mutation that must fail
  the reviewed Contract binding.
- The independent reviewer reviewed M1d in a disposable copy and wrote
  `evidence/m1d-independent-review.md`. It independently passed 21 native
  tests and fresh verification, plus a false-success-claim Contract mutation.
  No blocking finding was reported; the record and two proof-script re-review
  addenda are in `evidence/m1d-independent-review.md`.

## M1d closure and next work

All implementation, fixture, proof, mutation and review obligations are closed.
`evidence/m1d.json`, `evidence/m1d-mutations.json`, the 309 corresponding logs,
and `evidence/m1d-review-pin.json` record the complete successful run. The author
report's final section records the executed gates and post-run integrity checks.

The first full attempt exposed duplicate `error-kind` step names in the
normalization and DP sections, which overwrote three logs. It is not valid
closure evidence. The DP case is now `diff-error-kind`, and the runner rejects
any duplicate name before execution or log writes. A focused probe passed;
the independent reviewer re-reviewed and re-pinned this gate repair. Partial
attempt logs are retained in `.work/m1d-evidence-attempt1*`; the complete rerun
has 309 unique names and every log matches its recorded hash.

The M1e extraction bridge, engine move, cell/byte admission and native reference
allocation are implemented in the sections above. Next are fuel/sliced execution,
job-wide snapshot/staging admission and kernel transitions.
The original M1e assignments are listed below; those sections record progress.

The encoder does not add a production SHA-256 provider, disk spool, lifecycle
publication, or engine optimality claim. Digest-provider correctness and normal
termination remain explicit host assumptions.

Records under `evidence/` for the earlier M1e slices (admission, boundary, checking, cleanup,
coordinator, digest, fuel, host-checking, initialization, latched-decoder, sliced, workspace and
workspace-recheck) are historical: they record the tree of their own checkpoints. Only the slice
records regenerated for the current tree (the lifecycle, publication, workflow, SHA-256, encoding,
cleaning and reference-cleaning records, and the full run) describe the present code.

## Already assigned to M1e

The user explicitly activated a persistent goal on 2026-10-12 covering **all
known remaining M1e work**, through local milestone closure. The user paused that
goal at a checkpoint; the dropped work was later restored and the bounded
initialization slice is committed below. Track completion
against this list and `tools/verify.py::PENDING_OBLIGATIONS`:

- [x] Cumulative fuel ledger with protected cleanup allowance (ADR 0009).
- [x] Bounded DP/traceback, useful-grant progress and arbitrary finite partition
  equivalence for the actual extracted session (ADR 0010).
- [x] Bounded initialization with native ledger adapters (ADR 0011).
- [x] Cumulative job coordinator owning one ledger across preparation and DP (ADR 0012).
- [x] Bounded strict checking session with unit-by-unit proof and shared-precedence checks (ADR 0013).
- [x] Checking phase under the job coordinator: owned ledger, composed DP and checking (ADR 0014).
- [x] Bounded cleanup scan of a job buffer, driven through the coordinator's cleanup pool (ADR 0016).
- [x] Bounded spool (codec) session, driven through the coordinator's encoding phase (ADR 0017).
- [x] Bounded digest scans: the verified chunk cursor, with a host streaming provider driven through the coordinator (ADR 0018).
- [x] Encoding finalization: the digest values written into the header, as a bounded unit under the coordinator (ADR 0019).
- [x] Job-wide bounded immutable snapshots and no-clobber file publication; file-backed spooling and native input storage are post-M1e (ADR 0025).
- [x] Reference table cleaning through the cleanup pool before the diff commits (ADR 0024).
- [x] Latched decoder errors: the public `Stream` handle latches its first error (ADR 0015).
- [x] Pure lifecycle and generational capabilities: tentative versus final validation,
  cancellation cutoff, checked identity exhaustion and single-use commit bound to the exact
  sealed artifact and destination authorization (ADR 0021).
- [x] SHA-256 digest provider for the closed and streaming contracts (ADR 0020).
- [x] Native no-clobber publication with explicit ambiguous and durability outcomes (ADR 0022).
- [x] Byte diff/apply CLI and end-to-end hostile/fault tests (ADR 0023; the cleaning phase is done in ADR 0024; file-backed storage is post-M1e, ADR 0025).
- [ ] Full M1e semantic mutation evidence, separate independent review and fixes,
  current review pin, final evidence/coverage/docs, local commit and `m1e` tag.

Each implementation slice retains independent Lean specifications, extraction
refinement, public Statements/Contract bindings, shared fixtures and mutations.
M1e remains open until every item is discharged. Later roadmap milestones are
not implied to be implemented by this goal.

These are in the plan's M1e row or the ADRs:
- fuel accounting and sliced execution of the reference diff (section 5.3);
- admission that enforces the configured cell or workspace limit before allocating the solver's table;
- settling multi-crate extraction, and moving `dp` from `vdiff-check` to an engine crate before the kernel depends on `vdiff-check` (section 11.1);
- tentative versus final admission, cancellation, and commit tests (plan, end of the slices section).

## How each milestone was run

1. An ADR in `spec/`, then the Lean spec, proofs at specification level, Rust, `cargo xtask extract`, and refinement in `formal/VerifiedDiff/Refinement/`.
2. Public theorems in `Public.lean`. Reviewed statements in `Statements.lean`, each bound in `Contract.lean`, so weakening a claim fails the build.
3. Gates in `tools/verify.py`:
   - set `MILESTONE`, `SCOPE` and the `REVIEWED` list;
   - add the required obligations in `coverage()`;
   - update the evidence `fixtures` and `excluded` entries;
   - keep `evidence/proof-map.json` in its compact one-object-per-line format.
4. Fixtures go in a TSV under `conformance/`. `python3 tools/fixtures.py` renders kernel-checked Lean modules, and `verify` fails if they are stale. Rust tests read the same TSV.
5. Mutations go in `tools/mutations.py`, in a milestone section. Each Rust mutant must extract, fail the refinement with a semantic marker (`unsolved goals`, `omega could not prove` or `scalar_tac failed`), and fail the Rust tests with a panic in the right files. Specification mutations need a witness and an unmutated control.
6. Pre-test a new mutation section in a snapshot before the full run. The M1c helper script lived in the scratchpad and took about 6 minutes; it is easy to recreate from `mutations.snapshot()`.
7. Write the author's report `evidence/<m>-review.md`.
8. Run the independent review: a separate agent reviews in disposable copies and writes only `evidence/<m>-independent-review.md`. Fix its findings and ask for a re-review.
9. Run `cargo xtask review-pin`, then `cargo xtask evidence`. Fill in "Executed technical gates", mark the milestone closed in `first-tool-plan.md` and `README.md`, commit, and tag.

Commands: `cargo xtask test | extract | verify | mutations | evidence | review-status | review-pin`. Run `lake build` from the repository root, not from `formal/`.

## Lessons from completed milestones

- **Avoid proof-placeholder spellings for Rust function names.** The generated-source gate rejects the standalone words `axiom`, `sorry` and `admit`, including qualified function names. The fuel constructor is `new_ledger`; do not weaken that gate for a naming collision.
- **Unique mutation names.** The runner now rejects duplicate step names before executing or overwriting logs. Always check retained log hashes against the final mutation records before committing evidence.
- **One shared extracted model.** The M1e verification root resolves this by
  making dependency leaves reachable in one graph; see the new ADR. The pinned Aeneas gives a generated enum's `Discriminant` instance a global name such as `instDiscriminantKindIsize`. Two models that share `vdiff_contracts::span::Kind` cannot be imported together. A facade crate that only re-exports others extracts nothing.
- **Avoid nonlinear index arithmetic in Rust.** Carry a row offset instead of computing `i * width`. Products leave overflow goals that `scalar_tac` and `omega` cannot discharge after substitution.
- **Charon and Aeneas share common subexpressions,** so the model's shape can differ from the source. A manual `let* … ← X_spec` chain then breaks on the mutant: unification fails, or "LE.le is not a supported spec statement" appears when a precondition is left unsolved. Neither carries a semantic marker. Use shape-preserving mutants, or shape-agnostic proofs: `step*` followed by an `all_goals` finisher that rederives values and closes with `omega` or `scalar_tac`.
- **Derive branch facts with `scalar_tac`, not by coercing hypotheses.** For example, write `have : x ≤ y := by scalar_tac`, not `:= hle`. A mutated comparison then fails semantically.
- **State rewrite helpers generically** (`∀ x, (l.set i x).take … = …`), so a different written value leaves a false goal rather than a failed rewrite.
- **Supply preconditions as `have`s** before calling a spec through `let*`. Unsolved preconditions become goals in an unexpected order.
- **`by` inside `⟨…⟩` swallows the following commas.** Parenthesize: `⟨rfl, fun _ h => (by cases h), ?_⟩`.
- **`try simp only [WP.spec_ok]`:** `step` sometimes reduces the `ok` already. The framework substitutes branch equalities such as `k = out.len` into the goal; recover with `have : (Slice.len out).val = k.val := by scalar_tac`.
- **A mutated definition is caught first by its `rfl` equation lemma,** and later proofs elaborate against that failed lemma. To show a downstream theorem rejects the mutation, restate the equation lemma consistently.
- **Kernel `decide` needs structural recursion.** For the Lean fixtures, recursive definitions use the row-function pattern `distRow x a (dist a)`; well-founded definitions would not reduce.
- **`cargo test` stops at the first failing target,** so the gate uses `--no-fail-fast`. Shared helpers mean one mutant can break several suites.
- **Don't build in the working tree during `evidence`'s `verify` phase.** The mutation phase runs in its own snapshot, so edits are then safe for builds, but they make the final input-hash check fail. Rerun the evidence after any edit to an input.

## Constraints

- **Git:** local commits and tags only. Never push or merge into `main`, and never use a bare `git stash`.
- **Commit trailers:** every commit message ends with the generating agent's
  co-authoring trailer. Earlier slices used
  ```
  Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
  Claude-Session: https://claude.ai/code/session_01KJu1L9GjD4RTcsn6PE1H7i
  ```
  and Vibe sessions use
  ```
  Generated by Mistral Vibe.
  Co-Authored-By: Mistral Vibe <vibe@mistral.ai>
  ```
- **Decisions:** the owner asked for roadmap decisions to be weighed and made autonomously, with the rationale recorded in the ADR and the plan, and work to continue. Report the outcomes faithfully.
- **Toolchain:** Lean 4.31.0, Aeneas `d119a474`, Charon `79801650`, extraction Rust `nightly-2026-09-17`, runtime Rust 1.88.0, target `aarch64-apple-darwin`. The toolchain lives under `.toolchains/aeneas` and is installed by `tools/bootstrap.py`.

## Where to read

- `first-tool-plan.md`: the roadmap and the status of each milestone.
- `verified-diff-patch-spec.md`: the engineering specification, cited by section number throughout.
- `spec/0001`–`0005`: the decision record for each milestone.
- `evidence/*-review.md` and `evidence/*-independent-review.md`: the claims, the gaps, and the review findings with their resolutions.
- `formal/VerifiedDiff/Statements.lean`: every reviewed claim in one place.
