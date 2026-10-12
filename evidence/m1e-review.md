# M1e author report — extraction boundary and reference workspace

M1e is **open**. The first checkpoint (`085aa2d`), recorded below, preserves the M0–M1d contracts while moving
reference DP out of the checker. It does not implement kernel admission,
fuel/sliced execution, latched decoder errors, lifecycle, publication or CLI.
The second checkpoint (`7b81e9a`) adds pure cell admission; the third adds byte
workspace admission and native reference-buffer allocation. Both are recorded below.
The closed baseline and its independent review remain reproducible at `m1d`.
No M1e independent review or milestone closure is claimed here.

## Architecture and correspondence

- `vdiff-engine::dp` owns the unchanged reference solver and its integration
  tests. Its only production dependency is `vdiff-contracts`; checking and
  application are exercised through a dev-dependency on `vdiff-check`.
- `vdiff-check` depends only on contracts. The shared kind comparator moves
  unchanged to `vdiff-contracts::span::same_kind`, retaining its refinement.
- The unpublished `vdiff-verify` crate supplies nine thin extraction roots.
  Charon includes and starts from both production crates and the root. One
  Aeneas model defines shared contract types once. Refinements refer directly
  to the actual dependency functions, never to an assumed wrapper model.
- A re-export-only probe with explicit starting points produced complete LLBC
  bodies but an incomplete Lean model: Aeneas's `simplify_trait_calls` filters
  unreferenced external functions. The explicit calls resolve that failure
  without changing the pinned tools or rewriting generated code.
- All 82 previous generated function definitions match after accounting for
  namespaces and whitespace; the nine extra definitions are root wrappers.
  This comparison is a diagnostic, not a substitute for the refinements.
- All 110 proof-map obligations remain required. Handwritten imports, public
  and reviewed statements, fixture templates, and model/source names follow
  the new namespaces. The contracts themselves are unchanged.

`spec/0006-m1e-kernel-boundary.md` records the decision and trust boundary.
Dependency extraction uses optimized MIR, under the pinned Charon settings.
Runtime and extraction use the same source files, target and overflow checks.
The configuration gate checks all four contributing crates, exact dependency
roles, absent build/feature/conditional selection, and unpublished root status.
Extraction checks every proof-map definition and all four plan accessors,
plus uniqueness of the emitted shared contract types. Fresh-file membership,
module/theorem/axiom audits and reviewed Contract bindings still apply.

## Validation

The disposable implementation probe built all 40 project modules and audited
5,578 declarations with only `propext`, `Classical.choice`, and `Quot.sound`.
Native `cargo xtask test` passes all 21 tests after the move, including the
65,025-pair DP oracle and the 184,500-candidate strict checker oracle.

Fresh working-tree `cargo xtask verify` passes all 110 obligations, imports
all 40 modules, and audits 5,578 declarations under the unchanged axiom allowlist
(`.work/m1e-verify.log`). Native results are in `.work/m1e-tests.log`.
Focused validation passed **21 retained steps with 11 required rejections**;
source hashes, exact commands and retained log hashes are in
[`m1e-boundary.json`](m1e-boundary.json), with logs in `m1e-boundary-logs/`.
`m1e-boundary-runner.py` reproduces the selection from a clean repository
working directory (its `.work/m1e-boundary-mutations` destination must be absent). The first verification and
mutation attempts were interrupted by disk exhaustion and do not count as
passing evidence. Rebuildable local toolchain caches were removed; sources and
installed binaries were retained. Verification then passed from fresh extraction
and rebuilt project proofs. The focused suite was restarted after disk cleanup.

The focused suite exercises the new boundary gate, a missing root call, the
moved shared comparator, engine tie-break, and a payload digest start shifted
from 144 to 143. All restored extraction, proofs and native tests pass. An
alternative payload-to-target substitution produced a tactic `Step failed`
error and was discarded; its extraction/proof steps are excluded from the
retained record. The successful prefix was hash-checked before resuming with
the shifted-range mutant, and all source/configuration hashes still match.
Semantic mutants must extract successfully, fail on a semantic proof obligation,
and panic in the corresponding native tests; mechanical errors do not count.
The full historical mutation suite is updated for moved paths and namespaces
but is not claimed rerun for this partial M1e slice.

## Next work at the boundary checkpoint

Specify configured cell/workspace admission before allocation, then fuel and
sliced DP execution. Their success/error, exact-boundary, cancellation and
slice-equivalence contracts must precede kernel implementation. Later M1e
work includes decoder error latching, lifecycle/capability and single-use commit
transitions, native staging/publication and CLI. Full mutation evidence and a
separate independent review are required before closing and tagging M1e.

## Pure cell admission checkpoint

[ADR 0007](../spec/0007-m1e-reference-admission.md) defines exact table counts,
inclusive cell quotas and overflow-first errors. New `vdiff-kernel` depends
only on contracts and performs no allocation. Its independent specification
uses Nat multiplication; Rust uses guarded successors and division before
multiplication. Unconditional refinement includes every success and error,
with public termination, nonvacuous success, soundness, exact rejection and
agreement with the separate engine's extracted `cells` function. Eight new
Statements/Contract/proof-map bindings preserve all previous 110 obligations.

The extraction root now has ten thin calls, and configuration checks cover all
five contributing crates. A new negative dependency check forbids kernel to
engine dependencies. Three Rust mutants change quota equality, the quota error
and the reported count; they must extract, fail semantic proof obligations and
fail native admission tests. A weakened success statement must fail Contract.

Twenty shared cases cover inclusive quotas, empty inputs, native MAX boundaries,
successor/product overflow and precedence. Nat fixtures check all 20 on the
recorded 64-bit target; 10 portable cases instantiate the extracted Rust theorem.
The native u128 oracle checks 17,536 input/limit combinations without huge
allocations. A cross-crate test uses the admitted count to allocate a small
table, run the reference diff and strictly validate its plan.

Fresh `cargo xtask verify` passes all 118 required obligations, imports 44
project modules and audits 5,741 declarations with only `propext`,
`Classical.choice` and `Quot.sound`. All 24 native Rust tests pass.
`python3 evidence/m1e-admission-runner.py` reproduces the focused selection
from the repository root in a unique disposable directory under `.work/`.

The focused run passed **27 steps with 13 required rejections**, retained in
[`m1e-admission.json`](m1e-admission.json) and `m1e-admission-logs/`. Every
source/configuration and log hash matches. The quota-equality and wrong-error
mutants leave false semantic goals; the wrong-count mutant demands `m = 0`
without that assumption. All three extract successfully, fail `scalar_tac` in
the admission refinement and panic in native admission tests. The weakened
success theorem fails its Contract binding, and the kernel-to-engine dependency
fails configuration. Clean and restored full verification and native controls
pass. This is focused slice evidence, not a full M1e historical mutation run.

This is a pure preallocation decision. There is still no native job driver
that enforces it, no conversion to bytes or total workspace budget, and no
allocator guarantee. Fuel/slicing, decoder latching, kernel lifecycle,
capabilities/cancellation/single-use commit, native staging/publication and CLI
remain pending. Historical boundary records describe `085aa2d`; they are not
current-source evidence for this later checkpoint. Full M1e mutation evidence
and independent review remain pending.

## Workspace bytes and native allocation checkpoint

[ADR 0008](../spec/0008-m1e-reference-storage.md) defines the exact table and
worst-case span reservations, independent inclusive quotas and deterministic
error order. `buffer_bytes` and `reference_storage` in the contracts-only kernel
are extracted and totally refined against Nat arithmetic. The success predicate
lists every representation, allocation and policy bound independently of the
branching implementation. Seven new Statements/Contract bindings bring the
required proof map to 125 obligations, preserving the earlier cell API.

`vdiff-host::ReferenceWorkspace` is a separate native boundary. It supplies
actual element sizes including padding, admits before either reservation,
fallibly reserves/initializes private buffers, binds both input lengths and
returns a strictly validated plan. The plan's borrow prevents buffer reuse
while it remains held. No buffers grow during `run`. The native source is
reviewed and tested but not extracted: std allocation, ABI layout, orchestration
and buffer destruction remain host assumptions. The five extracted crates still
have no conditional/build/feature selection; native unit tests use `cfg(test)`
outside that claim. Its manifest/dependency boundary is checked separately.

Fresh verification passes all 125 obligations, imports 48 modules and audits
6,181 declarations against `propext`, `Classical.choice` and `Quot.sound`.
All 30 native tests pass. Twenty-six shared cases cover quota equality,
zero-sized layouts, per-allocation bounds, multiplication/combined overflow and
error precedence. Fifteen portable cases instantiate the Rust theorem in Lean;
MAX/HALF cases run as Nat and native fixtures. An independent u128 oracle checks
28,992 combinations. Native tests inject first/second reservation failures,
check no reservation on admission error, bind both input lengths and verify
exact requested byte budgets and reuse without capacity/pointer changes.

Focused validation passes **55 steps with 27 required rejections**, retained in
[`m1e-workspace.json`](m1e-workspace.json) and `m1e-workspace-logs/`. All 118
source/configuration hashes and all 55 log hashes match. The reproducible runner
is `python3 evidence/m1e-workspace-runner.py`; it creates a unique disposable
directory under `.work/`. The selection includes the prior admission mutants,
configuration/root checks, four new arithmetic/quota/total mutants, both
weakened success contracts and three native-only orchestration mutants.

All four new core mutants extract successfully and fail `scalar_tac` on semantic
goals in `Refinement/Workspace.lean`, then panic in native workspace tests. They
do not count tactic-shape, unknown-identifier or heartbeat errors as evidence.
The native-only mutants bypass caller quotas or swallow first/second reservation
errors and panic in the corresponding host tests; no extraction proof is claimed
for these. Both clean and restored controls pass full fresh verification and
all native tests. The full historical M1e mutation suite is not claimed rerun.

The budget is requested element storage, not allocator metadata/excess or RSS.
Inputs are borrowed; no filesystem snapshot or publication claim is made.
Initialization and execution remain synchronous and unsliced. Fuel/slicing,
job-wide snapshot/staging admission, decoder latching, kernel lifecycle,
capabilities/cancellation/single-use commit and CLI/publication remain pending.
Historical focused records describe their earlier commits; full M1e mutation
evidence and separate independent review are still required before closure.

## Cumulative fuel ledger checkpoint

[ADR 0009](../spec/0009-m1e-fuel-ledger.md) defines the split between computation
and protected cleanup, one outstanding grant, useful positive minimum grants,
actual-work settlement, unchanged state on errors and irreversible cleanup.
The private Rust ledger is neither Copy nor Clone. Observed balances include
any pending grant; they are not permission to dispatch a second invocation.
The later coordinator must bind this ledger to one job and settle before
processing every normal outcome. Fault recovery may conservatively settle the
entire grant once the worker cannot continue; no service integration is claimed.

The independent Nat model proves preservation and no replenishment for arbitrary
finite action sequences, useful-grant success/exhaustion, exact charging and
cleanup-pool isolation. Complete extraction refinement covers all operations;
settlement assumes the state invariant established by the constructor and
preserved by the transition proofs. Twenty-seven additional Statements/Contract
bindings give 152 required obligations. Fresh verification imports 52 modules
and audits 7,032 declarations with the unchanged logical-axiom allowlist.

All 33 native tests pass. Twenty-nine shared traces cover initial admission,
zero fuel, exact and insufficient minima, repeated grants/settlements, errors,
cleanup switching and native MAX boundaries. Fifty-three portable transitions
instantiate the Rust refinement; all traces have kernel-checked Nat outcomes.
The independent u128 oracle records cumulative spending against fixed pool
limits across 87,846 four-action traces. A 10,000-iteration test charges one unit
per slice until computation exhausts, then spends cleanup. These complement the
proofs; they do not turn the synchronous DP or native allocation into slices.

Focused evidence passes **36 steps, including 19 required rejections**, retained
in [`m1e-fuel.json`](m1e-fuel.json) and `m1e-fuel-logs/`. Every one of 127 source/
configuration hashes and 36 log hashes matches. All nine mutants extract and
fail semantic goals directly in `Refinement/Fuel.lean`, then panic in native
fuel tests: cleanup admission/isolation, grant capping, actual charging,
duplicate reservation, minimum/report equality, cleanup transition and release.
No tactic-shape, unknown-identifier or heartbeat failure is counted. A weakened
useful-grant success theorem fails its Contract binding. Both clean and restored
fresh full verification and native controls pass.

Reproduce with `python3 evidence/m1e-fuel-runner.py`; it creates a unique
disposable tree. This is focused evidence, not the full historical M1e suite.
The ledger does not authenticate external reports; job/request/generation
correlation belongs to the pending coordinator/capability work. Full historical
M1e mutation evidence and independent review remain pending. Earlier focused
artifacts refer to their historical checkpoints.
