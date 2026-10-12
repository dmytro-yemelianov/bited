# M1e author report — extraction boundary and cell admission

M1e is **open**. The first checkpoint (`085aa2d`), recorded below, preserves the M0–M1d contracts while moving
reference DP out of the checker. It does not implement kernel admission,
fuel/sliced execution, latched decoder errors, lifecycle, publication or CLI.
The second checkpoint adds pure cell admission, documented at the end of this report.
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
