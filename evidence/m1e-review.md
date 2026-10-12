# M1e author report — engine/checker extraction boundary

M1e is **open**. This first slice preserves the M0–M1d contracts while moving
reference DP out of the checker. It does not implement kernel admission,
fuel/sliced execution, latched decoder errors, lifecycle, publication or CLI.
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

## Next work

Specify configured cell/workspace admission before allocation, then fuel and
sliced DP execution. Their success/error, exact-boundary, cancellation and
slice-equivalence contracts must precede kernel implementation. Later M1e
work includes decoder error latching, lifecycle/capability and single-use commit
transitions, native staging/publication and CLI. Full mutation evidence and a
separate independent review are required before closing and tagging M1e.
