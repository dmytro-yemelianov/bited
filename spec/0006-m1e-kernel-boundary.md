# M1e engine/kernel boundary and extraction

Status: unified extraction selected. M1e is open; M1d remains the closed
baseline at tag `m1d`.

## Required boundary

Section 11.1 requires the kernel to depend inward on contracts and checking,
without depending on the diff engine. The reference DP currently lives in
`vdiff-check` only because separately generated models redeclare shared
contract enums and collide on their generated `Discriminant` instances.
The algorithm must move to `vdiff-engine` before introducing a kernel
dependency on `vdiff-check`.

The split must preserve the existing `dp-delete-first-v1` algorithm, strict
plan validation, codec behavior, and all 110 proved obligations. Generated
Lean must continue to come directly from the pinned Charon/Aeneas toolchain;
no text rewriting or handwritten replacement of generated bodies is allowed.

## Extraction probe and decision criteria

Probe a verification-only root crate that depends on both production crates.
Use Charon's explicit dependency starting points and inclusion rules to
extract their computational code into one LLBC graph and one Lean model.
Shared contract types should then have exactly one definition. This root
must not become a dependency of the production engine, checker, or kernel.

A re-export-only root without explicit dependency starting points previously
extracted nothing. The probe must therefore demonstrate the presence of the
actual engine and checker bodies, including private loop helpers, rather
than treating successful empty extraction as evidence.

Acceptance for this first M1e slice:

- `vdiff-check` has no production dependency on `vdiff-engine` or the
  verification root; the engine depends only on contracts.
- The extracted model contains all existing covered engine/checker functions
  and exactly one copy of each shared contract type; Lean imports it normally.
- Existing public statements and all 110 proof obligations remain proved
  against those actual extracted functions, with the same axiom allowlist.
- The native exhaustive and shared-fixture tests still pass after the crate
  move, including end-to-end engine/checker use through test-only dependencies.
- Fresh extraction checks every emitted file and covered crate configuration;
  mutations target the moved source and reject semantic regressions.

If dependency starting points do not work on the pinned toolchain, investigate
explicit thin root entry points that reach the same bodies. If neither works,
record the failed construct before selecting a toolchain change. Separate
duplicate contract universes, generated-source patching, and unproved external
models are not acceptable substitutes for the existing correspondence.

## Selected extraction boundary

The disposable probe found that explicit Charon starting points do include
the dependency bodies in LLBC, but Aeneas's `simplify_trait_calls`
prepass keeps external functions only when a body references them. Consequently
a re-export root produces a compiling but incomplete model: public leaves such
as `diff`, `encode`, `validate`, `apply`, and `apply_patch` disappear.

Use the unpublished `vdiff-verify` crate with thin calls in `roots` to keep
those leaves reachable. Charon starts from this root, checker and engine,
with explicit inclusion of checker, engine and contracts. Aeneas produces
one `Generated/VdiffVerify.lean` directly. Refinements name the actual
`VerifiedDiffRust.vdiff_check.*` and `VerifiedDiffRust.vdiff_engine.*` functions,
not the wrappers. There are no extra wrapper assumptions. The runtime engine
depends only on contracts; checker is its dev-dependency for integration tests.
The verification root depends on all three and is never a runtime dependency.

Move the unchanged span-kind comparator to `vdiff-contracts::span::same_kind`
so both production crates share its implementation and refinement. Move DP's
integration tests with the engine; they still exercise checking and application.

Dependency bodies use the optimized MIR available across crate boundaries;
the pinned Charon disables optimizations it can. The probe's existing generated
function bodies agree with the M1d model after namespace and whitespace changes.
The compiler/extractor trust boundary is unchanged: the fixed runtime and
extraction compilers use the same sources, target and overflow-check setting.
All four contributing crates are checked for conditional code/build selection
and their reviewed dependency directions. The complete fresh model and all
existing refinements must pass; matching model text alone is not a proof.

Extraction also checks that every proof-map function (including all four
validated-plan accessors) has exactly one emitted definition, and that emitted
shared contract types are unique. Removing a root call must fail this check
even if Charon and Aeneas exit successfully. Existing fresh-file membership,
Lean module, theorem, axiom and reviewed-contract checks remain required.

## Remaining M1e work

This crate split does not close M1e. Configured cell/workspace admission before
allocation, fuel accounting and sliced DP execution, latched decoder errors,
pure lifecycle and capability transitions, cancellation and single-use commit,
native staging/publication behavior, and the CLI remain subsequent slices.
Their contracts and acceptance cases must precede their implementations.
