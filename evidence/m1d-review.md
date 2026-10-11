# M1d author report: plan validation, storage admission, and specification lowering

Status: in progress. This is an author report, not an independent review or a
milestone-closure record. Rust plan checking and encoder storage admission are
implemented and refined.
Rust lowering, encoding, bounded payload spooling, and finalization refinement
remain pending.

## Contract and proof claims

The representation and error precedence are fixed in
`spec/0005-m1d-plan-lowering.md`. `Spec/Plan.lean` defines a strict input-bound
reading separately from the executable checker. KEEP checks both ranges and
compares their actual contents. INSERT checks target bounds before taking its
bytes. Both inputs must be completely consumed. Canonicality is required, but
optimality is not: a fixture accepts delete-one/insert-one for an identity whose
optimal cost is zero.

The foundation added ten obligations to the proof map, all explicitly marked
with no Rust function or extracted model. Each has a separate proposition in
`Statements.lean` and a binding in `Contract.lean`. They cover:

- exact checker acceptance;
- strict reading's coverage and reconstruction;
- strict reading from coverage and reconstruction;
- strict validity of the M1c reference diff;
- preservation of the full semantic script by literal selection;
- reconstruction of the target by the lowered VDP1 document (`P-08` at
  specification level);
- exact payload length, `9 * span_count + inserted_byte_count`;
- document validity under caller quotas, representable fields, byte-valued
  literals, and a digest provider returning 32 bytes;
- strict decoding of the finalized document's encoding;
- document-event application to sufficient staging, producing the target and
  preserving the unused suffix.

The M1c strict-reading obligation is now discharged without treating
`planEdits` as a validity checker: `reads_of_coverage_meaning` uses coverage to
exclude truncation and reconstruction to recover equality of kept ranges.
`diff_valid` applies that result to `diff_covers`, `diff_meaning`, and
`diff_canonical`.

Digests remain function parameters. `DigestShape` says only that the result is
32 bytes, and does not assume or prove SHA-256 correctness. The tests use an
explicitly named toy provider to make source, target, and payload digest inputs
observable. The application theorem describes the already specified VDP1
events; it is not an M1d Rust encoder refinement.

## Rust validation and input binding

`vdiff-check::plan::validate` refines `Plan.check` for all represented byte and
span slices, with no validity or admission precondition. Private helpers cover
byte comparison, the per-span checked cursor transition, and plan traversal.
The proof prevents indexing failures, overflow, panic, or divergence on every
represented input. Errors match the specification exactly, including precedence.

Success returns a private `ValidatedPlan` borrowing the original source, target,
and spans, together with the original caller-supplied policy label. The public
success theorem accepts every strict canonical plan; the soundness theorem
establishes `PlanWf` and equality of all four bound fields. The read-only
accessors are extracted and proved. Safe Rust privacy and shared borrows prevent
external unchecked construction or mutation of the bound inputs while the
handle is used. These language guarantees remain within the existing compiler
and translation trust boundary.

The policy label carries no proof provenance. Both `Unspecified` and
`DpDeleteFirstV1` undergo the same validation, including an accepted nonoptimal
identity plan. `DP_DELETE_FIRST_V1` pins the label spelling in `vdiff-contracts`
and is checked by the native fixtures; the Rust refinement preserves the typed
policy field. Detached result/evidence metadata remains pending.

The validation slice added eleven proof-map entries, bringing that checkpoint
to 80. Its six
public claims have separate statements and contract bindings. The remaining
entries cover comparison and traversal helpers. The statement module imports
only the generated model, specification, and abstraction definitions.

## Executed checks at the validation checkpoint

- `cargo xtask test`: passed; 15 Rust tests include the exhaustive 65,025 binary
  input pairs, each now checking acceptance by the strict validator, and
  184,500 candidate/input triples compared against an independent iterator
  oracle that expands spans to one-symbol transitions.
- `cargo xtask verify`: passed; fresh extraction matches the checked-in model,
  fixtures are fresh, all project proofs rebuild, and all 80 proof-map
  obligations resolve to theorems.
- Lean audits: all 33 project modules imported; 4,712 declarations use only
  `propext`, `Classical.choice`, and `Quot.sound`.
- `conformance/plan.tsv`: 26 kernel-checked specification cases, seven accepted
  plans with pinned literal pools, exact payload bytes, finalized headers,
  reconstruction, and strict round trips. All 26 rows now check Rust validation
  under both policy labels, including exact errors and pointer identity of the
  returned fields. Lowering/encoding of these rows remains Lean-only.
- `PlanPublicFixtures.lean` instantiates the Rust refinement on seven successes
  and 18 errors. The 64-bit maximum count case remains in the Nat and native
  fixtures: the Aeneas model leaves `usize` width abstract. The general
  refinement still covers every represented count, without an extra bound.

The M1d mutation section is `plan_spec_mutations` in `tools/mutations.py`, also
called by the full mutation suite. Its isolated execution uses a clean
`mutations.snapshot`, builds `VerifiedDiff.Proofs.Plan`, then runs each mutant,
its concrete witness, restored proof build, and unmutated control. The mutants
remove INSERT bounds, remove KEEP comparison, ignore the source remainder,
read INSERT literals from the wrong target cursor, and digest only literals
instead of the encoded payload. The isolated run's logs and results are in
`.work/m1d-foundation-mutations/`. The run passed all 21 steps: the clean
control, five required semantic rejections, five witnesses, five restored
proof builds, and five unmutated controls.

`plan_rust_mutations` adds eight Rust mutations: inverted byte comparison,
wrong zero-length check, rejection at the exact INSERT bound, missing source
remainder rejection, inverted adjacency, rebound target, rebound policy,
and an always-error validator. Each must extract successfully, fail the
refinement with a semantic proof marker, and panic in the Rust plan tests.
The helper restores and re-extracts the original implementation and reruns the
proof and tests. Its isolated logs are in `.work/m1d-rust-plan-mutations/`.
The run passed all 37 steps, including eight required semantic proof rejections
and eight required Rust test failures. The original comparison proof's final
tactic was made independent of branch shape so an inverted comparison fails
on the false equality claim, not on applying an equality lemma to a different
goal shape. The final `cargo xtask verify` run includes that proof adjustment.

The complete historical mutation suite and `cargo xtask evidence` have not
been rerun for this checkpoint. No M1d independent review or review pin exists.
The previously closed milestones remain reproducible from their tags.

## Remaining milestone obligations

Implement Rust lowering, the VDP1 encoder, bounded payload spooling, and
header/digest finalization. Extract and prove those functions, extend the
shared fixtures to Rust encoding, and add encoder/refinement mutations.
Add detached result metadata, then obtain the independent review and execute
the full evidence run.

`tools/verify.py` targets M1d and records these pending implementation
obligations. Even a current review cannot mark the milestone closed while
that list is nonempty. The foundation passing technical checks does not earn
a completed M1d claim.

## Encoder storage admission

`Spec/Encoding.lean` precedes the implementation and specifies storage and
capacity admission independently of plan validity. `encoding::storage` consumes
the bound `ValidatedPlan` and checks source, target and operation quotas before
computing the full document size. It then rejects native-size overflow before
payload-quota failure. `preflight` checks capacity last. Both functions are
allocation-free and write nothing; the returned `Storage` values are sizing
metadata, not reusable authorization for unrelated inputs or buffers.

The private sizing fold starts with the 144-byte header, adds nine framing bytes
for every operation, and adds literal bytes only for INSERT. Each addition is
proved safe or returns `SizeOverflow`. Refinement covers every represented span
slice, including counts too large to allocate corresponding source or target
buffers. Public theorems bind exact outcomes and termination; success is
nonvacuous when caller quotas and complete capacity suffice. Soundness establishes
exact payload/total sizes, capacity, and the existing `Plan.Admitted` predicate,
including all 64-bit field bounds on either abstract `usize` width. A separate
specification theorem identifies that total with `Plan.lower(...).encode.length`.
None of these claims says that Rust emits encoded bytes yet.

This slice adds eleven proof-map entries (91 total) and nine independently
written statement propositions with contract bindings. Nineteen shared fixtures
reference the seven valid plan fixtures and pin exact sizes from their existing
payload bytes, errors, quota precedence and exact-capacity behavior under both
policy labels. Each has a kernel-checked specification outcome and an
instantiation of the Rust refinement. The native arithmetic test also checks
2,700 raw-span/size combinations against `u128`, including `usize::MAX` boundary
successes and failures. It includes the unchanged source inside the integration
test to access the private fold, keeping test selection outside the extracted
library and avoiding an unchecked public sizing API.

The pinned extractor required renaming a Rust parameter from `plan` to
`validated`: otherwise its generated Lean parameter shadowed namespace `plan`.
No generated model was edited by hand.

### Executed storage-admission gates

- `cargo xtask test`: all 17 Rust tests pass, including the 19 shared admission
  fixtures under both policy labels and 2,700 arithmetic cases.
- `cargo xtask verify`: fresh extraction matches the checked-in model, generated
  fixtures are current, all proofs rebuild, and all 91 required theorems resolve.
- Lean audits: all 37 modules imported; 5,078 declarations depend only on
  `propext`, `Classical.choice`, and `Quot.sound`.

Full historical mutations, complete milestone evidence and independent M1d
review remain pending. The milestone is open; no M1d review pin, milestone tag,
or full evidence record has been created.

### Storage mutation evidence

`encoding_rust_mutations` completed all eleven cases: each extracted successfully,
failed the refinement with a semantic rejection marker, and failed the native
encoding tests. Clean controls and restored extraction/proof/tests passed (49
steps, including 22 required rejections). Logs are under
`.work/m1d-encoding-mutations/`.

`encoding_spec_mutations` passed its separate clean proof and all witness/control
checks for omitting the header from overflow admission and rejecting exact
capacity (nine steps, including two required semantic rejections). Logs are under
`.work/m1d-encoding-spec-mutations/`; the runner is
`.work/check_encoding_spec_mutations.py`. The integrated mutation command calls
both sections through `encoding_mutations`.

The first pre-tests found brittle proof applications: the header-size mutant
initially produced a type mismatch, and the capacity-predicate mutant initially
failed dependent elimination. Proof scripts were changed to expose arithmetic
contradictions and follow the specification's actual branch. The statements,
specification and rejection-marker requirements were not weakened. Both mutants
now reject semantically; their restored controls pass. The Rust pre-test completed
before this proof-only capacity-characterization adjustment; that change leaves
all Rust refinement statements, specification definitions and sizing lemmas
unchanged. Final fresh verification covers the resulting tree.
