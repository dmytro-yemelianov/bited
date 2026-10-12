# M1d author report: strict plans and complete bounded VDP1 encoding

Status: M1d closed. Implementation, independent review and the full historical
technical evidence run passed. Closure is recorded in `evidence/m1d.json`;
this document is the author report. Strict plan checking and complete bounded
VDP1 encoding are refined against the independent specification.

The checkpoint sections preserve their original scope and results. Historical
pending-work statements describe that checkpoint, not the final implementation.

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
policy field. Detached encoder metadata is implemented in the finalization
slice below; a full release evidence record remains host/kernel work.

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

## Obligations remaining after the validation checkpoint

At this checkpoint, header/digest finalization, `Document.encode`
correspondence, finalized-byte fixtures and detached result metadata were
pending. The implementation slices below complete them and their isolated
mutation checks; the independent review subsequently passed.

`tools/verify.py` targets M1d and prevents closure while pending implementation
obligations remain. The final implementation clears that list, but closure
still requires the full historical evidence run and a current independent
review. The foundation alone does not earn a completed M1d claim.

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

## Bounded payload spooling

The staging contract was added to ADR 0005 and the Lean specification before
Rust implementation. `encoding::spool` takes the private validated handle,
limits and the actual mutable staging slice. It calls preflight against that
slice before writing; admission errors preserve every byte. Success clears the
144-byte header and writes the exact payload at offset 144, preserving every
byte after the admitted document size. The zero magic makes staging distinct
from a finalized VDP1 document even when the caller reuses an old patch buffer.
No literal pool is allocated: KEEP skips target bytes, DELETE leaves the target
cursor alone, and INSERT copies the bound target range directly.

`Encoding.payloadFrom_eq` proves this traversal equals the existing
`Vdp1.payload (Plan.literals target spans) spans`. The Rust refinement covers
all eight little-endian length bytes, opcode selection, per-span target and
output advances, the remaining payload loop, and the public spool. Its
precondition is precisely `PlanWf`, already established for the private handle
by strict validation; it does not assume caller quotas or sufficient capacity.
The result has the exact preflight error or success and a byte-for-byte buffer
relation, with unchanged slice length. Public success, rejection and normal
termination statements are bound in `Contract.lean`. Twelve new proof-map
obligations bring the total to 103; six new reviewed statement bindings cover
the API, lowering bridge and invalid staging magic.

The 19 shared storage fixtures now also instantiate `spool_refines` in Lean
and run `encoding::spool` under both policy labels in Rust. Success compares
pinned payload bytes, cleared headers and preserved suffixes; every error
compares the complete buffer with its original contents. Additional native
tests cover 24 full-u64/output-range combinations, counts 256 and 257,
multiple INSERTs separated by KEEP, and header invalidation on buffer reuse.
The integration test includes the same private implementation to exercise
unallocatable arithmetic and full-width u64 boundaries without changing the extracted
library's API or adding conditional source compilation.

`tools/mutations.py::spool_mutations` is part of the full mutation gate. It
changes low-byte reduction, u64 division, the INSERT opcode, the length-field
offset, KEEP target advance, literal input offset, header fill byte and header
clear length. Each mutant must extract, fail a semantic proof obligation and
panic in the native encoding tests, with restored proof and test controls.
At the payload-spooling checkpoint, finalization, detached metadata and
complete correspondence were pending. The following slice implements them;
independent review and complete milestone evidence are still pending.

Executed payload-spooling gates:

- `cargo xtask test`: all 19 Rust tests pass on the pinned target.
- `cargo xtask verify`: fresh extraction is byte-identical, generated fixtures
  are current, and all 103 required theorem declarations resolve after a clean
  Lean rebuild. The audit imports all 38 project modules and checks 5,394
  declarations using only `propext`, `Classical.choice` and `Quot.sound`.
- Logs for these local checks: `.work/spool-tests.log` and
  `.work/spool-verify.log`. These are checkpoint checks, not a replacement for
  the final independent review and whole-milestone evidence run.

Mutation pre-testing exposed two proof-script issues: a moved length field
stopped before the later intermediate value existed, and a 143-byte header
clear hit Lean's default elaboration recursion cap while comparing buffers.
The proof now derives the length-field offset explicitly with arithmetic and
uses a local recursion limit of 4096 for the staging theorem. These changes
leave the Rust implementation, theorem statements and rejection markers
unchanged. Mechanical failures are not counted as semantic rejections.

All eight payload-spooling mutants extracted and were rejected by both the
proof and native tests: 16 required semantic/test rejections. Pre-testing was
split into three batches after the proof-script hardening above: the first
three mutants under `.work/m1d-spool-mutations/`, the next four under
`.work/m1d-spool-tail-mutations/`, and the final short-header mutant under
`.work/m1d-spool-header-mutations/`. The first two directories retain the
uncounted mechanical-failure attempts for inspection. The runner scripts are
`.work/check_spool_mutations.py`, `.work/check_spool_tail_mutations.py` and
`.work/check_spool_header_mutations.py`. The full historical mutation suite
and final milestone evidence have not been rerun.

The selected successful pre-test steps total 38, including 16 required
rejections, three baseline proofs and the final restored extraction/proof/test
controls. The aggregation is `.work/spool-mutation-summary.json`. Final
`cargo xtask verify` passes after both proof-script changes, and the restored
native control passes all 19 tests.


## Complete encoder and detached metadata

`encoding::encode` reruns actual-buffer admission through `spool`. It invokes
`DigestProvider::digest` on the original source, original target, and the exact
staged range `out[144..total]`, in that order. It then writes all 144 header
bytes: fixed magic/version/algorithm/reserved bytes, four little-endian lengths,
and three complete 32-byte digest arrays. Its `Encoded` result contains exact
storage lengths and the validated handle's unchanged policy label. Neither
that label nor encoding success certifies solver provenance or optimality.

`Refinement/Finalize.lean` proves header emission and full encoding. The main
refinement states exact agreement with `Spec.Encoding.encode`, which writes
`(Plan.lower digest source target spans).encode`. Its buffer-length and policy
postconditions hold on every normal result. The public success theorem rules
out universal rejection and preserves the spare suffix. Normal termination
assumes the explicit `DigestProviderSpec`; the rejection theorem has **no**
provider assumption. A malformed provider cannot affect an admission error.

`DigestProviderSpec` requires normal return and exact equality to a supplied
mathematical digest function. The fixed array type supplies 32 bytes. This is a
parameterized assumption, not a project axiom or a SHA-256 implementation.
Production VDP1 use requires a SHA-256 provider because the wire identifier is
1. Provider panic/divergence is outside the termination contract; no successful
result is returned, and the header remains invalid during provider calls. The
core allocates no literal pool. Caller-owned buffer admission, fixed stack
arrays and immutable borrows preserve the bounded representation. Disk spools,
fuel, sealing, publication, and the full release metadata schema remain M1e or
later host/kernel work.

The proof map adds seven obligations, reaching 110. Four separate reviewed
statements bind full refinement, conditional termination, admitted success,
and unconditional-provider rejection. Internal proofs also establish the exact
payload view and replacement of the zero header without changing payload or
suffix. `Plan.Reads.map` transfers strict byte reading to the Nat wire model.

`conformance/finalized.tsv` pins complete bytes for all eight successful
encoding cases and links all eleven errors. The renderer requires one row for
every encoding case. `FinalizedFixtures.lean` instantiates the extracted encoder
with a total, explicitly noncryptographic length-digest provider. Native tests
run every case under both policies, record every digest call's actual bytes and
order, require zero calls on admission errors, decode/apply each produced patch
back to its target, and test preserved tails. Wide counts exercise multi-byte
header fields. A separate test injects provider panic at each of its three calls
and observes invalid zero headers. There are 21 Rust tests, including distinct bytes throughout all three digest
fields and full-width header lengths.

`finalize_mutations` changes magic, target length, payload length, source digest
offset, digest copy length, digest input start, digest order, policy metadata
and storage metadata. Each of the nine mutants must extract successfully,
fail a semantic proof obligation, and panic in the encoding tests, followed by
restored extraction/proof/test controls. Isolated pre-testing uses `.work/m1d-finalize-mutations/` and tail/metadata
batches. The initial shifted-range attempt hit a depth cap, and the first
digest-swap attempt exhausted heartbeats; neither is counted as a rejection.
The proof now pins the payload slice length explicitly, scopes its depth
bound, and applies header composition only after matching the actual header.
These changes preserve the theorem statements and all assumptions. The full
milestone evidence run below includes the final proof scripts.

Finalization checks before the full evidence run:

- `cargo xtask test`: all 21 tests pass.
- `lake build VerifiedDiff.Public VerifiedDiff.FinalizedFixtures VerifiedDiff.Contract`:
  passes, including the provider witness and all 19 finalized fixtures.
- Fresh `cargo xtask verify`: passed all 110 required theorem checks; byte-identical
  extraction and fixtures, all 40 modules imported, 5,568 declarations audited
  against the unchanged axiom allowlist. Log: `.work/final-verify.log`.
- All nine finalization mutants are rejected by semantic proof obligations
  and native encoding tests; restored extraction, proof and native controls
  pass. Pre-testing took three batches after the script hardening described
  above: 42 selected successful steps, including 18 required rejections
  (`.work/finalize-mutation-summary.json`). Initial mechanical failures are
  excluded. The full historical evidence run below reran all nine in one section.
- Independent review passed with no blocking findings, including independent
  fresh verification and both false-statement/vacuous-hypothesis Contract
  mutations. See `evidence/m1d-independent-review.md`. Closure followed the
  full technical run recorded below.

## Mutation-log integrity repair

The first full evidence attempt exposed a historical naming collision:
normalization and DP both used `error-kind`, so the later three logs overwrote
the earlier logs while their recorded hashes remained distinct. That attempt
was stopped and is not counted as completed evidence. Its partial output is
preserved under `.work/m1d-evidence-attempt1*`.

The DP mutation is now named `diff-error-kind`. The mutation runner rejects a
duplicate step name before executing its command or writing a log. A direct
probe of the actual command helper confirmed rejection before subprocess
execution, preservation of the existing log and record, and matching hashes
for distinct steps. This changes no mutant behavior, Rust implementation,
specification, or theorem statement. The independent reviewer approved the
repair and re-pinned the review. The new full run below started from a clean
mutation-log directory and independently repeated every step.

## Executed technical gates and closure

The complete `cargo xtask evidence` run finished successfully on 2026-10-12
(recorded at `2026-10-12T00:22:23.015640+00:00`).

- All 21 Rust tests passed, including the shared finalized bytes, exact provider
  inputs/order, rejection without provider calls, panic staging, and both policies.
- Fresh extraction matched the recorded generated model byte for byte; generated
  fixtures were current. All 110 proof-map obligations resolved after rebuilding
  every project proof.
- The Lean audit imported all 40 project modules and checked 5,569 declarations
  against only `propext`, `Classical.choice`, and `Quot.sound`.
- All 309 mutation steps passed their expected outcome, including 153 required
  rejections, restored controls, and every historical M0–M1c section. All nine
  finalization mutants extracted, failed semantically, and failed native tests.
- Contract bindings rejected all five vacuous public-success mutations, including
  `encode_success`. Drift, stale/extra generated files, an unimported module, a
  forbidden axiom dependency, and a missing proof map were also rejected.
- Independent review remained `current`, with no changed reviewed files and no
  pending implementation obligations. The evidence reports `milestone_closed: true`.

After the run, every source/configuration input hash was compared with the
current tree. All 309 mutation names were unique; every retained log matched its
recorded SHA-256 and every exit status matched its expected outcome. The JSON
mutation records and their copy inside the milestone report were identical.
The nine finalization proof logs contain semantic rejection markers without
recursion/heartbeat exhaustion, unknown identifiers, or type-mismatch failures.

Records: `evidence/m1d.json`, `evidence/m1d-mutations.json`,
`evidence/m1d-mutations/`, `evidence/m1d-independent-review.md`, and
`evidence/m1d-review-pin.json`. The closed state is tagged `m1d`.

SHA-256 provider correctness and normal termination remain explicit host
assumptions. Configured workspace allocation, fuel/slicing, kernel lifecycle,
and filesystem publication remain M1e or later; this milestone does not
claim them.
