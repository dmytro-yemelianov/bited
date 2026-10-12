# M1d strict plans and byte-patch lowering

Status: strict Rust validation and complete bounded VDP1 encoding implemented
and refined, including payload spooling, provider-bound header finalization and
detached policy metadata. Independently reviewed; milestone closure is recorded
by the full evidence report and current review pin.
The contract preceded Rust implementation. M1d is not closed.

## Representation and validity

A byte diff plan is a list of the existing `Span` values interpreted over two
immutable inputs. KEEP advances both cursors, DELETE advances only the source,
and INSERT advances only the target. Offsets are implicit prefix sums. Reusing
span storage does not identify a plan with a patch: plan inserts refer to the
target, whereas patch inserts read a separate literal stream.

`Plan.Reads source target spans` is the strict reading. Every span is positive;
each consumed range fits its remaining input; every KEEP compares the actual
source and target bytes; and both inputs are exhausted at the end.
`Plan.Valid` additionally requires canonical spans. The checker rejects adjacent
equal kinds rather than silently normalizing an engine result. Engines can use
the separately verified normalizer before submitting a plan.

`Plan.checkFrom` fixes left-to-right error precedence. At each span it checks:

1. zero length;
2. the same kind as the preceding span;
3. source overrun (KEEP and DELETE);
4. target overrun (KEEP and INSERT);
5. unequal bytes (KEEP).

At end of plan it checks unconsumed source before unconsumed target. These are
semantic checks, independent of future admission quotas. The Rust implementation
must check remaining lengths before advancing cursors and compare KEEP bytes
exactly. Digests are not substitutes for those comparisons.

The public Rust `ValidatedPlan` must bind immutable source, target, spans, and
the detached policy identity. Its fields and constructor remain private;
successful validation is the construction path. Lowering must consume that
bound view rather than accepting replacement inputs with a transferable success
flag. The Lean `Valid a b spans` predicate makes the same input binding explicit
in theorem parameters; the Rust API/refinement must establish the binding.

The implemented entry point is `vdiff-check::plan::validate`. Its private
handle borrows the three slices for one lifetime and stores the supplied
`PolicyId`; accessors return the original fields. `PolicyId::Unspecified` and
`PolicyId::DpDeleteFirstV1` are caller labels, not evidence of solver provenance.
`vdiff-contracts::plan::DP_DELETE_FIRST_V1` pins the metadata spelling.

The checker uses a checked per-span transition and a byte comparison loop.
Remaining-length checks precede cursor additions and indexing. Extraction and
`validate_refines` cover every represented input without a validity
precondition, including exact typed errors and successful handle fields.
`validate_plan_success` rules out an implementation that always rejects;
`validate_plan_sound` establishes the handle invariant. The read-only accessors
are also proved. No allocation, mutable input, digest check, or quota override
occurs in this API. Fuel and caller admission remain M1e obligations.

The checker accepts exactly `Plan.Valid`, with no solver or optimality
precondition. A valid delete-all/insert-all plan may be more expensive than an
identity plan. Acceptance therefore conveys reconstruction only. The bridge
from M1c proves that coverage plus reconstruction gives the strict reading,
then applies `diff_covers`, `diff_meaning`, and `diff_canonical`.

## Lowering and finalization

The lowering target is the existing VDP1 `Document`, whose semantics are
`meaning source (edits document.literals document.spans)`. This avoids adding a
second offset-based lowering to the M0 patch representation. `Plan.literals`
collects only target ranges named by INSERT, in order; KEEP skips its target
range and DELETE leaves the target cursor unchanged. Lowering must preserve the
complete semantic script, not only its output.

`Plan.lower digest source target spans` builds a document with the unchanged
canonical spans, the collected literals, exact source/target lengths, operation
count, payload length, and three digests. The digest function is a parameter;
its output must contain 32 bytes. Digest correctness remains a host assumption.
The document uses the existing VDP1 header without adding policy metadata to
the wire format. The policy ID belongs in detached result metadata; its Rust
constant already lives in `vdiff-contracts::plan`.

The Rust encoder must refine `Document.encode`. Payload spooling will write to
caller-provided staging with a checked capacity, then finalize the header using
the exact encoded payload's digest. No valid output exists before finalization;
partial staging after an error is discarded. The owning Lean document is a
semantic model, not permission to allocate an unbounded literal pool. Disk
spooling, publication, cumulative fuel, and lifecycle admission remain in M1e's
host/kernel work; the M1d encoder must expose bounded storage requirements.

### Storage admission

`encoding::storage` reads the validated handle and caller VDP1 limits. It returns
the exact payload and complete document sizes: `9 * operation_count +
inserted_bytes` and `144 + payload_size`. It allocates and writes nothing.
Errors have this precedence: source quota, target quota, operation quota,
native-size overflow including the header, then payload quota. The sizing fold
checks remaining native range before every addition, including the nine bytes
of framing for every operation. INSERT contributes its count; KEEP and DELETE
do not contribute literal bytes. Arithmetic is not allowed to wrap even on a
host with 32-bit `usize`.

`encoding::preflight` additionally checks an actual staging capacity after
storage admission. Equality with the required capacity succeeds, including the
empty plan's 144-byte header. The returned `Storage` is only sizing information,
not a transferable validation/admission token. The future encoder must consume
the bound plan and perform preflight against its own buffer before writing.
Neither function runs a digest provider or represents finalized output. This
preflight enforces encoder storage quotas; M1e still owns admission before
solver allocation, cumulative fuel, host spools, and publication.

### Payload staging contract

`encoding::spool` consumes the bound validated handle, caller limits, and the
actual mutable output slice. It reruns preflight against that slice's length
before any write. Every admission error leaves the entire slice unchanged.
Success clears all 144 header bytes and writes exactly the VDP1 payload after
them, preserving every byte beyond the admitted total length. The cleared
magic ensures staging cannot be accepted as a finalized document, including
when a caller reuses a buffer containing an older patch.

Operations retain their order and counts. Counts use eight little-endian bytes;
INSERT bytes are copied directly from the bound target, with KEEP advancing
the target cursor and DELETE leaving it alone. There is no allocated literal
pool. The proof relates this traversal to `Vdp1.payload (Plan.literals target
spans) spans`, so it uses the existing document format and lowering semantics.
Returned `Storage` is still only size metadata. The complete encoder performs header and provider-digest
finalization; callers must not publish the result of `spool` alone.

### Final encoder contract

`encoding::encode` takes the private validated handle, limits, the actual
mutable staging slice, and an immutable `DigestProvider`. It calls `spool`
first, then asks the provider to digest the complete bound source, complete
bound target, and precisely `out[144..total]`. Only then does it write the
144-byte header. This design binds the payload digest to the bytes just written
without exposing a transferable staging/admission token or accepting a digest
of replacement bytes. Rust borrowing prevents mutation of these inputs during
the call. Provider evaluation order is source, target, payload.

The provider returns a fixed 32-byte array. The proof assumes that each call
terminates normally and returns the chosen mathematical digest of its argument;
it does not prove SHA-256. A production VDP1 provider must implement SHA-256,
since the wire identifier remains 1. Test providers are explicitly noncrypto.
Provider panic or nontermination is outside that assumption and produces no
successful encoding result; staging must then be discarded. Encoder admission
errors occur before provider calls and preserve the entire original buffer.

On success, the document prefix equals `Plan.lower digest ... .encode`, with
the suffix after `total` unchanged. Detached `Encoded` metadata reports the
exact storage lengths and the handle's unchanged policy label. It conveys no
solver provenance or optimality claim; lifecycle sealing, publication and the
full release evidence record remain host/kernel work. This synchronous API
does not retain a mutable staging handle or allocate a literal pool.

## Acceptance and remaining work

The first slice establishes the Lean contract, checker characterization, the
strict-validity bridge for `diff`, literal lowering, and finalized-document
properties, with kernel-checked hostile cases. Public statements and the proof
map must mark these as specification-level claims.

Rust validation now consumes all 26 shared plan fixtures. Lean instantiates
the Rust theorem on 25 of them; the `u64::MAX` length case is checked by the Nat
specification and the recorded 64-bit Rust target, because Aeneas leaves `usize`
width abstract. The general refinement theorem covers every represented count.
All 65,025 reference-diff binary pairs pass validation, and 184,500 small
candidate/input triples agree with an independent one-symbol iterator oracle.

Complete `Document.encode` correspondence and detached result metadata now
have Rust refinement and shared finalized-byte fixtures. All nine finalization
mutants are rejected by semantic proof obligations and native tests; restored
controls pass. Independent statement/gate review passed. M1d closes only when
the full historical evidence run succeeds with that review current.
Implementation success alone cannot close the milestone.
