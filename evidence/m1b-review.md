# M1b implementation review

M1b adds VDP1 version 1: a Lean contract for the format, a streaming Rust decoder, and streaming application of decoded patches. The design, error precedence, scope decisions and gate changes are recorded in `spec/0003-m1b-vdp1.md`.

## The format contract

The independent contract is `Document.encode` together with `Valid limits`. `decode_eq_ok_iff` proves that the specification decoder accepts a byte string exactly when it is the encoding of a valid document within the caller's limits. This one theorem gives both round trips of section 8.3 and strict rejection of every other byte string. Soundness uses an invariant over everything read so far: the bytes consumed equal the encoding of the decoded spans and literals, plus the operation still being read. Completeness follows the encoding operation by operation. `strictDecode_eq_ok_iff` adds the payload digest check for any digest provider.

## The Rust decoder

`next_refines` equates every call to `next` on a well-formed decoder with the specification's `run` over exactly the bytes consumed. A nonempty chunk always makes progress, and a call without an event consumes the whole chunk. A reported header is the decoder's admitted header, and a literal range ends at the returned index (`EventShape`). An error is the error `run` reports on some prefix. `decoder_spec` establishes `Wf`, `next` preserves it on success and on error, and `finish_refines` refines end of input. `header_bytes_spec` ties the accessor to the abstracted header bytes.

Each Rust helper is proved against its specification counterpart. The header path, opcode checks, length completion and literal bytes follow the specification's `step` on the abstracted state. The `u64` to `usize` conversion of a span length is exact because admission bounds every declared length by a `usize` limit.

## Application

`apply_document` proves that applying a valid document's events to a source of the declared length writes exactly the document's byte meaning, in the sense of the M0 semantics. The Rust applier and the driver `apply_patch` are refined against the specification's event application. The public theorems are:

- `apply_patch_success`: the encoding of a valid document, a source of the declared length and enough staging yield exactly the byte meaning, with the rest of staging unchanged. Its hypotheses are discharged for concrete Rust-model slices for seven valid fixtures in `Vdp1PublicFixtures.lean`, using kernel-checked decoding.
- `apply_patch_sound`: every success decodes to a document whose byte meaning on the source is the returned prefix. The returned length fits the staging buffer, whose length is unchanged, and the rest of staging is unchanged.
- `apply_patch_terminates` and `apply_patch_decode_error`.

Caller-driven streaming is covered call by call:
- `applier_init`: a fresh applier is well formed (`ApplierWf`) for any staging buffer.
- `apply_event_spec`: applying an event that `next` reported, with the decoder it returned, is the specification's event application, and keeps `ApplierWf` and the staging length.
- `apply_event_terminates`: the applier is total on any inputs.
- `written_spec`: `written` reports the staging position.
- `run_append` and `applyEvents_append` compose calls into the specification's run over the concatenated input.

## Gaps the author reviewed

- **Success only for valid inputs.** A decoder proved only on valid input could still panic or misbehave on malformed input. `next_refines` covers every well-formed state and every chunk. The kernel-checked fixtures cover every header field, truncation inside every header field, a length field and a literal, every payload rule and limit boundaries.
- **Chunk-dependent behavior.** Refinement over exactly the consumed prefix, together with `run_append`, makes any partition equivalent. This is a corollary of the bound statements, not a single mechanized theorem over a list of chunks. Rust tests decode every fixture under fixed chunk sizes and every two-way split.
- **Error precedence.** The proofs fix the set of allowed errors. The stream order between a header-time application error and a later decoding error is tested, not proved. Errors other than `LimitExceeded` do not latch, so callers discard the decoder after an error.
- **The state invariant.** `Wf` is a precondition. The fields are private, and the only constructor and every transition preserve it, including transitions that report an error. The header is committed only after admission.
- **Header events.** The reported header must be the admitted one, or a caller could check a different source length than the decoder enforces. `EventShape` makes this part of the public statement, and a mutant that swaps two reported fields must fail.
- **Digests.** Neither the structural decoder nor `apply_patch` checks them. The provider is a parameter of `strictDecode`, and the host checks remain outside the verified core.
- **No Rust encoder.** This is deliberate and recorded in the ADR. The encoder is specified and its round trips are proved. The Rust encoder belongs to M1d, where lowering supplies its input.

## Mutations

The gate requires each mutant to fail in a specific way:
- **Decoder and applier mutants:** each changes one rule (the fixed prefix, opcode adjacency, the overrun bound, the literal countdown, payload counting, the end-of-input source check, the header source check, the literal advance, the literal range, the reported header, limit admission). Each must extract, fail its refinement with an unproved semantic obligation, and fail the VDP1 Rust tests with a panic in `src/vdp1.rs` or `tests/vdp1.rs`.
- **Opcode co-mutation:** two opcodes are swapped in both Rust and the specification decoder. It must fail the format proofs. Lean witnesses then show that a KEEP opcode decodes as DELETE, and that a concrete document no longer decodes from its encoding. Unmutated, the same document decodes from its encoding, so it is valid. With the two opcode lemmas removed, the refinement must still build.
- **Weakened statement:** weakening `apply_patch_success` must fail `Contract.lean`.

## Independent review findings

The first independent review accepted every statement except `next`'s. The fixes:
- **F1, header events.** `absEvent` now abstracts a header event from its own fields. `EventShape`, part of the `next` statement, requires it to equal the admitted header. A header-event mutant was added.
- **F2, errors.** `Wf` now holds after errors. `LimitExceeded` no longer commits the header, so `finish` afterwards reports `Truncated`. A Rust test checks this.
- **F3, caller-driven streaming.** `apply_event_spec`, `applier_init`, `written_spec`, `run_append` and `applyEvents_append` are now reviewed statements.
- **F4, soundness.** `apply_patch_sound` now bounds the returned length by the staging length and keeps that length.
- **F5, error precedence.** Stream order is documented in the ADR and tested.
- **F6, API surface.** `next_at` is private. `header_bytes` and `written` have proved specifications.
- **F7, scope.** The plan's M1d row lists the encoder, header and digest finalization and payload spooling. The digest wording matches the evidence's exclusion.
- **F8, applier claims.** Totality is proved, and the same-buffer precondition is named (`ApplierWf`).
- **N1, literal truncation** (from the re-review). The fixtures now cut a patch inside an ADD literal and between its length and its first byte; a misnamed row is now `truncated_before_insert`.
- **F9, mutation gate.** The test marker is narrowed to the VDP1 source and tests. Header-event and limit-admission mutants were added, along with the stronger opcode witness and its control.

This is the author's review. The independent statement and gate review is recorded in `m1b-independent-review.md`.

## Executed technical gates

On 2026-10-11, `cargo xtask evidence` completed successfully on the recorded macOS ARM64 configuration, after the independent review was pinned. `evidence/m1b.json` records the review as current and the milestone as closed.

- All nine Rust tests passed. Besides the M0 and M1a tests, they cover the 50 VDP1 fixtures under every recorded chunk partition, application through `apply_patch` and hand-driven streaming against the M0 applier, error precedence, and limit rejection.
- Lean checked all 23 project modules and audited 3,205 project declarations, which use only the allowed axioms. All 39 proof-map theorems resolve. The 50 VDP1 fixtures and seven `apply_patch_success` instances are kernel-checked.
- A clean source copy passed the runtime tests and verification.
- Every Rust mutant extracted successfully and then failed:
  - the four M0 mutants failed their refinement;
  - each of the six normalizer mutants failed its refinement and the Rust tests;
  - each of the 11 decoder and applier mutants failed its refinement with an unproved semantic obligation and failed the VDP1 Rust tests.
- The three specification co-mutations were rejected by their semantic theorems while the refinement still held. The no-merge and opcode witnesses compiled, and the opcode control decoded the witness document.
- All three weakened statements, contract drift and the five audit mutations were rejected.
- `evidence/m1b-mutations.json` records 88 steps, 51 of them required rejections.

The evidence input hashes were checked against the final working sources.
