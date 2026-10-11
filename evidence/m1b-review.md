# M1b implementation review

M1b adds VDP1 version 1: a Lean contract for the format, a streaming Rust decoder, and streaming application of decoded patches. The design, error precedence, scope decisions and gate changes are recorded in `spec/0003-m1b-vdp1.md`.

## The format contract

The independent contract is `Document.encode` together with `Valid limits`. `decode_eq_ok_iff` proves that the specification decoder accepts a byte string exactly when it is the encoding of a valid document within the caller's limits. This one theorem gives both round trips of section 8.3 and strict rejection of every other byte string. Soundness uses an invariant over everything read so far: the bytes consumed equal the encoding of the decoded spans and literals, plus the operation still being read. Completeness follows the encoding operation by operation. `strictDecode_eq_ok_iff` adds the payload digest check for any digest provider.

## The Rust decoder

`next_refines` equates every call to `next` on a well-formed decoder with the specification's `run` over exactly the bytes consumed. A nonempty chunk always makes progress, and a call without an event consumes the whole chunk. An error is the error `run` reports on some prefix. `decoder_spec` establishes `Wf`, `next` preserves it, and `finish_refines` refines end of input.

Each Rust helper is proved against its specification counterpart. The header path, opcode checks, length completion and literal bytes follow the specification's `step` on the abstracted state. The `u64` to `usize` conversion of a span length is exact because admission bounds every declared length by a `usize` limit.

## Application

`apply_document` proves that applying a valid document's events to a source of the declared length writes exactly the document's byte meaning, in the sense of the M0 semantics. The Rust applier and the driver `apply_patch` are refined against the specification's event application. The public theorems are:

- `apply_patch_success`: the encoding of a valid document, a source of the declared length and enough staging yield exactly the byte meaning, with the rest of staging unchanged. Its hypotheses are discharged for concrete Rust-model slices for seven valid fixtures in `Vdp1PublicFixtures.lean`, using kernel-checked decoding.
- `apply_patch_sound`: every success decodes to a document whose byte meaning on the source is the returned prefix, and the rest of staging is unchanged.
- `apply_patch_terminates` and `apply_patch_decode_error`.

## Gaps the author reviewed

- **Success only for valid inputs.** A decoder proved only on valid input could still panic or misbehave on malformed input. `next_refines` covers every well-formed state and every chunk. The kernel-checked fixtures cover every header field, truncation at every field, every payload rule and limit boundaries.
- **Chunk-dependent behavior.** Refinement over exactly the consumed prefix, together with `run_append`, makes any partition equivalent. Rust tests decode every fixture under fixed chunk sizes and every two-way split.
- **The state invariant.** `Wf` is a precondition. The fields are private, and the only constructor and every transition preserve it.
- **Digests.** Neither the structural decoder nor `apply_patch` checks them. The provider is a parameter of `strictDecode`, and the host checks remain outside the verified core.
- **No Rust encoder.** This is deliberate and recorded in the ADR. The encoder is specified and its round trips are proved. The Rust encoder belongs to M1d, where lowering supplies its input.

## Mutations

The gate requires each mutant to fail in a specific way:
- **Decoder and applier mutants:** each changes one rule (the fixed prefix, opcode adjacency, the overrun bound, the literal countdown, payload counting, the end-of-input source check, the header source check, the literal advance, the literal range). Each must extract, fail its refinement with an unproved semantic obligation, and fail the Rust tests.
- **Opcode co-mutation:** two opcodes are swapped in both Rust and the specification decoder. It must fail the format proofs. A Lean witness then shows that a KEEP opcode decodes as DELETE. With the two opcode lemmas removed, the refinement must still build.
- **Weakened statement:** weakening `apply_patch_success` must fail `Contract.lean`.

This is the author's review. The independent statement and gate review is recorded in `m1b-independent-review.md`.

## Executed technical gates

To be completed from `evidence/m1b.json` after `cargo xtask evidence`.
