# M1b independent review

Reviewer: Claude (Opus 5.5), a separate agent instance launched by the M1b author's session, with no access to the author's reasoning, on 2026-10-11 at the repository owner's request via the author.

Scope:
- the claimed theorem statements, the definitions they read, the extraction boundary and the gates added or changed for M1b;
- the M1b delta from tag `m1a` through commit `a2dcb8b`, and the fixes made afterwards in the working tree;
- the design record `spec/0003-m1b-vdp1.md`;
- the relevant specification sections: 3.4, 3.5, 6.3, 8.1–8.4, 9.1, 10.4, 10.5, 11.3, 13 and 14.2.

The reviewer ran the gates and further probes in disposable copies and never edited the working tree, except to write this record.

## Verdict

The theorem statements are accepted. The first round rejected the statement of `next_refines` (F1); the strengthened statement is accepted.

The gates are accepted after the fixes below.

With those fixes, and `cargo xtask evidence` passing while this review is current, M1b meets its closure criteria for the covered slice:
- the VDP1 version 1 structural format contract, with strict rejection and both round trips;
- a streaming Rust decoder with bounded state, refined for every chunk partition;
- caller-driven application, refined event by event;
- end-to-end refinement of the in-memory driver `apply_patch`.

The Rust encoder is deferred to M1d, and digest checks are excluded from the verified core. Both decisions are recorded in the ADR and the plan.

## Theorem statements

**The format contract**

- **`decode_eq_ok_iff`** (`Vdp1DecodeCharacterized`) states that, for input bytes below 256, `decode limits bytes = ok d` holds exactly when `Valid limits d` holds and `d.encode = bytes`.
  - This gives `decode (encode d) = ok d` for every valid document.
  - It gives `encode d = bytes` whenever decoding succeeds.
  - It rejects every other byte string.
- The byte bound is needed only for soundness. Every `U8` image satisfies it (`u8_bytes_lt`).
- `Valid` and `encode` follow sections 8.1–8.3:
  - **Header:** the 16 fixed bytes are magic, version `1,0`, flags `0,0`, digest identifier `1` and three reserved zero bytes. Four little-endian `u64` fields and three 32-byte digests follow, for 144 bytes in total.
  - **Payload:** opcodes 0, 1 and 2, each followed by a `u64` length. ADD lengths are followed by literal bytes.
  - **Program:** lengths are positive, and adjacent operations have different kinds (`Canonical`). Literals exactly cover the ADD spans.
  - **Declarations:** declared source, target, operation and payload lengths match the program. Header fields are below 2^64, and every declared length is within the caller's limits.
  - **Trailing bytes:** the decoder rejects them as `payloadOverrun`.
- Limits are admitted when byte 144 completes the header, before any payload byte is processed. Header declarations therefore cannot override caller quotas (section 13).
- Error kinds and their precedence are defined by the specification decoder itself, as `Spec.run` defines them in M0. Fixture rejections pin them.

**`strictDecode_eq_ok_iff`** adds the payload digest check.
- The digest is a function parameter, not an axiom.
- Structural decoding and digest evaluation stay separate functions, as section 8.3 requires.

**`apply_document`** states that a valid document's events, applied to a source of the declared length, write exactly the document's byte meaning. It is stated against M0's independent `meaning`, which requires the whole source to be consumed.

**The streaming decoder**

- **`decoder_spec`** establishes `Wf`, and the initial state abstracts to `Control.initial`.
- **`next_refines`** equates each call on a well-formed decoder with `run` over exactly the consumed prefix.
  - **Progress:** a nonempty chunk always makes progress, and a call without an event consumes the whole chunk.
  - **`EventShape`:**
    - a header event carries the admitted header: its own four length fields, with the digests of `header_bytes`;
    - a literal event is a range of the chunk ending at the returned index.
  - **Errors:** an error is the error `run` reports on some prefix, which is the first error of the stream (`run_prefix_error`). `Wf` holds after the error too.
  - **No lost events:** the abstract events must equal those of `run`, so the decoder cannot drop any.
- **`header_bytes_spec`** and **`finish_refines`** cover the header accessor and end of input.
- **`run_append`** composes calls, so any chunk partition decodes the same stream.

**Caller-driven application**

- **`applier_init`** makes a fresh applier well formed (`ApplierWf`) for any staging buffer.
- **`apply_event_spec`** requires `Wf d`, `ApplierWf a out`, `k ≤ chunk.length` and `EventShape i k d (some ev)`. These are exactly what `next_refines` and `applier_init` provide.
  - On success it gives the specification's `applyEvents` on the abstracted events, keeps `ApplierWf` and keeps the staging length.
  - On error it gives the specification's error.
- **`apply_event_terminates`** holds for any inputs.
- **`written_spec`** reports the staging position.
- **`applyEvents_append`** composes application across calls.
- Composition over an arbitrary list of chunks is a corollary of these bound statements. It is not a single mechanized theorem.

**`apply_patch`**

- **`apply_patch_spec`** (`DriverPost`) is the full refinement:
  - **Success:** the input decodes, end of input succeeds, and application of the decoded events yields the result.
  - **Decoding error:** it is the error of decoding the complete patch.
  - **Application error:** some decodable prefix's events fail to apply with that error.
- **`apply_patch_success`** fixes the whole output: `out' = target ++ out.drop |target|`, with `target` the byte meaning.
  - Its hypotheses are natural: a valid encoding, a source of the declared length, and enough staging.
  - Seven kernel-checked instances on concrete Rust-model slices satisfy them, including nonempty edits.
- **`apply_patch_sound`** has no precondition. Every success comes from a decoded document whose byte meaning is the returned prefix. The returned length fits the staging buffer, the buffer's length is unchanged, and the rest of it is unchanged.
- **`apply_patch_decode_error`** and **`apply_patch_terminates`** follow from the refinement.

**Representation and the extraction boundary**

- The `u64` to `usize` conversion of a span length is exact. `check_length` bounds each length by a `usize` limit, and `u64_cast_usize_val` splits on `System.Platform.numBits_eq`. The proofs therefore hold for both Aeneas `usize` widths, including the recorded 64-bit target.
- The decoder and applier states have fixed size and never collect operations or literals.
- The abstraction functions (`absLimits`, `absDecodeError`, `absPhase`, `absControl`, `headerOf`, `absEvent`, `absEvents`, `absApply`, `absApplyError`) are total and structural.
- The M0 and M1a statements are unchanged.

## Findings

**F1, major, fixed.**
- **Defect:** the statement of `next_refines` under-specified the reported events.
  - **Header events:** `absEvent` ignored the header event's payload (`| .Header _ =>`). A mutant that swapped the reported source and target lengths, while keeping `d.header` correct, passed every gate: extraction, a full `lake build` including `Contract.lean`, `Vdp1PublicFixtures` and the axiom audit, and the Rust tests.
  - **Literal ranges:** literal events were abstracted by value through `take`, so a range running past the chunk end abstracted to the same events (shown by a Lean witness). `next_loop_spec` already proved `start + len = k`, but `next_refines` discarded it.
- **Fix:**
  - `headerOf` abstracts a header event from its own fields.
  - `EventShape` moved to `Abstraction.lean` and is part of `Vdp1NextRefines`. It requires a header event to carry the admitted header, and a literal range to end at the returned index.
  - A `header-event` mutation was added, and the Rust tests compare the reported header with the header bytes.
- **Verified by execution:**
  - The reviewer's original mutant, swapping fields inside `header_byte`, is now rejected by `header_byte_spec` and by the Rust tests.
  - The gate's `header-event` mutant is rejected by `next_loop_spec` and by `tests/vdp1.rs`.
  - A literal-range overstatement mutant is rejected by the proofs and the tests.

**F2, minor, fixed.**
- **Defect:** `Wf` was not preserved on error.
  - `header_byte` committed `header_len = 144` before the limit check and left `d.header` unset. After `LimitExceeded`, the cached-header and limits conjuncts of `Wf` failed.
  - A probe showed that `finish` then returned `Ok`.
  - The docstring of `Wf`, the ADR and the author's report claimed that every transition preserves `Wf`.
- **Fix:**
  - The header is committed only after admission.
  - `Wf d'` now holds on every error branch, including in the statement of `next_refines`.
  - The `next` and `finish` documentation and the ADR name the precondition: discard the decoder after any error.
  - A Rust test checks that `finish` reports `Truncated` after `LimitExceeded`.
- **Verified by execution:** `LimitExceeded` now repeats on further input, and `finish` reports `Truncated`.

**F3, minor, fixed.**
- **Defect:** caller-driven application had no public statement.
  - `apply_event_spec` required an in-range literal, a complete header and a staging position within the buffer. No public statement exposed these.
  - `apply_event` and `check_header` were advertised in the README and the ADR, but not bound in `Statements.lean`.
- **Fix:**
  - New reviewed statements: `Vdp1ApplierInit`, `Vdp1ApplyEventRefines`, `Vdp1Written`, `Vdp1RunAppend` and `Vdp1ApplyEventsAppend`.
  - `ApplierWf` names the same-buffer precondition.
- **Verified:** by reading. Each hypothesis of `Vdp1ApplyEventRefines` is a conjunct of the `next_refines` postcondition or of `applier_init`. All are bound in `Contract.lean` and the proof map.

**F4, minor, fixed.**
- **Defect:** `apply_patch_sound` omitted `n ≤ out.length` and `out'.length = out.length`. M0's `Sound` includes both. Without them, the conclusion admitted a longer output buffer when `n > out.length`.
- **Fix:** both conjuncts were added to the statement and the theorem.
- **Verified by execution:** the build and `Contract.lean`.

**F5, minor, fixed.**
- **Defect:** when a patch has both a decoding defect and an application defect, `DriverPost` admits either error. Section 10.5 requires a precedence or an allowed set; the ADR defined neither, and the Rust tests accepted any application error on invalid rows. As in M0 R4, a header-time `OutputCapacity` does not mean that a larger buffer would succeed.
- **Fix:**
  - The ADR defines stream-order precedence.
  - It states that the proofs establish the allowed set and that the stream order is tested, not proved.
  - The test `error_precedence_follows_stream_order` pins both outcomes.
- **Verified:** by reading, and by the passing Rust tests.

**F6, minor, fixed.**
- **Defect:**
  - The public `next_at` had no covered contract. A probe showed it returned an index past the chunk when called with `at > chunk.len()`.
  - The `header_bytes`, `applier` and `written` accessors were not in the proof map.
- **Fix:**
  - `next_at` is private.
  - `header_bytes_spec`, `applier_init` and `written_spec` are bound statements.
  - The proof map and the coverage gate list 39 obligations.
- **Verified:** by reading, and by the coverage gate.

**F7, documentation, fixed.**
- **Defect:**
  - The plan's M1d row did not list the deferred Rust encoder.
  - The ADR and the plan called digests a declared assumption, while the evidence listed them as excluded.
- **Fix:**
  - The M1d row now lists the Rust encoder refining `Document.encode`, header and digest finalization, and payload spooling.
  - The ADR states that digest checks are excluded from the verified core, and that the host's SHA-256 provider is a separate assumption.
- **Verified:** by reading.

**F8, documentation, fixed.**
- **Defect:** the ADR claimed two applier properties the proofs did not support.
  - "Total by itself" was unproved, because `apply_event_spec` was conditional.
  - "The staging position never passes the staging length" held only while the same buffer was passed.
- **Fix:**
  - `apply_event_terminates` proves totality on any inputs.
  - `ApplierWf` states the same-buffer invariant, which `applier_init` and `apply_event_spec` establish and preserve.
- **Verified:** by reading, and by the build.

**F9, minor, fixed.**
- **Defect:** the codec mutation gate had three gaps.
  - Its test marker accepted a panic anywhere under `crates/vdiff-check/`.
  - No mutant challenged the reported header or limit admission (section 13).
  - The opcode co-mutation's witness refuted only a lemma.
- **Fix:**
  - The marker requires a panic in `src/vdp1.rs` or `tests/vdp1.rs`. A codec panic is accepted because it violates section 6.3 and corresponds to `fail` in the total-correctness model.
  - `header-event` and `limit-admission` mutants were added.
  - The opcode witness also shows that, with the swap, a concrete document's encoding no longer decodes to it. An unmutated control shows that the same document decodes from its encoding, so by `decode_eq_ok_iff` it is valid.
- **Verified by execution:**
  - The reviewer found the statement-level witness, with its control, independently before the gate adopted it.
  - In the final evidence run, both new mutants extract, fail their refinement with an unproved obligation, and fail `tests/vdp1.rs`.

**N1, minor, fixed.**
- **Defect:** found in the re-review. The plan requires testing truncation inside literals, but no fixture truncated a patch inside or just before an ADD literal.
  - The row `truncated_insert_literal` stopped before the ADD opcode.
  - The author's report claimed "truncation at every field".
- **Fix:**
  - New row `truncated_before_literal`: `insert_only` cut to 153 bytes, after the ADD length.
  - New row `truncated_inside_literal`: `insert_only` cut to 155 bytes, inside the 3-byte literal.
  - Both expect `truncated`. The misnamed row is now `truncated_before_insert`, and the report was corrected.
- **Verified:**
  - Each new row is a prefix of `insert_only` of the stated length, by reading.
  - The kernel `decide` fixtures check `truncated` for each.
  - The Rust tests pass with the new rows, run in a copy.

## Observations without required change

- **Error latching.** Errors other than `LimitExceeded` do not latch. A probe showed that after `OperationCount` on the last payload byte, `finish` returns `Ok`.
  - The named precondition in the `next` and `finish` documentation and in the ADR covers this: after an error, discard the decoder.
  - Latching errors would make the API harder to misuse; consider it for the M1e kernel.
- **Additional mutants.** Eight reviewer mutants, run on the first-round sources, were each rejected by both the proofs and the Rust tests. The fixes did not change the rules they mutate:
  - the trailing-data check;
  - the operation-count bound;
  - the payload and target checks in `finish`;
  - the capacity check;
  - the delete advance;
  - an error-kind swap;
  - payload-limit admission.

  Some proof logs report a broken proof-script step before the semantic obligation. For example, in `payload-count` the unprovable obligation is `d.payload + 2 ≤ U64.max`.
- **Public fixtures.**
  - The instances use staging of exactly the target length, so the frame suffix is exercised only by the Rust tests.
  - They do not compute the concrete output bytes, as M0's fixtures do.
- **Representability.** `144 + payloadLength < 2^64` is not part of `Valid`. No Rust arithmetic computes the file length, so nothing overflows.
- **Digest mismatch.** `strictDecode` reports a digest mismatch as `.error none`. A typed digest error would fit section 6.3 when a Rust strict parser exists.
- **Extraction warning.** It is unchanged from M1a: `core.num.Usize.MAX` remains the only external. The generated VDP1 code uses only Aeneas standard models: `Array` and `Slice` indexing, `UScalar.cast` and `core.result`.
- **Bypass constructs.** None of `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `debug.skipKernelTC`, `ofReduceBool`, or a project `axiom` or `opaque` appears under `formal/`. Fixtures use kernel `decide`.

## Independence of the fixes

The author implemented all fixes.

The reviewer contributed probes, not repository changes:
- a header-field swap mutant, which the gate's `header-event` mutant generalizes at the reporting site;
- the statement-level opcode witness with its control, which the gate adopted;
- the truncation rows identified in N1.

The new statements, proofs, Rust changes, tests, fixtures and gate code are the author's. The reviewer reviewed them by reading and in disposable copies, where it ran:
- `verify.py test` and `verify.py verify` on the final sources: fresh extraction, a full rebuild, an audit of 23 modules and 3205 declarations, and coverage;
- the probes above.

The reviewer authored only this record in the working tree.

## Executed gates

Before this record was written, `cargo xtask evidence` passed on the final sources: 88 mutation steps, 51 of them required rejections, with every technical gate passing.

`cargo xtask evidence`, run after this record is pinned, writes:
- the commands, exit codes, log hashes, input hashes and review status to `evidence/m1b.json`;
- the mutation records to `evidence/m1b-mutations.json`;
- the logs to `evidence/m1b-mutations/`.
