# M1a independent review

Reviewer: Claude (Opus 5.5), a separate agent instance launched by the M1a author's session, with no access to the author's reasoning, on 2026-10-11 at the repository owner's request via the author. Scope: the claimed theorem statements, the definitions they read, the extraction boundary and the gates added or changed for M1a. The reviewer read the whole M1a delta, the design record `spec/0002-m1a-normalization.md`, the relevant specification sections (3.2, 3.4, 3.5, 8.2, 10.2 P-05, 10.4, 10.5, 11.3) and the pinned Aeneas sources for the new extraction warning. The reviewer ran the gates and further probes in disposable copies and never edited the working tree, except to write this record.

## Verdict

The theorem statements are accepted. The gates are accepted after the fixes below. With those fixes, and `cargo xtask evidence` passing while this review is current, M1a meets its closure criteria for the covered slice: canonical span normalization with meaning/cost preservation, idempotence and Rust refinement.

## Theorem statements

- `normalize_refines` equates the abstracted Rust result with `normalizeBounded Usize.max` for every represented slice, with no precondition beyond the bound built into `Slice`. Aeneas's `⦃ ⦄` is total correctness, so the statement also covers termination, and a typed `Err` is an ordinary returned value. On every outcome the slice length is preserved. On success it gives `start ≤ len` and an unchanged prefix. With `absSpan_injective`, this determines the whole final buffer. On error the contents are unspecified; section 10.5 permits this, and the ADR and the Rust documentation state it.
- `normalizeBounded` processes spans from the end and reports the first defect found, as the Rust loop does. It is the oracle for error kinds and precedence, as `Spec.run` is in M0. Two fixture rows pin the order between both errors.
- `normalize_terminates` follows from `normalize_refines`.
- `normalize_success` assumes exactly that `Spec.normalize` succeeds and that every canonical span fits `Usize.max`. The second hypothesis is tight. Partial merges never exceed final runs, and output lengths are `usize`, so for input without empty spans the Rust normalizer succeeds exactly when every canonical span fits. The hypotheses are satisfiable for concrete Rust-model slices, including merges, in `NormalizeFixtures.lean`. The reviewer also instantiated them at the bound, for `[K:MAX]` and `[K:MAX-1, K:1]`, without fixing the platform width.
- `normalize_sound` has no precondition. Every success returns `Spec.normalize` of the input.
- `normalize_preserves` states that every successful output:
  - is canonical;
  - is a fixed point of `Spec.normalize`;
  - has the input's per-symbol kind sequence `expand`;
  - has the input's byte meaning for every source and every literal stream covering the insert spans;
  - has the input's cost for every literal stream.
- The coverage hypothesis is necessary. `edits` reads a short stream with `take`. With literals `[7]`, `I:1,I:1` has no meaning and `I:2` means `[7]`. Taking `≤` rather than `=` gives the stronger theorem.
- `normalize_fixed` returns a canonical slice unchanged with start 0. With `normalize_preserves`, normalizing the Rust output again changes nothing.
- `normalize_rejects` states the rejections declaratively:
  - an empty span always yields an error;
  - without empty spans, a canonical span longer than `Usize.max` yields `LengthOverflow`.

  With `normalize_success`, success occurs exactly when neither defect is present.
- The specification-level claims `normalize_characterized` (`normalize_eq_some_iff`), `canonical_unique` and `normalize_of_valid` do not depend on how `normalize` is defined. Together they establish three things:
  - the result is the unique canonical program with the same expansion;
  - canonical forms are determined by their expansion;
  - every program with a byte meaning normalizes, for any literal stream.
- The definitions follow sections 3.2, 3.5 and 8.2:
  - `Canonical` requires every span to be nonempty and adjacent kinds to differ, and accepts the empty program.
  - `expand` keeps one kind per symbol.
  - `edits` maps keep and delete counts directly and reads inserts in order from the literal stream.
  - `cost` is the M0 cost.
- The abstraction functions `absKind`, `absSpan`, `absNormalizeError` and `absNormalized` are total and structural.
- Charon keeps `usize::MAX` symbolic as `core.num.Usize.MAX`, and the proofs never fix `System.Platform.numBits`, so they hold for both Aeneas `usize` widths, including the recorded 64-bit target.
- The M0 statements and theorems are unchanged.

## Findings

**F1, major, fixed.**
- **Defect:** the `weakened-normalize-statement` mutation adds `(vacuous : False)` to `normalize_success`. `normalize_fixed` applied `normalize_success`, so `Public.lean` failed first and `Contract.lean` was never built. The expected marker was absent, so the mutation gate failed, and binding of `normalize_success` was never shown.
- **Fix:** `normalize_fixed` is now proved directly from `normalize_refines` and `Spec.normalizeBounded_success`.
- **Verified by execution:** the mutation is now rejected in `Contract.lean`.

**F2, minor, fixed.**
- **Defect:** M1a runs wrote `evidence/mutations.json` and `evidence/mutations/`. They overwrote M0's frozen logs, and 16 of the 25 log hashes recorded in `evidence/m0.json` no longer matched.
- **Fix:**
  - M1a now writes `evidence/m1a-mutations.json` and `evidence/m1a-mutations/`.
  - The log directory is cleared and the records file deleted before each run.
  - M0's records were restored from tag `m0`.
- **Verified:** by reading, by comparing the M0 files with `m0`, and by an evidence run that wrote only the M1a paths.

**F3, minor, fixed.**
- **Defect:** `review-pin-control` needs the review record, so the mutation gate could not pass before this record existed.
- **Fix:** the disposable copy now receives a placeholder record when none exists.
- **Verified by execution:** the control passed.

**F4, minor, fixed.**
- **Defect:** every normalizer mutant was killed by a refinement lemma, so no mutation challenged the success theorem independently, as M0's R2 requires. There was also no frame or error-kind mutant. A refinement kill was accepted without the semantic signal M0 requires.
- **Fixes:**
  - Every Rust normalizer mutant must now extract, fail the refinement with an unproved semantic obligation, and fail the Rust tests in `tests/normalize.rs`.
  - New `error-kind` and `prefix-clobber` mutants were added.
  - The new `spec-overflow-bound` co-mutation changes the overflow bound consistently in Rust and in `normalizeBounded`. It must be rejected inside `normalizeBounded_success`, and the refinement must still build with that lemma stubbed.
  - `spec-no-merge` now also compiles a Lean witness that refutes the statement of `cons_canonical` for the mutated definition.
- **Verified by execution:** every check except the revised `prefix-clobber` (see N2). This includes the anchors, the theorem line ranges and the stubbing slice. The reviewer independently found the same rejection of the co-mutation before the gate existed.

**F5, minor, fixed.**
- **Defect:** the ADR advertised `normalize_eq_some_iff`, `canonical_unique` and `normalize_of_valid`, but no gate bound them.
- **Fix:**
  - The three theorems are now stated in `Statements.lean`, bound in `Contract.lean` and listed in the proof map.
  - `normalize_of_valid` no longer has its unnecessary coverage hypothesis.
  - `normalize_rejects` was added as the declarative rejection theorem of section 10.5.
- **Verified by execution:** build, axiom audit and coverage.

**F6, minor, fixed.**
- **Defect:** the pinned file list omitted the ADR, which carries contract text: error precedence, the unspecified slice on error, and the success frame.
- **Fix:**
  - Both ADRs are now pinned and included in the evidence input hashes.
  - `review-status` rejects a pin whose milestone or record differs from the current milestone.
- **Verified:** by reading and by the review-pin controls.

**F7, documentation, fixed.**
- **Defect:** `first-tool-plan.md` and `evidence/m1a-review.md` claimed mutation evidence and a `Contract.lean` rejection that did not yet exist.
- **Fix:** both were corrected. The executed numbers come from `evidence/m1a.json`.
- **Verified:** by reading.

**F8, documentation, fixed.**
- **Defect:** the Python and Rust fixture parsers read malformed lengths differently. For example, `MAX+1` meant MAX−1 in Lean and MAX in Rust.
- **Fix:** both now accept only `MAX`, `MAX-<digits>` or `<digits>`, and Python also validates the kind.
- **Verified:** by reading.

**N1, major, fixed.**
- **Defect:** introduced by F6. The mutation snapshot did not copy `spec/`, so `review-pin` in the copy could not hash the pinned ADRs. The author's `cargo xtask evidence` run failed at `review-pin-control`, after every earlier mutation had behaved as required. The failure was closed: the gate stopped rather than passing.
- **Fix:** `spec` was added to the snapshot.
- **Verified:** the reviewer ran the full mutation gate in a copy with only this change, before N2. It passed all 49 steps. The applied change was checked by reading.

**N2, minor, fixed.**
- **Defect:** introduced by F4. The first `prefix-clobber` wrote `spans[0]` inside the merge branch, which also changed values read later. It was therefore killed through the canonical suffix, never through the success frame alone.
- **Fix:** the mutant now overwrites `spans[0]` after the loop when `start > 0`, and the gate requires the test failure to mention `frame`.
- **Verified:** by reading only. The author reports a `keep_run frame` failure. In an earlier probe, the reviewer saw a similar after-loop clobber rejected by the refinement.

**N3, documentation, fixed.**
- **Defect:** the ADR and the author's report said that, without coverage, merged and split inserts read different bytes. They read the same bytes. The difference is that one split part can read none, and an empty insert has no meaning.
- **Fix:** both were reworded with the example above.
- **Verified:** by reading.

## Observations without required change

- **Extraction warning.** `usize::MAX` makes the pinned Aeneas report "extracted external, unknown definitions". The ADR's explanation is correct:
  - `export_global` in `src/Translate.ml` sets the flag before its builtin check.
  - `src/Main.ml` logs the message directly, so `-warnings-as-errors` does not apply.
  - A `-split-files` extraction emits only `Types.lean` and `Funs.lean`, with no external template.
  - The generated file contains no `axiom`, `opaque` or `sorry`.

  The warning now appears on every extraction. The generated-file axiom check is the actual guard.
- **Meaning without coverage.** The forward direction appears to hold without coverage: a valid input keeps its meaning after normalizing. This is a hand argument, not a mechanized proof. Later lowering to patch programs or VDP1 must establish coverage. `meaning` ignores surplus literals.
- **Cost on a short stream.** With a short stream, cost counts only the bytes available. A span-level cost would make the cost claim easier to read.
- **Canonical form.** It is unique per `expand`, not per meaning, so `D:1,I:1` and `I:1,D:1` are both canonical. The ADR now notes that VDP1 must accept both orders.
- **Fixtures at the bound.**
  - The generated Rust-model fixtures skip the `MAX` rows, although `core.num.Usize.MAX` makes them expressible.
  - The specification-level fixture outcomes use 2^64−1, so they are specific to the recorded target.
  - The Rust tests check the `MAX` rows natively.
- **Error kind with an empty span.** When the input has an empty span, `normalize_rejects` does not fix which error is returned. `normalizeBounded` defines the precedence.
- **Gate details.**
  - The `frame` test marker is a plain substring; `keep_run frame` would be more specific.
  - `crates/vdiff-check/src/lib.rs` re-exports the covered functions and remains unpinned, as in M0.
  - `verify` reruns the import and axiom audit explicitly, although Lake replays the root audit module.
- **Bypass constructs.** None of `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `debug.skipKernelTC`, `ofReduceBool`, or a project `axiom` or `opaque` appears under `formal/`. The audit allows only `propext`, `Classical.choice` and `Quot.sound`.

## Independence of the fixes

The author implemented all fixes. The reviewer reviewed the resulting delta, rebuilt it and ran its gates in disposable copies. The following Lean proofs were written by the reviewer as probes and adopted by the author:
- the direct proof of `normalize_fixed`;
- `normalize_of_valid` without the coverage hypothesis;
- `normalizeBounded_ok_le` and `normalizeBounded_overflow`.

The new statements in `Statements.lean`, the `normalize_rejects` proof and all gate code are the author's. The reviewer reviewed them. The reviewer authored only this record in the working tree.

## Executed gates

`cargo xtask evidence`, run after this record is pinned, writes:
- the commands, exit codes, log hashes, input hashes and review status to `evidence/m1a.json`;
- the mutation records to `evidence/m1a-mutations.json`;
- the logs to `evidence/m1a-mutations/`.
