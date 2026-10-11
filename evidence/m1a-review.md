# M1a implementation review

M1a adds section 3.5 canonicalization for cursor-based operation spans and proves the extracted Rust normalizer against it. The design, error precedence and gate changes are recorded in `spec/0002-m1a-normalization.md`.

The specification has three layers. `Spec.normalize` rejects empty spans and merges adjacent spans of the same kind. Its properties are stated against independent definitions: `Canonical`, the per-symbol kind sequence `expand`, and the M0 byte meaning `meaning` and cost `cost` of the semantic script `edits`. `normalize_eq_some_iff` characterizes its result as the unique canonical program with the same expansion, using `canonical_unique`. `normalizeBounded` adds the Rust length bound and error precedence; `normalizeBounded_sound` and `normalizeBounded_success` connect it to `normalize`.

`normalize_refines` equates the abstracted Rust result with `normalizeBounded Usize.max` for every represented slice, without a precondition, and fixes the unchanged prefix. The loop proof decreases the unprocessed prefix length. Each step reads index `i - 1` and writes only at or after the current head, which stays at least `i`, so later reads see input values. The public theorems are:

- `normalize_terminates`: every slice yields a result or a typed error.
- `normalize_success`: no empty span and every canonical span fitting `usize` imply success with exactly the canonical suffix. Its hypotheses are satisfied by concrete Rust-model slices in `NormalizeFixtures.lean`.
- `normalize_sound`: every success returns the canonical form of the input, with no precondition.
- `normalize_preserves`: every success is canonical and has the input's expansion, byte meaning and edit cost, and normalizing it again returns it unchanged.
- `normalize_fixed`: the Rust normalizer returns a canonical slice unchanged with start 0.
- `normalize_rejects`: an empty span always yields an error, and without empty spans an over-long canonical span yields `LengthOverflow`. With `normalize_success`, success occurs exactly when neither defect is present.

Three specification-level claims the design relies on are also bound in `Contract.lean`: `normalize_eq_some_iff`, `canonical_unique` and `normalize_of_valid`.

The author reviewed the following potential gaps:

- Canonical output alone would admit a normalizer that discards information. `expand` equality, meaning and cost preservation, and uniqueness exclude that.
- Meaning preservation depends on the literal stream covering the insert spans. With a short stream, one part of a split insert can read no bytes and has no meaning, while the merged insert does. The hypothesis is explicit, and normalization preserves the insert length. Cost preservation needs no hypothesis.
- A success theorem only for already canonical input would be weak. `normalize_success` covers every input without empty spans whose merged lengths fit.
- Overflow at the `usize` bound is a typed error, checked with subtraction before addition. Fixtures cover `usize::MAX`, a maximal merge and the precedence between both errors.
- Error leaves the slice unspecified. This is stated in the Rust documentation and the ADR. Callers that need the input must keep a copy.

Six normalizer mutations change kind comparison, the zero-length check, the overflow bound, the merged length, the error kind and the prefix frame. Each must extract successfully, fail the normalization refinement with an unproved semantic obligation, and fail the Rust tests on the kernel-checked fixtures. That last check shows the mutant violates the contract on a concrete input, so the proof rejection is not merely a broken script. A specification that never merges must fail inside `cons_canonical`, and a Lean witness refutes that theorem's statement for the mutated definition. Changing the overflow bound consistently in Rust and in `normalizeBounded` must leave the refinement provable once `normalizeBounded_success` is removed, and must be rejected inside that theorem. Weakening `normalize_success` must fail `Contract.lean`. The M0 mutations still run.

This is the author's review, not an independent review. The independent statement and gate review is recorded in `m1a-independent-review.md`.

## Executed technical gates

On 2026-10-11, `cargo xtask evidence` completed successfully on the recorded macOS ARM64 configuration, after the independent review was pinned; `evidence/m1a.json` records the review as current.

- All four Rust tests passed. They cover the 22 apply fixtures, four maximal-range assertions, the 15 normalize fixtures, and all 66,430 span programs of length at most five.
- Lean checked all 17 project modules and audited 1,094 project declarations, which use only the allowed axioms. All 19 proof-map theorems resolve.
- A clean source copy passed the runtime tests and verification.
- Every Rust mutant extracted successfully and then failed. The four M0 mutants failed their refinement. Each of the six normalizer mutants failed its refinement and the Rust tests.
- Both specification co-mutations were rejected by their semantic theorems while the refinement still held, and the no-merge witness compiled.
- Both weakened statements, contract drift and the five audit mutations were rejected.
- `evidence/m1a-mutations.json` records 49 steps, 27 of them required rejections.

The evidence input hashes were checked against the final working sources.
