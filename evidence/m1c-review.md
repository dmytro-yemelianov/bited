# M1c implementation review

M1c adds the bounded reference diff of section 7.1: a minimum insertion/deletion solver over bytes with the `dp-delete-first-v1` traceback. The design, policy, error behavior and the decision to keep the solver in `vdiff-check` are recorded in `spec/0004-m1c-reference-diff.md`.

## The contract

The independent contract is the M0 edit semantics. `Spec.diff a b` is the policy's script as canonical spans, and `planEdits b` reads its INSERT bytes from the target. There are four theorems:
- `diff_meaning` (`P-02`): the script reconstructs the target with `meaning`.
- `diff_optimal` (`P-03`): no script reconstructing the target costs less. The competitors are every `List (Edit α)`.
- `dist_minimal`: the recurrence `dist` is that minimum, attained and a lower bound, so the policy's successor comparison compares true remaining costs.
- `dist_lcs`: `dist a b = n + m - 2·LCS(a, b)`, with LCS over `List.Sublist`.

The proofs do not depend on the policy's tie-break. Reconstruction follows from a per-symbol fit of the transitions. Optimality follows from the recurrence's one-symbol bounds: removing a symbol from either side changes the distance by at most one. `trace_cons_cons` states the policy as an equation, and golden scripts pin it.

## The Rust solver

`dp::diff` checks the table size first, fills suffix distances bottom-up and traces from `(0, 0)`. It appends each transition to the output, extending the last span when the kind repeats. The loops carry the start of the current row, so the extracted model multiplies only in `cells`, after a division check. `diff_refines` equates every call with `Spec.diffBounded` on the input lengths, with no precondition. It also gives:
- the output frame on success;
- untouched table and output on `Workspace`.

The proof's invariants:
- a cell holds the suffix distance of its position;
- rows below `i`, and row `i` right of `j`, are filled;
- the written spans are `runs p` for the traced prefix `p` of the policy's transitions.

The public theorems:
- `diff_success`: a table of `cells n m` entries and room for the script's spans yield exactly `Spec.diff`. Its hypotheses are discharged for concrete Rust-model slices for all 19 golden rows in `DiffPublicFixtures.lean`.
- `diff_sound`: every success is the policy script, canonical, reconstructing and of minimum cost, with the frame.
- `diff_rejects`: `Workspace` exactly for a short table, before any write; `OutputCapacity` exactly when the table suffices and the script has more spans than the output.
- `diff_terminates` and `cells_count`.

## Gaps the author reviewed

- **Success only for valid inputs.** `diff_refines` covers every represented input, and `diff_terminates` follows from it, so there is no panic, overflow or divergence on any slice lengths. `cells` returns `Workspace` when the count exceeds `usize`, and the tests check the `usize::MAX` boundary.
- **The policy.** Minimum cost does not determine the script. Section 7.4's `ab -> bb` has two scripts of cost two. The policy is pinned three ways:
  - the reviewed definition and `trace_cons_cons`;
  - kernel-checked golden scripts;
  - the refinement, which follows the definition step by step.

  A mutation that changes only the specification's tie-break keeps the cost and is rejected by `trace_cons_cons` and the golden scripts.
- **Keeping equal symbols.** Section 7.1 says to keep equal symbols "when that transition is optimal". Keeping equal heads is always optimal, so the policy keeps whenever heads are equal. The ADR records this, and `dist_minimal` with `dist (x :: a) (x :: b) = dist a b` proves it.
- **Diff plan semantics.** `planEdits` is new. A KEEP's bytes come from the source, so reconstruction implies that the kept source and target bytes agree. It is the meaning of a plan that already covers its inputs, not a validity check, because an overlong final INSERT is truncated. `diff_covers` therefore states exact coverage separately. M1d's plan checker needs a strict reading (F1).
- **Crate layout.** The solver is module `dp` of `vdiff-check`, not a separate `vdiff-engine` crate, because two models that share a contract enum cannot be loaded into one Lean environment with the pinned Aeneas. The probe and the reason are in the ADR.
- **Resources.** The table is caller-provided, and `cells` returns its size. Enforcing a configured limit before allocating is a caller obligation that M1c does not cover; M1e's admission carries it (F2). Fuel accounting and sliced execution are not part of M1c.

## Mutations

- **Solver mutants:** each changes one rule:
  - the tie-break;
  - the delete successor read;
  - the kind of a merged span;
  - the KEEP cursor advance;
  - the row start after INSERT;
  - the workspace check;
  - the capacity check;
  - the cell-count bound;
  - the capacity error kind.

  Each must extract, fail `Refinement/Diff.lean` with an unproved semantic obligation, and fail the solver tests with a panic in `tests/dp.rs` or `src/dp.rs`. Each keeps the extracted program's shape. The refinement proof follows the model's control flow step by step, so a mutant that adds or removes an operation would fail on a changed shape rather than on a false obligation. An earlier delete-successor mutant that added an index increment failed that way, and was replaced by one that reads a different cell.
- **Specification tie-break:** `<` instead of `≤` in the specification's policy. It must be rejected by `trace_cons_cons` and by the golden scripts. A witness shows that the mutated policy still costs two on `ab -> bb`, so the cost theorems cannot reject it.
- **Specification recurrence:** `max` instead of `min`, with the recurrence's equation lemma restated to match. It must be rejected by `trace_fits`. Without the restatement, the `rfl` equation lemma rejects it first. A witness shows the mutated script for `[0] -> [1, 1, 0]` costs four while a script of cost two exists; unmutated, the reference script costs two.
- **Weakened statement:** weakening `diff_success` must fail `Contract.lean`.

## Independent review findings

The independent review accepted the statements and the gates, subject to three findings:
- **F1, coverage.** `planEdits` truncates an INSERT that runs past the target, so a function whose spans are not a valid plan could satisfy every statement. `diff_covers` (`DiffCovers`, in the reviewer's text) now states that the spans consume exactly the source and produce exactly the target. It is bound in `Contract.lean`, the proof map and `coverage()`. The ADR describes `planEdits` as the meaning of a covering plan, not a validity check.
- **F2, the configured cell limit.** Enforcing a configured limit before allocation is recorded as a caller obligation in the ADR, the plan's M1e row and the evidence `excluded` list.
- **F3, the crate layout.** The plan's M1e row carries settling multi-crate extraction and moving `dp` to an engine crate before the kernel depends on `vdiff-check`.

Of the observations:
- O5 is applied: on `OutputCapacity` the ADR now says "partial spans, which callers discard".
- O7 is applied: the overlapping `excluded` entries are merged.
- The others need no change. O4, a policy-identifier constant, will be needed when M1d or M1e emit artifacts.

During the first evidence run, the M1a `merge-any-kind` mutant failed `tests/dp.rs` first, because the solver shares `same_kind`. `cargo test` then stopped before `tests/normalize.rs`, so the gate's marker for that mutant was missing. The test gate now passes `--no-fail-fast`, so every test target runs.

This is the author's review. The independent statement and gate review is recorded in `m1c-independent-review.md`.

## Executed technical gates

On 2026-10-11, `cargo xtask evidence` completed successfully on the recorded macOS ARM64 configuration, after the independent review was pinned. `evidence/m1c.json` records the review as current and the milestone as closed.

- All 13 Rust tests passed, with every test target run. The four solver tests cover:
  - the 19 golden scripts with exact and spare output;
  - exact output capacity;
  - the precedence of the workspace check;
  - all 65,025 binary pairs of length at most seven against the exhaustive-subsequence LCS oracle and the M0 applier.
- Lean checked all 28 project modules and audited 4,064 project declarations, which use only the allowed axioms. All 59 proof-map theorems resolve. The 19 golden scripts and 19 `diff_success` instances are kernel-checked.
- A clean source copy passed the runtime tests and verification.
- Every Rust mutant extracted successfully and then failed:
  - the four M0 mutants failed their refinement;
  - each of the six normalizer mutants failed its refinement and the Rust tests;
  - each of the 11 decoder and applier mutants failed its refinement with an unproved semantic obligation and failed the VDP1 Rust tests;
  - each of the nine solver mutants failed `Refinement/Diff.lean` with an unproved semantic obligation and failed the solver tests.
- The specification mutations behaved as required:
  - the earlier co-mutations and the no-merge and opcode witnesses;
  - the M1c tie-break, rejected by `trace_cons_cons` and the golden scripts, with its same-cost witness;
  - the M1c `max` recurrence, rejected by `trace_fits`, with its non-optimality witness and the unmutated control.
- All four weakened statements, contract drift and the five audit mutations were rejected.
- `evidence/m1c-mutations.json` records 124 steps, 73 of them required rejections.

The evidence input hashes were checked against the final working sources.
