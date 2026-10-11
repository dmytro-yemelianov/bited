# M1c independent review

Reviewer: Claude (Opus 5.5), a separate agent instance launched by the M1c author's session, with no access to the author's reasoning, on 2026-10-11 at the repository owner's request via the author.

Scope:
- the thirteen first-round M1c statements in `Statements.lean` (`DiffRefines`, `DiffTerminates`, `DiffSuccess`, `DiffSound`, `DiffRejects`, `DiffCells`, `DiffReconstructs`, `DiffOptimal`, `DistMinimal`, `DistLcs`, `DiffPolicy`, `DiffCanonical`, `DiffLength`) and their binding in `Contract.lean`;
- the definitions they read: `Spec/Diff.lean`, `Spec/Edit.lean`, `Spec/Cost.lean`, `Spec/Normalization.lean` (`Canonical`, `cons`, `expand`), and `absDiff`, `absDiffError` and `absSpan` in `Refinement/Abstraction.lean`;
- the extraction boundary: `crates/vdiff-check/src/dp.rs`, `crates/vdiff-contracts/src/diff.rs` and the generated `dp.*` model;
- the gates: `tools/verify.py` (milestone, `REVIEWED`, coverage, the evidence `excluded` list), the M1c section of `tools/mutations.py`, `tools/fixtures.py`, `evidence/proof-map.json`, `crates/vdiff-check/tests/dp.rs` and `conformance/diff.tsv`;
- the M1c delta `m1b..10c4379`, and the later working-tree change to `tools/verify.py` that passes `--no-fail-fast` to `cargo test`;
- in a second round, the author's uncommitted fixes for F1–F3, O5 and O7 (`git diff HEAD` on top of `10c4379`), which add the fourteenth statement `DiffCovers`;
- the design record `spec/0004-m1c-reference-diff.md`, the author's report `evidence/m1c-review.md`, and the M1c parts of `README.md` and `first-tool-plan.md`;
- the relevant specification sections: 3.2–3.5, 5.3, 7.1, 7.3–7.5, 10.2 (`P-02`, `P-03`, `P-11`), 10.5, 11.1–11.3 and 14.1.

The reviewer ran the gates and further probes in disposable copies and never edited the working tree, except to write this record. Probe files are not part of the repository; their essential content is quoted below.

## Verdict

The theorem statements are accepted. The first round accepted them subject to F1. The fixed statements, including the added `DiffCovers`, are accepted without reservation.
- They are not vacuous. Each success precondition is satisfiable on concrete Rust-model slices.
- `DiffReconstructs` and `DiffOptimal` are the section 3.3 contracts for the semantic script `planEdits b (diff a b)`. The competitors range over every `List (Edit α)`.
- The refinement has no precondition and fixes the outcome exactly, including the error precedence and the output frame.
- `DiffCovers` states that the returned spans consume exactly the source and produce exactly the target. It closes the gap F1 found: the plan reading `planEdits` silently truncates an INSERT span at the end of the target.

The gates are accepted after the fixes below.
- `verify.py verify` and `verify.py test` pass on the first-round sources and on the fixed sources.
- The M1c mutants, the reviewer's five further solver mutants and the specification mutants are rejected as required.
- The `--no-fail-fast` change is sound.
- F2 and F3 now carry the deferred obligations in the plan and the evidence record.

With these fixes, and `cargo xtask evidence` passing while this review is current, M1c meets its closure criteria for the covered slice: the bounded `dp-delete-first-v1` reference diff over bytes, extracted and refined. The proved properties are reconstruction (`P-02`), minimum insertion/deletion cost (`P-03`), exact coverage of both inputs, and total correctness (`P-11`). The review pin must be taken on the fixed sources.

No change is still required. The observations below need no change; N1 is new in the second round.

## Definitions and the policy

**The recurrence.** `dist` is section 7.1's suffix-distance recurrence:
- `dist [] b = |b|` and `dist (x :: a) [] = |a| + 1`;
- equal heads give the distance of the tails;
- otherwise one plus the smaller of the delete successor `dist a (y :: b)` and the insert successor `dist (x :: a) b`.

**The traceback.** `trace` walks forward from `(0, 0)`. It keeps on equal heads. Otherwise it deletes when `dist a (y :: b) ≤ dist (x :: a) b` and inserts if not. At an exhausted side it inserts or deletes the rest.
- **"Keep equal symbols when that transition is optimal."** Keeping is always optimal on equal heads. `dist (x :: a) (x :: b) = dist a b` holds by definition, and removing one symbol from either side lowers the distance by at most one (`dist_le_cons_right`, `dist_cons_right_le`). Keeping whenever the heads are equal is therefore the same policy. The ADR records this reading. A Python implementation of the explicit reading, which keeps only when `d(i+1, j+1) = d(i, j)`, produced the same canonical script as keep-on-equal for all 16,129 binary pairs of length at most six.
- **The forward suffix traceback.** Section 7.4 fixes this reading. For `ab -> bb` the specification gives `D:1,K:1,I:1`, which is the script section 7.4 names (fixture `ab_bb`). A backward traceback over prefix distances, or suffix trimming, gives a different script of the same cost.
- **An independent recomputation.** The reviewer wrote a Python policy from section 7.1 alone. It reproduces all 19 golden scripts in `conformance/diff.tsv`.

**Grouping and the bounded entry point.**
- `runs` groups transitions with M1a's reviewed `cons`, so `diff = runs ∘ trace`.
- `cells n m = (n + 1)(m + 1)` is section 7.3's table size.
- `diffBounded` checks the table first and the output second, the order the Rust code uses.

## Optimality and the plan semantics

- **`DiffOptimal`** quantifies over every `Q : List (Edit α)` with `meaning a Q = some b`. Nothing restricts `Q` to scripts that are representable as spans or that fit the workspace or an encoding. `meaning` enforces section 3.2's nonempty operations and complete source consumption. This is section 3.3's contract.
- **Non-vacuity:**
  - `DistMinimal` exhibits a reconstructing `Q` whose cost is `dist a b`, and bounds every reconstructing script below by `dist a b`.
  - Together with `DiffReconstructs` and `DiffOptimal`, the script's cost equals `dist a b`.
  - `DistLcs` bounds `2|s| + dist a b ≤ |a| + |b|` for every common subsequence `s`, with `List.Sublist` as the subsequence relation, and some common subsequence attains it. So `dist a b = n + m - 2·LCS`, with LCS the maximum.
  - The README's claim that the cost equals `n + m - 2·LCS` therefore follows from the bound statements.
- **`DiffPolicy`** is the cons/cons equation of `trace`, with `≤` for the delete-first tie. It covers only the case where both inputs are nonempty. The base cases are pinned by the reviewed definition and by golden rows (`insert_only`, `delete_only`, `trim_suffix`, `extend_suffix`, `trim_prefix`, `extend_prefix`). `DiffCovers` (F1) also pins their counts.
- **`planEdits`:** see F1. With the fix, `DiffCovers` states exact coverage without reference to `planEdits`.

## The refinement statements

**`DiffRefines`** has no hypotheses.
- The triple is Aeneas `spec`, which is total correctness: `fail` and `div` are `False` (`Aeneas/Std/WP.lean`, `spec_fail`, `spec_div`). The statement therefore excludes panics, arithmetic overflow, out-of-bounds indexing and divergence on every pair of slices, every table and every output.
- **Outcome:** `absDiff out' r = diffBounded table.length out.length source.val target.val`.
- **Frame and lengths:** both buffer lengths are unchanged. A success also gives `k ≤ out.length` and `out'[k..] = out[k..]`.
- **Workspace:** `Workspace` gives `table' = table` and `out' = out`.
- **The success count:** `absDiff` reads `out'.take k`. With `k ≤ out.length`, an equation with `.ok (diff a b)` fixes `k = (diff a b).length`, so truncation leaves no slack.

**Errors**
- The precedence is `Workspace` first, then `OutputCapacity`. `diffBounded` is an equation, so both errors are exact.
- `DiffRejects` restates both thresholds directly in terms of `Spec.cells` and `Spec.diff`. A consistent mutation of `diffBounded` and the Rust check would still break `DiffRejects` and `DiffSuccess`.
- On `OutputCapacity` the output contents are unspecified, as section 11.3 permits. No statement or document claims more.

**`DiffSuccess`**
- Its hypotheses are `cells n m ≤ table.length` and `(diff a b).length ≤ out.length`. `DiffLength` gives `n + m` as an output size a caller can compute in advance.
- The hypotheses are discharged on concrete slices for all 19 golden rows, which include nonempty KEEP, DELETE and INSERT spans.
- Those instances use an exact table and exact output (O3). A reviewer probe instantiated `diff_success` for `ab -> bb` with a 20-cell table and five output entries, so the frame is nontrivial. A second probe showed, from `diff_refines`, that two output entries give `OutputCapacity`. Both elaborate.

**`DiffSound`** has no precondition. Every success is `Spec.diff` and is canonical, reconstructing and of minimum cost, with `k ≤ out.length`, unchanged lengths and the frame.

**`DiffCells`** is complete.
- `Ok c` gives `c = (n + 1)(m + 1)`, and `Err` occurs only as `Workspace` when the count exceeds `Usize.max`. Since the result is `Ok` or `Err`, the call succeeds exactly when the count fits.
- `Usize.max` is abstract, so the statements hold for both Aeneas `usize` widths.

**The table.** Its contents after a call are unspecified, as documented (O1).

## Arithmetic and representation

- **Index arithmetic.**
  - The generated model multiplies only in `dp.cells`, as `rows * width` after the check `rows > Usize::MAX / width`. Every other index is an addition on the carried row start.
  - The refinement discharges every `Usize.add`, `Usize.sub` and `Slice.index_usize` obligation from `cells n m ≤ table.length ≤ Usize.max`. Safety is therefore proved, not only argued.
  - Distances are at most `n + m < cells n m`, and span lengths are at most `n + m`. `push_spec`'s bound on lengths is discharged from the table length.
- **The `usize::MAX` boundary.**
  - `cells` returns `Workspace` when `n` or `m` equals `usize::MAX`, and when the product overflows.
  - The Rust test checks `cells((1 << 32) - 2, 1 << 32) = usize::MAX`, and that the next row count overflows to `Workspace`, on the recorded 64-bit target.
- **The cell limit:** see F2.

## Scope decisions

- **The crate layout.** The reviewer checked the ADR's extraction claim in the built environment.
  - The generated `Discriminant` instances are declared in the root namespace, with names derived from the type's last name component: `instDiscriminantKindIsize`, `instDiscriminantDiffErrorIsize`, and so on.
  - Lean already had to disambiguate the two `ApplyError` types inside the single model, as `instDiscriminantApplyErrorIsize_1`.
  - Two separately elaborated models that both contain `span::Kind` would both declare `instDiscriminantKindIsize`, and could not be imported together.
  - The reviewer did not check the claim that a facade crate extracts nothing.
  - In the first round the follow-up was not carried in the plan (F3, fixed).
- **Fuel and slicing** are deferred to M1e, and the deferral is recorded honestly in the ADR, the plan status, the README and the evidence `excluded` list. Nothing claims budget accounting. M1e's slicing theorem (section 5.3) will have to relate a sliced driver to this unsliced function. The current refinement does not provide that.
- **Lowering** is deferred to M1d. The tests lower to the M0 program without a proof claim, as the ADR says.
- **Claims checked against statements.** In the first round, every claim in the README, the plan status and the ADR traced to a bound statement, with three exceptions:
  - the author's report said that M1d's plan checker and lowering "will use the same reading" (F1);
  - the ADR and README treated the caller-provided table length as section 7.1's cell limit, and left the configured-limit check to an unspecified caller (F2);
  - the ADR said that on `OutputCapacity` "`out` holds a partial prefix". This was descriptive and unproved (O5).

  All three are corrected in the second round. The only new unmechanized sentence is the subject of N1.

## Tests

- **The LCS oracle** enumerates every subset of the source (at most 2^7 masks) and checks each greedily as a subsequence of the target. It shares no recurrence or code with `dp.rs`, so it is structurally independent, as section 14.1 requires.
- **`exhaustive_binary_pairs`** runs all 65,025 pairs (the count is asserted). For each it checks canonical output, reconstruction through the verified M0 applier, and cost `n + m - 2·LCS`.
  - It does not check the policy.
  - `golden_scripts` does. It checks all 19 rows with spare output of 0, 1 and `n + m`, and checks the frame.
- **Golden scripts** are kernel-checked twice and compared by Rust:
  - `DiffFixtures` checks them at `α = Nat`;
  - `DiffPublicFixtures` checks `script` at `α = U8`, the instance the Rust statements use;
  - `verify.py` fails if either generated module is stale;
  - the Rust test compares the same TSV rows.
- **`workspace_is_checked_first`** and **`output_capacity_is_exact`** check the error precedence and the exact output threshold on every row.

## Gates

**Reviewer runs in disposable copies (first round)**
- **`verify.py verify`** passed:
  - the fresh extraction is byte-identical to `Generated/`;
  - the full rebuild ran 1,751 jobs;
  - the audit covered 28 modules and 4,057 declarations, with only `propext`, `Classical.choice` and `Quot.sound`;
  - `coverage()` resolved all 58 proof-map entries, 19 of them M1c.
- **`verify.py test`** passed, including the four `tests/dp.rs` tests.

**The reviewed set and coverage**
- `REVIEWED` includes everything the M1c statements read:
  - `Spec/Diff.lean` and `Spec/Normalization.lean` (`Canonical`, `cons`, `expand`);
  - `Spec/Edit.lean`, `Spec/Cost.lean`, `Abstraction.lean`, `Statements.lean` and `Contract.lean`;
  - the ADR, `diff.rs`, `tests/dp.rs`, `diff.tsv` and the gate scripts.
- The generated model is guarded by the fresh-extraction check.
- `Proofs/Diff.lean` need not be reviewed: none of its definitions (`Fits`, `kindCost`, `kept`, `pushBack`, `succ`) occurs in a statement.
- `coverage()`'s 19 `dp-*` obligations match `proof-map.json` exactly, and `Contract.lean` binds all 13 statements to the named theorems. After the F1 fix there are 20 obligations (adding `dp-covers`), 59 proof-map entries and 14 bound statements.
- `dp.fill_row`, `dp.advance` and `dp.trace_loop` have no separate entries. They are covered transitively by `fill_spec`, `trace_spec` and `diff_refines`, as VDP1's helpers were in M1b.

**The mutation gate**
- **Shape-preserving mutants and shape-agnostic proof steps** do not weaken anything.
  - A proof that elaborates is kernel-checked against the unchanged statement in `Statements.lean`, whatever tactics it uses. Steps such as `step*` with `all_goals … scalar_tac`, or `try simp only [WP.spec_ok]`, cannot make a false statement provable.
  - A mutant that changed the program's shape would still be rejected: the proof would fail at the changed step.
  - Restricting the gate's mutants to shape-preserving ones only makes the gate's evidence more specific. It shows that each rejection comes from a false value obligation, not from a broken proof script.
  - The check for a semantic failure is a substring heuristic, as in M1a and M1b (O6).
- **The M1c section of `tools/mutations.py`** was re-run verbatim in a disposable copy, with the `--no-fail-fast` `verify.py`. Every step had the required outcome and marker.
  - **Solver mutants.** All nine extract. Each is rejected by `Refinement/Diff.lean` with a semantic marker and fails `tests/dp.rs`:

    | Mutant | Proof marker | Failing tests |
    |---|---|---|
    | `tie-break` | `scalar_tac failed` | `golden_scripts` only |
    | `delete-successor` | `omega could not prove` | the exhaustive, golden and capacity tests |
    | `merged-kind` | `unsolved goals` | the exhaustive and golden tests |
    | `keep-advance` | `unsolved goals` | the exhaustive and golden tests |
    | `insert-row` | `unsolved goals` | a panic in `src/dp.rs` |
    | `workspace-check` | `scalar_tac failed` | the exhaustive, golden and capacity tests |
    | `capacity-check` | `scalar_tac failed` | a panic in `src/dp.rs` (`output_capacity_is_exact`) |
    | `cells-bound` | `scalar_tac failed` | `workspace_is_checked_first` only |
    | `error-kind` | `unsolved goals` | `output_capacity_is_exact` only |

    The tie-break is caught only by the golden scripts, as intended: the exhaustive test checks cost and reconstruction, not the policy.
  - **Specification mutants:**
    - `spec-tie-break` is rejected by `trace_cons_cons` and by `DiffFixtures`, and its witness shows the cost is unchanged.
    - `spec-max-distance` is rejected inside `trace_fits` (lines 210 and 211), and also at lines 50 and 87. Its witness and control pass.
- **Reviewer mutants.** Five further shape-preserving solver mutants were each extracted, then rejected by `Refinement/Diff.lean` and by a panic in `tests/dp.rs` or `src/dp.rs`:

  | Mutant | Change | Proof failure | Test failure |
  |---|---|---|---|
  | `r-keep-diagonal` | an equal-byte cell reads `table[row + j + 1]` | `omega could not prove`, line 154 | `tests/dp.rs` |
  | `r-insert-successor` | the insert successor reads the row below | `omega could not prove`, line 163 | `tests/dp.rs` |
  | `r-source-end` | `choose` returns DELETE at the source end | `omega could not prove`, lines 323 and 325 | `src/dp.rs` (index) |
  | `r-delete-row` | DELETE keeps the row start | `unsolved goals`, line 400 | `tests/dp.rs` |
  | `r-target-end` | the target-end cell returns `n - j` | underflow obligation `m ≤ n` left by `Usize.sub_spec`, shown as a rewrite failure at line 132 | `src/dp.rs` and `tests/dp.rs` |

- **`spec-tie-break`** in a copy failed only at `trace_cons_cons` (lines 26 and 30 of `Proofs/Diff.lean`). Later declarations elaborate against the errored lemma, so this run alone does not show that the other proofs are independent of the tie-break. Reading `trace_fits`, which splits on the comparison and closes both branches, does show it.
- **`--no-fail-fast`** (working tree, after `10c4379`) runs every test target. `cargo test` still exits nonzero if any target fails, so no gate becomes weaker. The M1c markers accept only panics in `tests/dp.rs` or `src/dp.rs`, and only `tests/dp.rs` calls the solver, so the extra output from other targets cannot satisfy them spuriously. The change fixes the M1a `merge-any-kind` mutant, which also breaks `tests/dp.rs` now that the solver shares `same_kind`. Accepted.

## Findings

**F1, should fix (statement), fixed.**
- **Defect:** `planEdits` is a lenient reading of a diff plan, and the statements do not say that the returned spans exactly cover the inputs.
  - `planEdits b (⟨.insert, n⟩ :: rest)` emits `.insert (b.take n)`. An INSERT span longer than the remaining target is silently truncated. Section 3.4 requires insert spans to refer to `B`, so such a plan is invalid.
  - Reviewer probe, kernel-checked: `meaning [] (planEdits [65] [⟨.insert, 5⟩]) = some [65]`, at cost 1. The same holds for `[⟨.insert, 5⟩, ⟨.delete, 1⟩]` from source `[7]`.
  - The M1c statements read `diff` only through `planEdits`, `Canonical` and the span count. The reviewer defined `diffBad`, equal to `diff` except `diffBad [] [y] = [⟨.insert, 5⟩]`. It proved, for every `α`, the statements `DiffReconstructs`, `DiffOptimal`, `DiffCanonical` and `DiffLength` with `diff` replaced by `diffBad`. `DiffPolicy`, `DistMinimal` and `DistLcs` do not mention `diff`.
  - A function whose spans are not a valid plan therefore satisfies every M1c statement.
  - The same holds, by reading rather than by proof, for the specification mutant `trace [] b = List.replicate (2 * b.length) .insert`. Its overlong INSERT block is always last, so `planEdits` truncates it to the remaining target. Only the proofs (`trace_nil_left`, `trace_fits`) and the golden fixtures would reject it.
- **Why it is not blocking:**
  - `Spec.diff` itself is exact. The reviewer proved exact coverage from the existing `trace_fits` and `expand_runs` (below).
  - `DiffRefines` equates the Rust output with `Spec.diff` exactly.
  - No M1c claim is false or vacuous.
- **Why it should be fixed:**
  - The ADR calls `planEdits` "a diff plan's semantic script (section 3.4)". The author's report commits M1d's plan checker and lowering to "the same reading".
  - A checker using that reading would accept plans whose final INSERT runs past the target. Section 3.4 ("Insert spans refer to `B`") and the plan's M1d row ("coverage") require such plans to be rejected.
- **Required fix:**
  1. Add this statement to `Statements.lean`, bind it in `Contract.lean`, and add it to the proof map and to `coverage()`:

     ```lean
     /-- The spans consume exactly the source and produce exactly the target. -/
     def DiffCovers : Prop :=
       ∀ {α : Type} [DecidableEq α] (a b : List α),
         (VerifiedDiff.Spec.expand (VerifiedDiff.Spec.diff a b)).count .keep +
             (VerifiedDiff.Spec.expand (VerifiedDiff.Spec.diff a b)).count .delete = a.length ∧
           (VerifiedDiff.Spec.expand (VerifiedDiff.Spec.diff a b)).count .keep +
             (VerifiedDiff.Spec.expand (VerifiedDiff.Spec.diff a b)).count .insert = b.length
     ```

     The reviewer's proof is `unfold diff; rw [expand_runs]; exact fits_count (trace_fits a b).1`. Here `fits_count : Fits a b ks → ks.count .keep + ks.count .delete = a.length ∧ ks.count .keep + ks.count .insert = b.length` is a 20-line induction on `ks`, following `kept_fits`. It elaborates against the current build.
  2. In the ADR and the author's report, describe `planEdits` as the semantic script of a plan that already covers its inputs, not as a plan validity check. Withdraw the commitment that M1d's checker uses it. M1d's checker needs a strict reading that rejects an INSERT or KEEP past the target.
- **Fix:**
  - `DiffCovers` is in `Statements.lean`, character for character the text above.
  - `Contract.lean` binds it as `diff_covers := fun a b => VerifiedDiff.Spec.diff_covers a b`.
  - It is in the proof map (`dp-covers`, 59 entries) and in `coverage()`.
  - `Proofs/Diff.lean` adds `fits_count` and `diff_covers` along the route above, after the mutation gate's anchor spans.
  - The ADR now calls `planEdits` the semantic script of a plan that already covers its inputs. It says that `planEdits` is not a validity check, and that M1d needs a strict reading. The author's report withdraws the commitment.
- **Verified by execution:**
  - The reviewer compared the statement text with the text above.
  - In a copy of the fixed sources, `verify.py verify` passed: fresh extraction, a full rebuild, an audit of 28 modules and 4,064 declarations, and coverage of 59 entries.
  - `#print axioms VerifiedDiff.Contract.diff_covers` gives `propext`, `Classical.choice` and `Quot.sound`.
  - A probe shows that `Statements.DiffCovers` is definitionally `DiffCovers` with `diff` as a parameter, and that the bound statement rejects `diffBad`: the INSERT count for `[] -> [65]` is 5, not 1.
  - In a further copy the reviewer applied the specification mutant `trace [] b = List.replicate (2 * b.length) .insert`. Kernel `decide` shows that the mutant still reconstructs `[] -> [1]` and `[0] -> [1, 2]`, and that its cost for `[] -> [1]` is 1. Its `[] -> [1]` script, `[⟨.insert, 2⟩]`, violates `DiffCovers`.

**F2, should fix (documentation), fixed.**
- **Defect:** section 7.1's "MUST enforce a configurable cell limit before allocation" is not met by any M1c code, and the deferral is not recorded.
  - The solver never allocates. It accepts any table at least `cells n m` long. `cells` lets a caller compare the count with a limit.
  - No component compares it with a configured limit, such as section 11.3's `max_workspace_bytes`. Such a comparison needs `cells n m · size_of::<usize>()`, another multiplication outside the verified surface. Nor does any component allocate the table.
  - The ADR assigns the check to the caller: "a caller can check a configured limit before allocating". The README calls the table length "the cell limit". No plan row and no `excluded` entry carries the obligation, so the section 7.1 requirement appears met although no code meets it.
- **Required fix:**
  - Record in the ADR that configured-limit enforcement and table allocation are a caller obligation that M1c does not cover.
  - Carry them in the plan's M1e row (admission), and add an entry to the evidence `excluded` list.
- **Fix:**
  - The ADR's entry-point bullets state that the solver accepts any long-enough table. A further bullet makes the configured limit, enforced before allocation, a caller obligation that M1c does not cover, notes the extra multiplication for the byte size, and assigns the obligation to M1e's admission.
  - The ADR's exclusions list it first.
  - The plan's M1e row carries it.
  - The evidence `excluded` list has "configured cell/workspace limit enforcement and allocation of the reference diff's table (caller; M1e admission)".
  - The README says that the caller checks `cells` against its configured limit before allocating the table.
- **Verified:** by reading `git diff HEAD`.

**F3, should fix (documentation), fixed.** The crate-layout follow-up was not carried in the plan.
- **Context:**
  - The ADR's reason for keeping `dp` in `vdiff-check` is correct (see Scope decisions). The ADR states that the move to a separate crate is due "at the latest" in M1e.
  - Section 11.1 also says the kernel must not depend on the engine. Once the M1e kernel depends on `vdiff-check` for plan checking, it depends on the solver as long as `dp` stays there.
- **Required fix:** add to the plan's M1e row the obligation to settle multi-crate extraction and move `dp` to an engine crate before the kernel depends on `vdiff-check`.
- **Fix:**
  - The plan's M1e row reads: "Before the kernel depends on `vdiff-check`, multi-crate extraction is settled and `dp` moves to an engine crate (section 11.1)".
  - The ADR states the same constraint and its reason, and points to the plan row.
- **Verified:** by reading `git diff HEAD`.

## Observations without required change

- **O1, table frame.**
  - The table is declared scratch: "contents afterwards are unspecified". Only its length is stated.
  - The code writes only `table[..cells n m]`, but `table'[cells..] = table[cells..]` is not stated.
  - Section 10.5 asks postconditions for mutable buffers to cover the untouched region. Declaring the whole table scratch is an explicit specification and claims nothing unproved.
  - Consider adding the tail frame if M1e carves the table from a shared arena.
- **O2, `DiffSuccess` does not state the count.** It does not state `k = (Spec.diff a b).length`. That follows from `DiffRefines` or `DiffSound`, which include `k ≤ out.length`.
- **O3, the public fixtures.** The public success instances use an exact table and exact output, so the frame is exercised in Lean only by the reviewer's probe (spare table and output) and in Rust by `golden_scripts`. No kernel-checked instance of `Workspace` or `OutputCapacity` exists in the fixtures; the Rust tests cover both.
- **O4, the policy identifier.** `dp-delete-first-v1` appears in documentation, the golden TSV header and the evidence scope, but in no constant in `vdiff-contracts`. Section 11.1 places policy identifiers there, and section 3.5 requires output metadata to name them. This will be needed when M1d or M1e emit artifacts.
- **O5, partial output, applied.** The ADR said that on `OutputCapacity` "`out` holds a partial prefix", which was unproved. The proved behavior is that `out` is invalid partial output, which is all section 11.3 requires. The ADR now says "`out` holds partial spans, which callers discard".
- **O6, the semantic-failure markers.** `unsolved goals`, `omega could not prove` and `scalar_tac failed` are substring heuristics. `unsolved goals` can also come from a shape mismatch, and the reviewer's `r-target-end` was rejected for a genuine underflow obligation that surfaced as a rewrite failure. The gate's mutants were chosen to avoid both cases.
- **O7, the `excluded` list, applied.** It had "lowering diff spans to VDP1 or the M0 patch program (M1d; tests only)" and the older, overlapping "lowering spans to the M0 patch program (tests only)". They are now one entry: "lowering spans to VDP1 or the M0 patch program (M1d; tests only)".
- **O8, bypass constructs.** None of `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `debug.skipKernelTC`, `ofReduceBool`, or a project `axiom` or `opaque` appears in the M1c Lean files. Fixtures use kernel `decide`. The second-round additions add none.
- **N1, a prose consequence (second round).**
  - The ADR's new bullet says that with `diff_covers` "the spans form a valid plan under the strict reading, independently of `planEdits`".
  - The strict reading is not yet defined in Lean, so this is an argument, not a theorem. It is a sound argument:
    - the KEEP and INSERT counts sum to `|b|`, so no span runs past the target, and `b.take n` never truncates;
    - reconstruction then fixes the kept bytes against the target.
  - Only the first half of this, that no span runs past an input, holds independently of `planEdits`.
  - M1d, which defines the strict reading, should prove this consequence. No change is required in M1c.
  - **Applied by the author:** line 15 of the ADR now reads: "With it, no span runs past either input. That the spans are a valid plan under M1d's strict reading is for M1d to prove once it defines that reading; agreement of the kept bytes still rests on reconstruction."
    - The first sentence follows from `DiffCovers`: each prefix of the spans has KEEP+DELETE and KEEP+INSERT counts no larger than the totals `|a|` and `|b|`.
    - The rest claims nothing unproved.
  - **Confirmed:** the reviewer compared `git diff HEAD` with the second-round state. This sentence is the only change.

## Second round

The author's fixes are uncommitted changes to:
- `Statements.lean`, `Contract.lean` and `Proofs/Diff.lean`;
- the proof map and `tools/verify.py`;
- the ADR, the plan, the README and the author's report.

`Spec/`, `Refinement/`, `Public.lean`, `crates/`, `conformance/`, `tools/mutations.py` and `tools/fixtures.py` are unchanged.

The reviewer ran the following in a fresh disposable copy of the fixed sources:
- **`verify.py verify`** passed:
  - the fresh extraction is byte-identical;
  - the full rebuild ran 1,751 jobs;
  - the audit covered 28 modules and 4,064 declarations, with only the allowed axioms;
  - coverage resolved 59 entries.
- **`verify.py test`** passed with `--no-fail-fast`.
- **The specification mutants** of the M1c gate section were re-run verbatim. `spec-tie-break`, its golden check and witness, `spec-max-distance`, its witness and control, and the restore all had the required outcome. They include the check that rejection falls inside `trace_cons_cons` or `trace_fits`.
- **The mutation gate's anchors** were each confirmed to occur exactly once in the fixed sources. The new theorems follow the gate's line spans, so the spans are unchanged.
- **The F1 probes** described under F1.

## What the reviewer did not check

- That a facade crate re-exporting two crates extracts nothing (ADR).
- The full `cargo xtask evidence` run in the working tree, which the author is running.
  - In copies, the reviewer re-ran only the M1c section of the mutation gate, from `# M1c reference diff mutants` up to the statement-weakening loop, and its own mutants.
  - It reviewed `weakened-diff-statement` and the shared review-pin, stale-generated and audit mutations by reading only.
  - Its first-round `verify.py test` run used the committed `verify.py`, before `--no-fail-fast`. The re-run mutation section and the second-round test run used the working-tree version.
  - The solver mutants were not re-run on the fixed sources. Their inputs (`dp.rs`, `Refinement/Diff.lean`, the generated model and `tests/dp.rs`) are unchanged, and `Proofs/Diff.lean` only gained two theorems after the anchor spans.
- Other targets and `usize` widths at runtime. The proofs are width-generic, and the tests ran on the recorded aarch64 target only.

## Independence

The reviewer authored only this record in the working tree. The probes ran in disposable copies and are not part of the repository:
- `diffBad` and the coverage proof;
- the spare-capacity and `OutputCapacity` instances;
- the `Discriminant` name listing;
- the Python policy recomputation;
- the five solver mutants;
- the second-round `DiffCovers` probes.

The author implemented all fixes. `DiffCovers`'s text and proof route are the reviewer's, from F1. Its proof in `Proofs/Diff.lean` and every documentation change are the author's, and the reviewer checked them by reading and in copies.
