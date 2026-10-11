# Handover, 2026-10-11

## Where things stand

- **Location:** worktree `/Users/dmytro/.superset/worktrees/tooled/futuristic-breakfast-95b91c5f`, branch `casual-greeting-95b91c5f`. The repository has no remote. Nothing has been pushed, and `main` is untouched.
- **History:** HEAD is `e84cfba` and the tree is clean. The local tags are `m0`, `m1a`, `m1b` and `m1c`.
- **Gates:** `cargo xtask review-status` reports M1c `current`. `evidence/m1c.json` records the technical gates as passed and the milestone as closed. All 69 recorded input hashes match the committed files.

| Milestone | Scope | Records |
| --- | --- | --- |
| M0 | In-memory byte patch application | `spec/0001`, `evidence/m0*` |
| M1a | Span normalization | `spec/0002`, `evidence/m1a*` |
| M1b | VDP1 streaming decoder and application | `spec/0003`, `evidence/m1b*` |
| M1c | Bounded reference diff (`dp-delete-first-v1`) | `spec/0004`, `evidence/m1c*` |

Final M1c figures:
- 59 proof-map theorems;
- 28 Lean modules and 4,064 declarations, using only `propext`, `Classical.choice` and `Quot.sound`;
- 13 Rust tests;
- 124 mutation steps, 73 of them required rejections.

The full `cargo xtask evidence` run takes about 16 minutes on this machine.

## Next: M1d

The plan row (`first-tool-plan.md`): diff-plan validation and lowering; the Rust VDP1 encoder, header and digest finalization, and payload spooling. Gate: exact byte comparison, coverage and reconstruction preservation; the encoder refines `Document.encode`. Reconstruction checking alone carries no optimality claim.

Obligations already recorded for M1d:
- **A strict plan reading** (M1c F1 and N1). `Spec.planEdits` truncates an INSERT that runs past the target, so it is not a validity check. The M1d checker must reject a KEEP or INSERT past either input. Prove that `Spec.diff` output satisfies the strict reading: the counts come from `diff_covers`, and the kept bytes from reconstruction.
- **A Rust encoder proved against `Spec.Vdp1.Document.encode`**, plus header and digest finalization and payload spooling (M1b ADR). Digests stay a host provider: `strictDecode` takes the digest as a parameter.
- **A policy-ID constant** in `vdiff-contracts`, once artifacts carry metadata (M1c O4, section 3.5).
- The checker validates plans; it must not infer optimality (section 7.5).

A sensible first step is a short ADR for M1d (`spec/0005-…`) fixing:
- the plan representation, spans over (source, target);
- the strict validity predicate and its error precedence;
- the lowering target: VDP1 `Document` and/or the M0 `PatchProgram`.

Then write the Lean spec before any Rust.

## Already assigned to M1e

These are in the plan's M1e row or the ADRs:
- fuel accounting and sliced execution of the reference diff (section 5.3);
- admission that enforces the configured cell or workspace limit before allocating the solver's table;
- settling multi-crate extraction, and moving `dp` from `vdiff-check` to an engine crate before the kernel depends on `vdiff-check` (section 11.1);
- latching decoder errors: today a caller must discard the decoder after an error (M1b);
- tentative versus final admission, cancellation, and commit tests (plan, end of the slices section).

## How each milestone was run

1. An ADR in `spec/`, then the Lean spec, proofs at specification level, Rust, `cargo xtask extract`, and refinement in `formal/VerifiedDiff/Refinement/`.
2. Public theorems in `Public.lean`. Reviewed statements in `Statements.lean`, each bound in `Contract.lean`, so weakening a claim fails the build.
3. Gates in `tools/verify.py`:
   - set `MILESTONE`, `SCOPE` and the `REVIEWED` list;
   - add the required obligations in `coverage()`;
   - update the evidence `fixtures` and `excluded` entries;
   - keep `evidence/proof-map.json` in its compact one-object-per-line format.
4. Fixtures go in a TSV under `conformance/`. `python3 tools/fixtures.py` renders kernel-checked Lean modules, and `verify` fails if they are stale. Rust tests read the same TSV.
5. Mutations go in `tools/mutations.py`, in a milestone section. Each Rust mutant must extract, fail the refinement with a semantic marker (`unsolved goals`, `omega could not prove` or `scalar_tac failed`), and fail the Rust tests with a panic in the right files. Specification mutations need a witness and an unmutated control.
6. Pre-test a new mutation section in a snapshot before the full run. The M1c helper script lived in the scratchpad and took about 6 minutes; it is easy to recreate from `mutations.snapshot()`.
7. Write the author's report `evidence/<m>-review.md`.
8. Run the independent review: a separate agent reviews in disposable copies and writes only `evidence/<m>-independent-review.md`. Fix its findings and ask for a re-review.
9. Run `cargo xtask review-pin`, then `cargo xtask evidence`. Fill in "Executed technical gates", mark the milestone closed in `first-tool-plan.md` and `README.md`, commit, and tag.

Commands: `cargo xtask test | extract | verify | mutations | evidence | review-status | review-pin`. Run `lake build` from the repository root, not from `formal/`.

## Lessons from M1c

- **One extracted crate.** The pinned Aeneas gives a generated enum's `Discriminant` instance a global name such as `instDiscriminantKindIsize`. Two models that share `vdiff_contracts::span::Kind` cannot be imported together. A facade crate that only re-exports others extracts nothing.
- **Avoid nonlinear index arithmetic in Rust.** Carry a row offset instead of computing `i * width`. Products leave overflow goals that `scalar_tac` and `omega` cannot discharge after substitution.
- **Charon and Aeneas share common subexpressions,** so the model's shape can differ from the source. A manual `let* … ← X_spec` chain then breaks on the mutant: unification fails, or "LE.le is not a supported spec statement" appears when a precondition is left unsolved. Neither carries a semantic marker. Use shape-preserving mutants, or shape-agnostic proofs: `step*` followed by an `all_goals` finisher that rederives values and closes with `omega` or `scalar_tac`.
- **Derive branch facts with `scalar_tac`, not by coercing hypotheses.** For example, write `have : x ≤ y := by scalar_tac`, not `:= hle`. A mutated comparison then fails semantically.
- **State rewrite helpers generically** (`∀ x, (l.set i x).take … = …`), so a different written value leaves a false goal rather than a failed rewrite.
- **Supply preconditions as `have`s** before calling a spec through `let*`. Unsolved preconditions become goals in an unexpected order.
- **`by` inside `⟨…⟩` swallows the following commas.** Parenthesize: `⟨rfl, fun _ h => (by cases h), ?_⟩`.
- **`try simp only [WP.spec_ok]`:** `step` sometimes reduces the `ok` already. The framework substitutes branch equalities such as `k = out.len` into the goal; recover with `have : (Slice.len out).val = k.val := by scalar_tac`.
- **A mutated definition is caught first by its `rfl` equation lemma,** and later proofs elaborate against that failed lemma. To show a downstream theorem rejects the mutation, restate the equation lemma consistently.
- **Kernel `decide` needs structural recursion.** For the Lean fixtures, recursive definitions use the row-function pattern `distRow x a (dist a)`; well-founded definitions would not reduce.
- **`cargo test` stops at the first failing target,** so the gate uses `--no-fail-fast`. Shared helpers mean one mutant can break several suites.
- **Don't build in the working tree during `evidence`'s `verify` phase.** The mutation phase runs in its own snapshot, so edits are then safe for builds, but they make the final input-hash check fail. Rerun the evidence after any edit to an input.

## Constraints

- **Git:** local commits and tags only. Never push or merge into `main`, and never use a bare `git stash`.
- **Commit trailers:** every commit message ends with
  ```
  Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
  Claude-Session: https://claude.ai/code/session_01KJu1L9GjD4RTcsn6PE1H7i
  ```
- **Decisions:** the owner asked for roadmap decisions to be weighed and made autonomously, with the rationale recorded in the ADR and the plan, and work to continue. Report the outcomes faithfully.
- **Toolchain:** Lean 4.31.0, Aeneas `d119a474`, Charon `79801650`, extraction Rust `nightly-2026-09-17`, runtime Rust 1.88.0, target `aarch64-apple-darwin`. The toolchain lives under `.toolchains/aeneas` and is installed by `tools/bootstrap.py`.

## Where to read

- `first-tool-plan.md`: the roadmap and the status of each milestone.
- `verified-diff-patch-spec.md`: the engineering specification, cited by section number throughout.
- `spec/0001`–`0004`: the decision record for each milestone.
- `evidence/*-review.md` and `evidence/*-independent-review.md`: the claims, the gaps, and the review findings with their resolutions.
- `formal/VerifiedDiff/Statements.lean`: every reviewed claim in one place.
