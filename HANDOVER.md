# Handover, 2026-10-12

## Where things stand

- **Location:** worktree `/Users/dmytro/.superset/worktrees/tooled/futuristic-breakfast-95b91c5f`, branch `casual-greeting-95b91c5f`. The repository has no remote. Nothing has been pushed, and `main` is untouched.
- **History:** the original handover is `c5545a1`; the M1d specification foundation is committed as `524e245`. The Rust validation slice is `3a90c5c`; the encoder-storage slice is `b3913c1`. The payload-spooling slice follows it on this branch. The local tags remain `m0`, `m1a`, `m1b` and `m1c`.
- **Gates:** the active milestone is M1d and its review is `pending`. `evidence/m1c.json` remains the historical closed M1c record; reproduce it from tag `m1c`. The foundation, Rust checker, encoder storage admission and payload spooling pass `cargo xtask test` and `cargo xtask verify`, but M1d is not closed. See `evidence/m1d-review.md` for the scope and executed checks.

| Milestone | Scope | Records |
| --- | --- | --- |
| M0 | In-memory byte patch application | `spec/0001`, `evidence/m0*` |
| M1a | Span normalization | `spec/0002`, `evidence/m1a*` |
| M1b | VDP1 streaming decoder and application | `spec/0003`, `evidence/m1b*` |
| M1c | Bounded reference diff (`dp-delete-first-v1`) | `spec/0004`, `evidence/m1c*` |
| M1d (in progress) | Proved Rust plan checking, storage admission and payload spooling; finalized VDP1 lowering at specification level | `spec/0005`, `evidence/m1d-review.md` |

Final M1c figures:
- 59 proof-map theorems;
- 28 Lean modules and 4,064 declarations, using only `propext`, `Classical.choice` and `Quot.sound`;
- 13 Rust tests;
- 124 mutation steps, 73 of them required rejections.

The closed M1c `cargo xtask evidence` run took about 16 minutes on this machine.
M1d adds mutation sections and has not yet had a full evidence run.

## M1d foundation and Rust checker implemented

- `Spec/Plan.lean` and `Proofs/Plan.lean` define and prove strict checking, exact coverage, the bridge from M1c reconstruction to strict validity, and lowering to the existing VDP1 `Document`.
- `Plan.check_ok_iff` characterizes acceptance independently with `Plan.Valid`. `Plan.diff_valid` closes the M1c F1/N1 strict-reading obligation using `diff_covers` and `diff_meaning`.
- Lowering preserves the full semantic script, has exact payload size, produces valid admitted documents, strictly round-trips under the supplied digest provider, and reconstructs the target through document events. These are specification-level claims only.
- `plan::validate(source, target, spans, policy)` returns a private `ValidatedPlan` borrowing the original slices and preserving the policy label. Its implementation is extracted and refined against `Plan.check`, including exact errors, termination, success for every valid plan, and the bound fields/accessors. It does not allocate, enforce caller quotas, or claim optimality.
- `vdiff-contracts::plan` contains `PlanError`, `PolicyId::{Unspecified, DpDeleteFirstV1}`, and the `DP_DELETE_FIRST_V1` spelling constant. Policy labels are caller assertions, not proof provenance.
- `conformance/plan.tsv` has 26 cases, with seven successes pinning literals, payload bytes, headers, reconstruction, and strict round trips in Lean. Rust reads every row for validation under both policy labels, including exact errors and handle binding. `PlanPublicFixtures.lean` instantiates the Rust theorem on 25 cases; the 64-bit MAX count remains covered by the Nat fixture, the native target, and the general refinement theorem because Aeneas leaves `usize` width abstract.
- At the validation checkpoint, the proof map had 80 entries, including eleven Rust checker obligations. Its audits covered 33 modules and 4,712 declarations with the unchanged axiom allowlist. All 15 tests passed: the checker agrees with an independent iterator oracle on 184,500 candidate/input triples and accepts the diff for all 65,025 binary pairs.
- `tools/mutations.py::plan_spec_mutations` adds five specification mutants, each with a witness and restored control. All 21 isolated pre-test steps passed, including five required semantic rejections; logs are under `.work/m1d-foundation-mutations/`. Full historical mutations and the complete evidence command have not been rerun.
- `tools/mutations.py::plan_rust_mutations` adds eight Rust mutants with successful extraction, semantic proof rejection, and failures in the plan tests. All 37 isolated steps passed, including 16 required rejections and final restoration/extraction/proof/tests. Its runner is `.work/check_plan_mutations.py`; logs are under `.work/m1d-rust-plan-mutations/`.
- `tools/verify.py` records pending implementation obligations and prevents milestone closure while they remain. The M1c artifacts are untouched; no M1d review pin or full evidence record was written.

## Encoder storage admission implemented

- `encoding::storage` computes exact payload and document sizes from the bound
  plan and checks source, target, operation and payload quotas. The complete
  size, including the 144-byte header, must fit native `usize`.
- `encoding::preflight` additionally checks staging capacity. Both are pure,
  allocation-free and fully refined, including errors, precedence, normal
  termination, success for every fitting request, and the `Plan.Admitted`
  invariant. They do not write bytes or create a finalized document.
- The private arithmetic fold is proved for every represented span slice; the
  document-length bridge is a separate specification theorem. The proof map
  now has 91 entries and nine new statement/contract bindings.
- Fresh `cargo xtask verify` passes all 91 required theorem checks. Audits import
  all 37 modules and check 5,078 declarations against the unchanged axiom allowlist.
- `conformance/encoding.tsv` has 19 shared cases linked to the seven valid plan
  fixtures, with Rust and kernel-checked Lean outcomes. The native arithmetic
  test checks 2,700 combinations against `u128`, including exact `usize::MAX`
  boundaries without enormous allocations. There are 17 Rust tests total.
- `tools/mutations.py::encoding_mutations` covers eleven Rust arithmetic/quota/
  capacity mutants and two specification mutants with witnesses and controls.
  Its isolated runner is `.work/check_encoding_mutations.py`; logs are under
  `.work/m1d-encoding-mutations/`. All 49 Rust-section steps passed, with 22
  required rejections. The separate specification pre-test passed nine steps
  with two required rejections; its runner is
  `.work/check_encoding_spec_mutations.py` and its logs are under
  `.work/m1d-encoding-spec-mutations/`. Both sections are called by the full gate.
- Avoid naming Rust parameters `plan` when invoking its methods: the pinned
  extractor lets the generated parameter shadow the Lean `plan` namespace.

## Payload lowering and spooling implemented

- `encoding::spool` takes the bound validated handle, limits and actual output
  slice. It preflights before writes. Errors preserve the whole buffer; success
  clears the 144-byte header, writes the exact VDP1 payload at offset 144, and
  preserves the suffix after the admitted total. It allocates no literal pool.
- `Spec.Encoding.payloadFrom_eq` relates direct target traversal to the existing
  `Vdp1.payload (Plan.literals target spans) spans`. `Refinement/Spool.lean`
  proves u64 byte emission, opcode selection, per-span output/cursor advances,
  payload traversal and the public spool, including termination and errors.
- The refinement assumes `PlanWf`, which strict validation establishes for the
  private Rust handle. It does not assume quota or capacity admission. Success,
  rejection and termination have public statements and contract bindings. A
  separate specification theorem pins the invalid zero magic before finalization.
- All 19 shared encoding fixtures now check Rust/Lean staging bytes or complete
  error atomicity. Rust runs both policy labels. Additional native tests cover
  24 u64 byte/range combinations, multiple insertions, counts 256/257 and header
  reuse. There are 19 Rust tests and 103 proof-map obligations.
- Fresh `cargo xtask verify` passes all 103 obligations, with 38 imported
  modules and 5,394 declarations under the unchanged axiom allowlist. Logs are
  `.work/spool-verify.log` and `.work/spool-tests.log`.
- The integration test includes `apply.rs` as a private module so its included
  `encoding.rs` can call the same private `copy_bytes`; extracted sources still
  contain no conditional compilation or public unchecked helpers.
- `tools/mutations.py::spool_mutations` is wired into the full gate. Its isolated
  runners are `.work/check_spool_mutations.py`,
  `.work/check_spool_tail_mutations.py` and `.work/check_spool_header_mutations.py`,
  with corresponding `.work/m1d-spool*-mutations/` logs. It covers low-byte reduction, u64 division,
  INSERT opcode, length-field offset, KEEP cursor, literal offset, header byte
  and header clear length. All eight extract and fail both proof and native
  tests (16 required rejections). Pre-testing was split into three batches
  after hardening the proof scripts; all restored controls pass. The selected
  38 successful steps are in `.work/spool-mutation-summary.json`. The full
  historical mutation/evidence run and independent review are still pending.
- A shifted length field now has an explicit arithmetic proof obligation.
  The staging theorem uses a local `maxRecDepth 4096` so the 143-byte-clear
  mutation reaches false byte equality instead of an elaborator depth error.
  Keep semantic rejection markers strict; do not accept mechanical failures.

## Next: M1d header/digest finalization

The plan row (`first-tool-plan.md`): diff-plan validation and lowering; the Rust VDP1 encoder, header and digest finalization, and payload spooling. Gate: exact byte comparison, coverage and reconstruction preservation; the encoder refines `Document.encode`. Reconstruction checking alone carries no optimality claim.

Obligations already recorded for M1d:
- **Payload lowering is implemented** against `Vdp1.payload (Plan.literals target spans) spans`, using the bound validated handle. Keep the complete-document proof tied to `Plan.lower`; do not regress to permissive `Spec.planEdits` as validation.
- **A Rust encoder proved against `Spec.Vdp1.Document.encode`**, plus header and digest finalization (M1b ADR); payload spooling is now proved. Digests stay a host provider: `strictDecode` takes the digest as a parameter.
- **Detached result metadata**, using the policy-ID constant now in `vdiff-contracts` (M1c O4, section 3.5).
- The checker validates plans; it must not infer optimality (section 7.5).

Read `spec/0005-m1d-plan-lowering.md` before implementing. It fixes the representation, error precedence, VDP1-only lowering target, and input binding for the private Rust `ValidatedPlan`. Storage/overflow admission and payload spooling are implemented. Next implement header/digest finalization and complete `Document.encode` correspondence. The finalizer must bind the validated handle and the exact payload/digest inputs; returned `Storage` metadata alone is not an admission token. `spool` already takes the bound handle and preflights its actual buffer; it returns an invalid zero header, not a finalized patch. Keep the functions in the existing extracted crate until M1e settles multi-crate extraction. Clear `PENDING_OBLIGATIONS` entries only as the implementation and evidence land.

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
- `spec/0001`–`0005`: the decision record for each milestone.
- `evidence/*-review.md` and `evidence/*-independent-review.md`: the claims, the gaps, and the review findings with their resolutions.
- `formal/VerifiedDiff/Statements.lean`: every reviewed claim in one place.
