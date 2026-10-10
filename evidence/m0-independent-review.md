# M0 independent review

Reviewer: Claude (Opus 5.5), in a session separate from the M0 author, on 2026-10-11 at the repository owner's request. Scope: the claimed theorem statements, the definitions they read, the trust boundary and the M0 gates. The reviewer read every source, specification, gate script and evidence file, independently re-ran `cargo xtask test` and `cargo xtask verify` on the submitted sources (both passed), and probed the gates with additional mutations in disposable copies.

## Verdict

The theorem statements are accepted. The gates are accepted after the fixes below. With those fixes, and `cargo xtask evidence` passing while this review is current, M0 meets its closure criteria for the covered in-memory byte patch slice.

## Theorem statements

- `apply_refines` equates the abstracted Rust result and final buffer with `Spec.apply` for every represented source, program and output slice. Aeneas's `⦃ ⦄` is `spec`, defined by `DWP`, a least fixed point in which failure and divergence are false (`Aeneas/Std/WP.lean`, `Aeneas/Data/Coinductive/ITreeWP/DWP.lean`). The statement is therefore total correctness, and a typed `Err` is an ordinary returned value.
- `apply_terminates` follows from `apply_refines`.
- `apply_success` assumes exactly the independent edit meaning, in-range literal references and `target.length ≤ out.length`. It fixes the returned length and the entire final buffer. Its hypotheses are satisfiable for concrete Rust-model values (R3).
- `apply_sound` has no precondition. Every success yields a prefix with the edit meaning, whose empty-program case requires complete source consumption, and preserves the buffer length and unused suffix. With `Spec.deterministic`, that prefix is the unique target.
- `meaning` is independent of the Rust loop. `Spec.step` and `Spec.run` deliberately mirror the executor's error precedence and are the oracle for error kinds and partial staging. Error kinds are therefore specified operationally; the contrapositive of `apply_sound` gives "invalid program implies `Err`".
- The abstraction functions are total and structural. The only representation precondition is the slice bound built into Aeneas's `Slice`.
- The proofs are generic over Aeneas's `Usize` width, so they cover the recorded 64-bit target.

## Findings

**R1, major, fixed.** The coverage gate checked only that the named theorems exist. Adding the hypothesis `(vacuous : False)` to `apply_success` left every proof valid, and `cargo xtask verify` passed with only an unused-variable warning. Statement review was therefore not bound by any gate. Changes:
- `formal/VerifiedDiff/Statements.lean` states the four claims as propositions. It imports only the generated model, the specification and the abstraction functions, so later modules cannot change how the statements elaborate.
- `formal/VerifiedDiff/Contract.lean` requires each claimed theorem to prove its statement, using fully qualified names, so changing a claim fails the build.
- The abstraction functions moved unchanged to `Refinement/Abstraction.lean`.
- `evidence/m0-review-pin.json` records SHA-256 hashes of these modules, the definitions they read, the fixtures, the gates, the dependency manifest and this record. `cargo xtask review-status` compares them, and `evidence` sets `milestone_closed` only while the review is current.
- The new mutation `weakened-statement` is rejected by `Contract.lean`.
- The new `contract-drift` mutation first pins a review of the unchanged disposable copy and checks that it is current. It then changes `Spec/Edit.lean` and requires the review to become stale, naming exactly that file.

**R2, minor, fixed.** Task 5 asks for an always-error implementation that challenges the success theorem. The existing `always-error` mutant is rejected by the refinement lemmas in `Refinement/Apply.lean`, before `apply_success` is involved. The new `spec-always-error` mutation changes the Rust and `Spec.run` consistently, and extraction succeeds. The gate then requires an error inside `run_success`, on which `apply_success` depends. `run_sound` remains true for this mutant: its proof script breaks, but its statement still holds. With both semantic proofs stubbed, the gate also requires `Refinement/Apply.lean` to build against the co-mutated pair. The rejection therefore comes from the edit meaning, not from refinement.

**R3, minor, fixed.** The fixture admission proofs instantiated `ProgramValid` at `List Nat` rather than the exact `apply_success` hypotheses over `Slice U8` and `absOp`. `formal/VerifiedDiff/PublicFixtures.lean` is generated from the same table. It applies `apply_success` to concrete Rust-model values for every valid fixture, and the resulting final buffers match the table. `verify` checks that this module is fresh.

**R4, documentation, fixed.** Operations are checked in program order, so an error describes only the first failing operation. With source `41`, the program `K:1,D:0` reports `OutputCapacity` for capacity 0 and `ZeroLength` for capacity 1. A caller must not read `OutputCapacity` as "a larger buffer will succeed". The representation ADR now says so, and two shared fixtures pin the behavior.

## Observations without required change

- The M0 sources are not yet committed; the repository's only commit is empty. Evidence binds content by SHA-256, and the clean-copy control approximates a clean checkout. Commit the sources and regenerate evidence from that revision before tagging M0.
- The pinned toolchain includes `leanchecker`, which can replay project modules through the kernel. It is not a gate. No bypass construct (`debug.skipKernelTC`, `implemented_by`, `extern`, `unsafe`, `native_decide`, `sorry`) appears under `formal/`.
- The axiom audit selects declarations by namespace. Root-namespace declarations are audited only through the claimed theorems that use them, which suffices for the claims.
- A later theorem could state that a valid program with insufficient capacity returns exactly `OutputCapacity`.

## Independence of the fixes

The reviewer authored R1–R4. They add checks, proofs, fixtures and documentation. They do not change the Rust implementation, the generated model, the specification definitions or the claimed statements; the abstraction functions moved verbatim.

A separate agent reviewed this delta before the pin was recorded. It found no soundness defect and confirmed the following:
- The restated statements match exactly.
- The abstraction functions moved verbatim.
- The fixture generator's output is unchanged for the original table.
- Every public instance and both new table rows are correct.

It found five problems, and the descriptions above reflect the corrected versions:
- The first `contract-drift` check passed trivially without a pin.
- The contract statements were elaborated after importing unpinned modules.
- `spec-always-error` matched warnings and credited `run_sound` incorrectly.
- Several gate files were missing from the pin.
- A malformed pin raised an uncaught exception.

## Executed gates

`cargo xtask evidence`, run after this record was pinned, writes the commands, exit codes, log hashes, input hashes and review status to `evidence/m0.json` and `evidence/mutations.json`.
