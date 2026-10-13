# M1e harness review, commit 6227858 (on top of cb55cb3)

Verdict: **pass.**

This review covers the mutation harness only, the one file `tools/mutations.py`, changed by two commits:

- `cb55cb3` repaired stale anchors. The `plan_rust_mutations` cases were re-pointed at the unit checker in `crates/vdiff-check/src/plan.rs`, and `spool-header-byte` was anchored to the header copy in `spool`. The reviewer found the plan-rust proof gate blocking: it built `VerifiedDiff.Refinement.Plan`, which does not reach the checker units. The zero-length test marker also missed the panic inside `src/plan.rs`. Verdict for `cb55cb3`: blocked.
- `6227858` fixed both. The proof gate builds `VerifiedDiff.Refinement.Checking`. The test marker accepts any `vdiff-check` panic. `source-remainder` accepts the `Type mismatch: After simplification` marker, for that case only.

What was checked:

- Anchors: every replacement anchor in `tools/mutations.py` occurs exactly once in its target file, or is the intended first-occurrence case (`sliced-input-binding`). The six append-only boundary cases are checked separately. The `ast` check covers 100 replacement anchors.
- Meaning: each of the eight plan-rust mutants breaks the checker property its old version targeted, on a success or error path that the checker reaches.
- Spool: `spool-header-byte` observes the mutated header through the Rust encoding tests and the `Refinement.Spool` Lean proof.
- Compile: each plan-rust mutant passes `cargo check -p vdiff-check`.
- Gate, run on a snapshot with the harness's own commands (format, extract, proof, tests, restore): all eight mutants are rejected by a Lean error in `formal/VerifiedDiff/Refinement/Checking.lean` and by a `vdiff-check` panic, and the restored tree passes.
- Re-check of `6227858`: the reviewer repeated the `source-remainder` Lean gate from a fresh archive and re-checked the markers. The other seven Lean rows are the author's logs. The reviewer ran the same module for all eight in the `cb55cb3` round.

Not run in this review: `python3 tools/verify.py evidence` (the full run, about two hours) and the workspace test suite.

## Review history for M1e

The independent reviewer checked each of these commits, in a fresh copy of the commit, before
the next one was made. Its findings were fixed in the following commit, and each re-check
confirmed the fixes.

| Commit | Verdict | Outcome |
| --- | --- | --- |
| 5180ecd | pass with fixes | Majors M1 to M4 and minors m1 to m9 fixed in 5405dac |
| 4058fd1 | pass with fixes | Nits N1 to N6 disclosed or fixed in 4058fd1 |
| 988daeb | pass with fixes | Cleaning slice: public finish made test-only in dfe54a8 |
| dfe54a8 | pass with fixes | Checked multiplication and ADR wording in e383ebc |
| e383ebc | pass | Final check of the cleaning slice |
| 3c13a1f | pass with fixes | Documentation corrections in 5a3b149 |
| 5a3b149 | pass with fixes | Closure-record wording in 52415a1 |
| 52415a1 | pass | Confirmation of the closure-record wording |
| 7085092 | pass | Harness fix: the mutation disposable root is resolved before the output substitution (one line in tools/mutations.py, reproduced by the reviewer) |
| cb55cb3 | blocked | Anchor repair. The plan-rust proof gate built `Refinement.Plan`, which does not reach the checker, and the zero-length test marker missed the `src/plan.rs` panic. Fixed in 6227858 |
| 6227858 | pass | Gate fix re-checked: the markers match semantic Lean and panic failures. The `source-remainder` gate was re-run from a fresh archive. The other seven Lean rows are the author's logs |

## Residual items, recorded and not fixed here

- `spool_advance` clears the header with `copy_bytes(&[0; 144], 0, clear_len, out, 0)` in `crates/vdiff-check/src/encoding.rs`. No mutant targets it. This is pre-existing and low severity. It is a coverage gap for HANDOVER.
- `plan-rust-always-error` makes `conclude` return `ZeroLength` on every terminal session, including sessions that fail with a real error. It still kills every success path, so it is accepted as a success-path mutant.
