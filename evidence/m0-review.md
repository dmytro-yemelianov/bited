# M0 implementation review

The implementation establishes the intended Lean-to-Rust design and Rust-to-Lean refinement cycle. `apply_refines` covers every represented source, program and output slice, without a successful-input precondition. Its outer Aeneas computation terminates normally; a typed Rust `Err` remains an ordinary returned value. This avoids confusing Rust validation errors with translation-level failures.

`apply_success` takes the independent unbounded edit meaning, literal-range validity and an explicit capacity bound. It guarantees success and the exact target plus the preserved unused suffix. `apply_sound` requires no prior validity assumption: every success has the edit meaning, fits capacity and preserves the buffer length and unused suffix. The edit meaning's base case requires complete source consumption. The specification is parametric in symbols and is instantiated with bounded Rust bytes in the implementation theorems.

The byte-copy proof decreases `count - i`; the operation-loop proof decreases `operations.length - i`. Checked bounds imply all machine additions and slice accesses are safe. The range predicate uses subtraction before comparison, so malformed maximal indices do not overflow. The public API uses native-width indices; there are no wire conversions to prove in M0. Capacity failure and malformed programs may retain earlier staging writes, which callers must discard.

The author reviewed the following potential gaps:

- A theorem conditional only on successful execution: addressed by `apply_success`, plus explicit valid-case and capacity fixture proofs.
- A separate handwritten executor presented as Rust verification: addressed by fresh extraction, a theorem over the generated body, and Rust mutations that re-extract before failing the proof.
- Output correctness without a frame condition: addressed by exact final-buffer equality and `apply_sound`.
- Valid-input proofs hiding panics on malformed input: addressed by unconditional `apply_refines` and `apply_terminates`.
- Stale generated files or omitted proof modules: checked independently of git status, including full file membership and import audits.
- Forbidden axioms outside the project namespace: checked transitively; the mutation introduces `Foreign.unsound` and a project theorem depending on it.
- Runtime/extraction code selection: both covered crates have no features, conditional compilation or build scripts; verification rejects introducing these until correspondence is reviewed. The configurations and compiler identities are recorded explicitly.

Four semantic mutations change Rust KEEP copying, DELETE cursor movement, final consumption checking, and success to an error. Each must extract successfully, then fail the Lean refinement build. Separate mutations challenge stale content, file membership, module imports, transitive axioms and required proof coverage. A clean source snapshot is verified first with pinned dependency caches and no project build cache. Logs and actual exit codes are recorded under `evidence/`.

This is the author's review, not an independent review. The independent theorem-statement and gate review is recorded separately in `m0-independent-review.md`, which also lists the changes made in response. No M1 features are claimed.

## Executed technical gates

On 2026-10-11, `cargo xtask evidence` completed successfully on the recorded macOS ARM64 configuration. Both Rust tests passed, including all 20 shared fixtures and four maximal-range assertions. Lean checked all nine project modules and audited 504 project declarations. A clean source copy passed runtime tests and verification. All four Rust mutants extracted successfully and failed semantic proof obligations; all five gate mutations were rejected. The evidence input hashes were checked against the final working sources.
