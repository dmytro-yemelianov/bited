# vdiff

M0 implements byte patch application in safe, allocation-free Rust and proves the extracted implementation against an independent Lean specification. This repository does not yet provide a diff engine or command-line patch tool.

The correspondence is:

```text
Lean edit semantics -> Rust design
Rust -> Charon LLBC -> Aeneas-generated Lean -> refinement proof
```

`vdiff-contracts` defines KEEP, DELETE, INSERT, a patch program with its own literal pool, and typed errors. `vdiff-check::apply` writes into caller-provided staging storage. Successful execution consumes all source bytes, returns the output length, and preserves the unused buffer suffix. Discard staging on error.

## Check it

The recorded configuration is macOS ARM64, runtime Rust 1.88.0, extraction Rust nightly-2026-09-17, and Lean 4.31.0. Exact Charon/Aeneas revisions are in [tools/toolchain.env](tools/toolchain.env). Other configurations have no recorded M0 evidence.

Install both Rust toolchains through rustup and Lean through elan. Supply a built Aeneas checkout at the pinned revision, with the matching Charon checkout and binaries at `bin/aeneas` and `charon/bin/charon`. Its Lean library must be the one from that same checkout. Building those upstream tools also requires OCaml 5.3.0 and their documented build dependencies.

```sh
python3 tools/bootstrap.py /path/to/pinned/aeneas
# An existing matching .lake/packages cache is optional:
# python3 tools/bootstrap.py /path/to/pinned/aeneas --lean-cache /path/to/.lake/packages
cargo xtask test
cargo xtask verify
cargo xtask mutations
cargo xtask evidence
cargo xtask review-status
```

The bootstrap copies the toolchain into an ignored local directory. It never depends on the Downloader repository. `python3 tools/bootstrap.py --check` validates existing prerequisites. For upstream build instructions, use [the pinned Aeneas README](https://github.com/AeneasVerif/aeneas/tree/d119a474f852781f8ae88a85424f2f8ba8407b82).

`extract` regenerates the committed Lean model. `verify` extracts into a temporary directory, compares complete file contents and membership, rebuilds the project proofs, audits imports and transitive axioms, checks shared fixture freshness, and requires the named theorem coverage. The rebuild includes [Contract.lean](formal/VerifiedDiff/Contract.lean), which requires each claimed theorem to prove its reviewed statement in [Statements.lean](formal/VerifiedDiff/Statements.lean), so a weakened claim fails to build. `mutations` tests rejection in disposable copies. `evidence` runs tests, verification and mutations together, then records source/configuration hashes and actual outcomes. `review-status` compares the reviewed statements, definitions and gates with [the review pin](evidence/m0-review-pin.json); evidence claims milestone closure only while that review is current.

## Proof boundary

The public theorems in [Public.lean](formal/VerifiedDiff/Public.lean) establish totality, success for valid programs with enough capacity, and soundness/frame preservation for every success. The full refinement theorem also covers deterministic typed errors. The logical axiom allowlist is `propext`, `Classical.choice`, and `Quot.sound`; there are no admitted project proofs or custom external models.

The claim assumes the Lean kernel, pinned translation tools, Aeneas's scalar/slice/result models, and runtime compiler/code generation. It does not cover diff optimality, VDP1 decoding, digests, filesystem publication, resumable resource budgets, or other build targets. Native fixtures complement the proofs; they are not the Rust-to-Lean correspondence argument.

Read [the implementation report](evidence/m0-review.md), [independent review](evidence/m0-independent-review.md), [proof map](evidence/proof-map.json), [machine-readable evidence](evidence/m0.json), and [development plan](first-tool-plan.md).
