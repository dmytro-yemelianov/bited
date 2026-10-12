# vdiff

M0 implements byte patch application in safe, allocation-free Rust and proves the extracted implementation against an independent Lean specification. M1a adds canonical normalization of operation spans, M1b adds streaming decoding and application of VDP1 patch files, and M1c adds a bounded reference diff with minimum insertion/deletion cost, all proved the same way. M1d adds proved Rust plan validation and complete bounded VDP1 encoding. This repository does not yet provide a production diff engine or a command-line patch tool.

The correspondence is:

```text
Lean edit semantics -> Rust design
Rust -> Charon LLBC -> Aeneas-generated Lean -> refinement proof
```

`vdiff-contracts` defines KEEP, DELETE, INSERT, a patch program with its own literal pool, and typed errors. `vdiff-check::apply` writes into caller-provided staging storage. Successful execution consumes all source bytes, returns the output length, and preserves the unused buffer suffix. Discard staging on error.

`vdiff-contracts::span` defines cursor-based spans whose inserts read a literal stream in order, as VDP1 ADD data does. `vdiff-check::normalize` rejects empty spans and merges adjacent spans of the same kind in place. Success returns `start`: the canonical program is `spans[start..]`, and earlier entries are unchanged. See [the M1a ADR](spec/0002-m1a-normalization.md).

`vdiff-check::vdp1` decodes VDP1 version 1 as a stream:
- `next` consumes any chunk and reports one event: the header, a span, or a range of literal bytes within the chunk.
- `apply_event` and `check_header` apply events to an immutable source and caller-provided staging.
- `finish` checks end of input.
- `apply_patch` does all of this for a complete in-memory patch.

The decoder keeps bounded state and never collects operations or literals. A caller driving `next` and `apply_event` passes each event's chunk and the returned decoder to `apply_event`, and the same staging buffer to every call. Digests are not checked; the host checks them with its SHA-256 provider. See [the M1b ADR](spec/0003-m1b-vdp1.md).

`vdiff-engine::dp::diff` computes the `dp-delete-first-v1` reference diff between two byte slices as canonical spans. INSERT spans take their bytes from the target. The caller provides a distance table of `cells(n, m) = (n + 1)(m + 1)` entries and the output slice, and checks `cells` against its configured limit before allocating the table. A short table is rejected before any work, and `n + m` spans always suffice. See [the M1c ADR](spec/0004-m1c-reference-diff.md).

`vdiff-kernel::admission::reference_cells(n, m, max_cells)` provides a proved, pure check for that table count. It returns the exact count when it fits both `usize` and the inclusive cell quota; `SizeOverflow` precedes `CellLimit`. Its result agrees with the separate engine's `cells` function. The function allocates nothing and is not a reservation. Combined byte admission, native allocation and the cumulative fuel ledger are described below. See [the cell admission ADR](spec/0007-m1e-reference-admission.md).

`vdiff-kernel::workspace::reference_storage` adds proved byte accounting for the DP table and `n + m` reserved spans. It checks the cell/span quotas, both per-allocation bounds, native arithmetic and their combined byte quota before allocation. `vdiff-host::ReferenceWorkspace::new` supplies the actual Rust element sizes and `isize::MAX`, then reserves both buffers fallibly. `run` checks the admitted input lengths, reuses the buffers and returns a strictly validated plan borrowing the immutable input slices. The budget covers requested element storage; allocator overhead, input snapshots and encoding/staging are separate. Native allocation and orchestration are tested host code outside the extracted proof. See [the workspace ADR](spec/0008-m1e-reference-storage.md).

`vdiff-kernel::fuel` now provides a proved cumulative ledger with a protected cleanup allowance. One grant may be outstanding; settlement charges reported work and releases the unused reservation. Positive dispatches must fund a useful minimum, zero requests permit no progress, errors preserve state, and cleanup is irreversible. No transition replenishes a pool. The ledger is private, non-copyable accounting state; the later job coordinator must own it and drive bounded services. The sliced engine below reports bounded work; ledger integration and host/checker/codec slicing remain pending. See [the fuel ADR](spec/0009-m1e-fuel-ledger.md).

`vdiff-engine::sliced` borrows the immutable inputs and mutable buffers in a private session. `advance(session, grant)` computes at most that many individual DP cells or trace transitions and returns the updated session. Zero grants and terminal calls preserve the complete session; capacity failure is latched and charged. `into_output` exposes only completed scripts. The extracted Rust API is proved to preserve the reference policy, make progress for positive grants, and give identical work/outcome/output for any finite grant partitions with equal sums. Strict checking remains synchronous in the host. See [the sliced reference ADR](spec/0010-m1e-sliced-reference.md).

`vdiff-contracts::initialization` defines a provider-backed `InitializationSink` with one-element cell/span pushes, an `InitOutcome` and an `InitReport`. `vdiff-kernel::initialization::{start, advance}` drives preparation in bounded units: every attempted callback, including rejection, costs one unit, failures latch, and zero or terminal calls make no callbacks. The extracted API is proved to make progress for positive grants and to give identical work, outcome and storage for any finite grant partitions with equal sums. `vdiff-host` reserves empty pending buffers, checks admitted length and actual capacity before each push, and requires completed preparation with exact buffer lengths before consuming readiness. `initialize_budgeted` and `ReferenceExecution::advance` reserve from an existing ledger, dispatch, and settle actual work before returning outcomes; compatibility `new`/`run` drive the same machines synchronously. No `resize`, `set_len`, uninitialized references or unsafe code was introduced. See [the preparation ADR](spec/0011-m1e-reference-preparation.md).

`vdiff-check::plan::validate(source, target, spans, policy)` compares KEEP bytes exactly, checks both inputs' ranges and complete coverage, and rejects zero or adjacent equal-kind spans. It returns a private `ValidatedPlan` borrowing the original inputs and spans. Its read-only accessors expose the bound fields; no public constructor bypasses checking. The supplied `PolicyId` is a label and grants no optimality evidence. Every valid canonical plan succeeds, and every typed error agrees with the [Lean contract](formal/VerifiedDiff/Spec/Plan.lean), including error precedence. Validation never allocates and is proved to terminate on every represented input. Caller quotas are separate.

The [M1d lowering proofs](formal/VerifiedDiff/Proofs/Plan.lean) establish that the reference diff passes validation and that lowering and digest finalization produce reconstructing VDP1 documents at specification level. `encoding::storage` and `encoding::preflight` now compute exact document sizes and enforce overflow, quota, and capacity limits before staging. Their Rust refinement covers both success and typed errors. `encoding::spool` rechecks its actual buffer and emits exactly the lowered VDP1 payload without allocating literals, clears the 144-byte header, preserves the unused suffix, and leaves the whole buffer unchanged on admission errors. `encoding::encode` completes the same spool with a header and three digests. Its host `DigestProvider` receives the exact source, target and encoded payload; provider termination and SHA-256 correctness are explicit assumptions. Success matches `Document.encode`, preserves the unused suffix, and returns exact storage lengths plus the caller's policy label in detached `Encoded` metadata. Admission errors preserve the entire buffer and do not call the provider. Discard staging after a provider panic. M1d is closed at tag `m1d`, with current independent review and full technical evidence. See [the M1d ADR](spec/0005-m1d-plan-lowering.md).

## Check it

The recorded configuration is macOS ARM64, runtime Rust 1.88.0, extraction Rust nightly-2026-09-17, and Lean 4.31.0. Exact Charon/Aeneas revisions are in [tools/toolchain.env](tools/toolchain.env). Other configurations have no recorded M0 evidence.

The gate scripts require Python 3.11 or newer (standard-library TOML parsing). Install both Rust toolchains through rustup and Lean through elan. Supply a built Aeneas checkout at the pinned revision, with the matching Charon checkout and binaries at `bin/aeneas` and `charon/bin/charon`. Its Lean library must be the one from that same checkout. Building those upstream tools also requires OCaml 5.3.0 and their documented build dependencies.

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

`extract` regenerates the committed Lean model. `verify` extracts into a temporary directory, compares complete file contents and membership, rebuilds the project proofs, audits imports and transitive axioms, checks shared fixture freshness, and requires the named theorem coverage. The rebuild includes [Contract.lean](formal/VerifiedDiff/Contract.lean), which requires each claimed theorem to prove its reviewed statement in [Statements.lean](formal/VerifiedDiff/Statements.lean), so a weakened claim fails to build. `mutations` tests rejection in disposable copies. `evidence` runs tests, verification and mutations together, then records source/configuration hashes and actual outcomes. `review-status` compares the reviewed statements, definitions and gates with the current milestone's review pin; evidence claims milestone closure only while that review is current. `tools/verify.py` names the current milestone. M1d is closed at tag `m1d`, with its [review pin](evidence/m1d-review-pin.json) and [evidence](evidence/m1d.json). Its full run passed 21 Rust tests, 110 proof-map obligations, and 309 mutation steps including 153 required rejections. Earlier closed milestones remain reproducible from tags `m0`, `m1a`, `m1b`, and `m1c`. The tools now target **M1e, which remains open**. Its current slices separate the engine from checking, prove cell/byte workspace admission, add fallible native reference-buffer allocation, prove cumulative fuel accounting, prove bounded DP and traceback, and prove provider-backed bounded initialization with native ledger adapters. Sliced checker/codec/digest/cleanup and coordinator-owned job-wide ledger integration, job-wide snapshot/staging admission, lifecycle and native CLI/publication work remain pending. See [the M1e boundary ADR](spec/0006-m1e-kernel-boundary.md).

`vdiff-check`, `vdiff-engine` and `vdiff-kernel` each depend only on `vdiff-contracts`. An unpublished
`vdiff-verify` crate keeps their API entry points reachable for extraction into
one shared Lean model. Proofs refer to the actual checker, engine and kernel functions.
The verification crate is not a production dependency. Extraction rejects
missing proof-map definitions or duplicate shared types, and configuration
checks cover all five extracted crates and the separate native host dependency boundary.

## Proof boundary

The public theorems in [Public.lean](formal/VerifiedDiff/Public.lean) establish totality, success for valid programs with enough capacity, and soundness/frame preservation for every success. The full refinement theorem also covers deterministic typed errors. For normalization they establish totality and success whenever no span is empty and every merged length fits `usize`. Every success is canonical and keeps the byte meaning and edit cost. A canonical slice is returned unchanged.

For the reference diff, every success is the policy's script. It is canonical, consumes exactly the source and produces exactly the target, reconstructs the target from the source, and costs no more than any script that does. The cost equals `n + m - 2·LCS`. With a large enough table and output, the solver always succeeds, and it never panics. Errors are exactly a short table or a short output.

For VDP1, the specification decoder accepts exactly the encodings of valid documents within the caller's limits. This gives both round trips and strict rejection. The Rust decoder refines it for every chunk partition. Each event `next` reports, applied with `apply_event`, is the specification's event application. `apply_patch` succeeds on every valid encoding with a source of the declared length and enough staging, and writes exactly the document's byte meaning. Every success is such a case, and a decoding error is the error of decoding the whole patch. The logical axiom allowlist is `propext`, `Classical.choice`, and `Quot.sound`; there are no admitted project proofs or custom external models.

The claim assumes the Lean kernel, pinned translation tools, Aeneas's scalar/slice/result models, and runtime compiler/code generation. It does not cover other diff engines such as Myers, job-wide fuel integration for the reference diff, digest computation, filesystem publication, resumable resource budgets, or other build targets. M1d's plan checker and complete encoder have Rust refinement. Encoder success and termination are conditional on the explicit digest-provider contract; rejection needs no provider assumption. All 26 plan fixtures run in Rust and Lean, and the checker is tested against an independent oracle on 184,500 small candidate/input triples. Native fixtures complement the proofs; they are not the Rust-to-Lean correspondence argument.

Read the M0 [implementation report](evidence/m0-review.md) and [independent review](evidence/m0-independent-review.md), the M1a [implementation report](evidence/m1a-review.md) and [independent review](evidence/m1a-independent-review.md), the M1b [implementation report](evidence/m1b-review.md) and [independent review](evidence/m1b-independent-review.md), the M1c [implementation report](evidence/m1c-review.md) and [independent review](evidence/m1c-independent-review.md), the M1d [implementation report](evidence/m1d-review.md) and [independent review](evidence/m1d-independent-review.md), the [proof map](evidence/proof-map.json), the machine-readable evidence for [M0](evidence/m0.json), [M1a](evidence/m1a.json), [M1b](evidence/m1b.json), [M1c](evidence/m1c.json), and [M1d](evidence/m1d.json), and the [development plan](first-tool-plan.md).
