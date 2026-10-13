# First tool development plan

Start `vdiff` with a complete Lean 4 and Rust correspondence cycle for byte patch application. The first milestone succeeds when a small production Rust loop is extracted and proved against an independently defined Lean contract. That establishes the development method before implementing the diff engines and native CLI.

This plan follows [Verified Diff/Patch](verified-diff-patch-spec.md), especially sections 3, 10, 11 and 17. It concerns the development approach. M0 is closed at tag `m0`; see `evidence/m0-review.md`, `evidence/m0-independent-review.md` and `evidence/m0.json`. M1a is closed: see `spec/0002-m1a-normalization.md`, `evidence/m1a-review.md`, `evidence/m1a-independent-review.md` and `evidence/m1a.json`. M1b is closed: see `spec/0003-m1b-vdp1.md`, `evidence/m1b-review.md`, `evidence/m1b-independent-review.md` and `evidence/m1b.json`. M1c is closed: see `spec/0004-m1c-reference-diff.md`, `evidence/m1c-review.md`, `evidence/m1c-independent-review.md` and `evidence/m1c.json`.

## Lean 4 and Rust development cycle

The two directions serve different purposes:

- **Lean to Rust:** Define semantics, invariants, preconditions, errors and theorem statements first. These determine the Rust representation and implementation obligations.
- **Rust to Lean:** Translate the actual covered Rust through Charon and Aeneas, then prove that the resulting model satisfies those contracts.

```text
Handwritten Lean semantics and property theorems
                         |
                  guide Rust design
                         v
              Pure sequential Rust source
                         |
                 Charon -> LLBC -> Aeneas
                         v
                 Generated Lean model
                         |
                implementation refinement
                         v
        Covered Rust function satisfies Lean contract
```

The handwritten specification and the generated model are separate artifacts. A proof of the former becomes a claim about the Rust function only through the latter and a correspondence theorem. Lean does not generate the production Rust in this approach.

For each function, the evidence record identifies its Rust symbol and source configuration, generated Lean declaration, handwritten contract, refinement theorem, property theorems and assumptions. Changes to Rust require regeneration and proof checking in the same task.

## Lessons from the reference projects

| Project | Development approach | Consequence for vdiff |
| --- | --- | --- |
| Downloader | Pure Rust is extracted with pinned Charon/Aeneas; handwritten Lean specifications and refinement proofs remain separate. Runtime trace checking covers a different layer. | Follow this correspondence cycle from the first computational function. Keep extraction and runtime compiler versions explicit. |
| maked | Executable Lean semantics accompany Rust; differential fuzzing and decision replay check observed behavior. Its README explicitly limits the proofs to the model. | Use executable specifications and differential checks for feedback, while retaining a separate refinement gate for Rust claims. |
| DEFLATE | Its bridge ADR records a failed toolchain spike and a decision to use differential tests. Its verification boundary states that Rust correspondence is not proved. | Resolve extraction compatibility at M0. A toolchain problem cannot silently change the meaning of a verified release. |
| Barvinca | Specifications, acceptance cases, implementation and verification gates structure delivery. Its tool registry makes policy explicit. | Turn each semantic claim into a named acceptance gate, and keep policy, implementation and evidence aligned. This is a delivery-process example rather than evidence of a Lean-to-Rust refinement bridge. |
| Grasida/onepass | Its operating rules require gates that demonstrably fail under mutation; its README distinguishes shipped behavior from incomplete or unsupported milestone claims. | Review theorem statements and derive completion claims from executed gates. Test totals alone cannot establish completion. |

Downloader's `Allocator.shrink` is a useful proof-design example: its current refinement statement includes the returned tail and preservation of other fields, in addition to the intended segment transformation. The original spike report explains why proving only the main list transformation missed a meaningful obligation.

## First milestone

M0 covers byte edit semantics and one checked patch execution loop. Its output is a proved implementation slice, with explicit coverage. Diff optimality, the VDP1 parser, cryptographic checks and filesystem publication enter later milestones.

### Task 0 Establish the workspace

- [x] Create root Cargo and Lake manifests, lockfiles, toolchain pins and `formal/` as the Lean source directory.
- [x] Add only `vdiff-contracts`, `vdiff-check` and `xtask`, plus the initial Lean module imports needed by Task 1.
- [x] Confirm both language toolchains can build this workspace. Compilation at this step carries no implementation-proof claim.

**Gate:** A clean checkout with the pinned prerequisites can build the initial Rust and Lean modules. This precedes Task 1's Lean proof checks.

### Task 1 Define the contract

- [x] Define Lean `Keep`, `Delete` and `Insert` semantics, edit cost and complete source consumption.
- [x] Specify nonempty operations, checked source ranges, output capacity and the valid-program predicate.
- [x] Define successful output independently of a particular Rust loop.
- [x] State both directions of the execution contract: valid inputs with enough capacity succeed with the specified output, and successful output is correct. Fix deterministic typed-error precedence for the M0 executor so its Rust and Lean outcomes can be compared exactly.
- [x] State determinism, exact reconstruction, progress and the output-buffer frame property.
- [x] Establish a small shared fixture set: empty identity, nonempty identity, insert-only, delete-only and `ABC -> AXC`, plus zero lengths, incomplete consumption and invalid ranges.
- [x] Prove that the valid fixtures satisfy the theorem preconditions with explicit capacities, so the success theorem cannot be discharged through an impossible admission predicate.
- [x] Record policy and format ADRs for `bytes-v1`, the three representations, canonical operations and VDP1. Pin `dp-delete-first-v1` for the subsequent reference solver.

**Files:** `formal/VerifiedDiff/Spec/Edit.lean`, `Spec/Cost.lean`, `Spec/Patch.lean`, `Proofs/Apply.lean`, `spec/` ADRs and `conformance/` fixtures.

**Gate:** Lean checks the semantic definitions and initial theorems. The contracts define errors and complete consumption before implementation details are introduced.

### Task 2 Pin and demonstrate extraction

- [x] Wire the separately pinned runtime and extraction compilers into the Task 0 workspace, and pin the matching Aeneas Lean dependency.
- [x] Record effective features, conditional compilation, dependency revisions, target/pointer width and arithmetic configuration for both builds; require identical covered code selection or an explicit correspondence argument.
- [x] Translate the concrete operation types and a checked cursor/range primitive immediately.
- [x] Implement `cargo xtask extract` and `cargo xtask verify` with failure propagation.
- [x] Make `verify` combine fresh extraction comparison, rebuilding project proof modules, module/axiom audits and required proof-map coverage. Task 2 establishes extraction/compilation; missing M0 theorems remain incomplete until Task 4.
- [x] Make regeneration compare temporary extraction output with the recorded generated files. Detect added and removed files as well as changed content; verification should also work before a task is committed.
- [x] Reject unexpected generated axioms and unapproved external models. Record standard-library models as part of the trust boundary.

**Starting pins:** Rust `1.88.0`; Aeneas `d119a474f852781f8ae88a85424f2f8ba8407b82`; Charon `798016509139eb51f0d764645f76d068d34ba5f6`; extraction Rust `nightly-2026-09-17`; Lean `v4.31.0`; OCaml `5.3.0`. Downloader's local toolchain establishes a working starting combination. The vdiff extraction still needs its own gate.

**Gate:** Actual Rust produces generated Lean with reproducible configuration, and Lean builds against the matching library. No generated body is edited by hand.

### Task 3 Implement the patch execution loop

- [x] Implement safe sequential application with explicit loops, checked arithmetic, immutable input and caller-provided output storage.
- [x] Keep semantic scripts, input-bound diff plans and self-contained patch programs as distinct types. Only the byte patch program is needed by this initial executor.
- [x] Probe the intended slice and enum representation before expanding the implementation. Keep loop helpers small enough that extraction exposes manageable state.
- [x] Return typed errors for malformed operations, source/literal-range failure, insufficient output capacity and incomplete source consumption. M0 uses native-width indices, so wire integer-conversion errors belong to M1b (see `spec/0001-m0-representation.md`).
- [x] Specify that partial output after an error is invalid staging data, consistent with spec section 11.3.
- [x] Run shared fixtures against the handwritten Lean executor and Rust executor, and regenerate after each implementation change.

**Files:** `crates/vdiff-contracts/src/patch.rs`, `crates/vdiff-check/src/apply.rs`, scoped Rust tests, and `formal/VerifiedDiff/Generated/`.

**Gate:** Both executors agree on the fixtures, including error outcomes, and the actual Rust loop extracts. Fixture agreement provides test evidence while the refinement proof is developed.

### Task 4 Prove the implementation contract

- [x] Prove that the extracted loop implements the handwritten operation semantics.
- [x] Prove success for every valid program with sufficient output capacity; a theorem conditional only on success cannot close M0.
- [x] Prove successful execution consumes exactly the source and returns the expected output prefix and output length.
- [x] Prove termination and absence of translation-level panic, overflow and indexing failures for every represented input admitted by limits, including invalid operations that require an error return.
- [x] Cover invalid inputs with typed Rust error returns, distinguishing those returns from failure in the extracted execution model.
- [x] Prove preservation of the unused output-buffer region and relevant state fields.
- [x] Define the abstraction relation and justify every representation precondition through checked construction or the public API contract. Distinguish the successful output frame from permitted partial writes on error.
- [x] Expose stable theorem names through `formal/VerifiedDiff/Public.lean`.

**Files:** `formal/VerifiedDiff/Refinement/Apply.lean`, supporting loop lemmas and `Public.lean`.

**Gate:** The actual generated function satisfies the contract. The theorem's preconditions match the public API, and its postcondition covers returned values and state changes.

### Task 5 Demonstrate that the gates fail

- [x] Mutate a KEEP copy, a DROP cursor update and final source-consumption validation in disposable copies; include an implementation that always returns an error to challenge the success theorem.
- [x] Regenerate the semantic mutations and observe refinement failures. Test-only rejection does not demonstrate the implementation-to-proof connection.
- [x] Demonstrate rejection of a stale generated file, an unimported proof module and a forbidden axiom dependency.
- [x] Audit transitive theorem axioms against `propext`, `Classical.choice` and `Quot.sound`. Reject `sorryAx` and undeclared compiler/native-evaluation trust.
- [x] Produce a function-to-model-to-theorem map, toolchain/configuration identities, commands, actual results and trust assumptions.
- [x] Implement the initial `cargo xtask test` and `cargo xtask evidence` paths. Missing proof-map entries or failed checks cannot produce a successful verification report.
- [x] Record M0's implementation outcome and author theorem-statement review.
- [x] Obtain independent theorem-statement and gate review before milestone closure. See `evidence/m0-independent-review.md`.

**Gate:** A clean checkout reproduces extraction and proof checking, and the mutations provide observed evidence that the checks reject broken claims. M0 claims only the covered patch execution slice.

If the bridge fails, first reduce or reshape the Rust representation while preserving the contract. Record the failing construct and proposed resolution. A separately handwritten executable model remains useful, but does not satisfy this specification's implementation-verification gate.

## Continue by proved vertical slices

| Order | Slice | Required evidence |
| --- | --- | --- |
| M1a | Canonical operations and normalization | Meaning/cost preservation, idempotence and Rust refinement |
| M1b | VDP1 structural codec and streaming byte application | Checked lengths and bounds, strict rejection, canonical round trips, bounded buffers and slicing/refinement; digest provider assumptions stated separately |
| M1c | Bounded reference DP diff | Reconstruction, minimum insertion/deletion cost, deterministic `dp-delete-first-v1` traceback and refinement |
| M1d | Diff-plan validation and lowering; the Rust VDP1 encoder, header and digest finalization, payload spooling | Exact byte comparison, coverage and reconstruction preservation; encoder refines `Document.encode`; reconstruction checking alone carries no optimality claim |
| M1e | Pure kernel and native CLI | Allocation-free transitions after initialization, implementation-linked lifecycle/capability invariants, budget failures and private staging; supported file publication behavior checked. Admission enforces the reference diff's configured cell/workspace limit before allocating its table. Before the kernel depends on `vdiff-check`, multi-crate extraction is settled and `dp` moves to an engine crate (section 11.1) |
| M2 | Trace-based Myers and the planned first byte release | Frontier and traceback invariants, optimality, termination, slicing equivalence, checked workspace/fuel behavior, refinement and source-package evidence |
| M3 onward | Lossless lines, isolated host, optimizations and distribution | Each feature earns its own correspondence and configuration-specific evidence |

M1a status: span normalization is extracted and proved (meaning/cost preservation, canonical output, idempotence, declarative rejection and Rust refinement), with shared and exhaustive fixtures and mutation evidence. Its independent statement and gate review is recorded in `evidence/m1a-independent-review.md`; `cargo xtask review-status` reports whether it is current. The next slice is M1b.

M1b status: the VDP1 format contract is proved, giving both round trips and strict rejection. The Rust streaming decoder and streaming application are extracted and refined: the decoder for every chunk partition, caller-driven application event by event, and in-memory application end to end. Fixtures are kernel-checked, Rust partition tests and mutation evidence are in place, and digest checks are excluded from the verified core (host). The Rust encoder moves to M1d, where lowering produces its input. Its independent statement and gate review is recorded in `evidence/m1b-independent-review.md`; `cargo xtask review-status` reports whether it is current. The next slice is M1c.

M1c status: the reference diff is extracted and refined. It returns the `dp-delete-first-v1` script as canonical spans. The script reconstructs the target, its cost is minimal over every reconstructing script and equals `n + m - 2·LCS`, and errors are exactly a short table or a short output. The policy is pinned by a statement and by kernel-checked golden scripts, including `ab -> bb`. All 65,025 binary pairs of length at most seven are checked against an exhaustive-subsequence LCS oracle and the M0 applier. `diff_covers` states that the spans consume exactly the source and produce exactly the target. At the M1c checkpoint the solver was module `dp` of `vdiff-check`, because two Aeneas models that share a contract enum could not be loaded together (see the ADR). The first M1e slice resolves this with one extraction root and moves the solver to `vdiff-engine`; later M1e slices add proved cell/byte admission and native reference-buffer allocation; fuel and sliced execution remain pending. Its independent review is recorded in `evidence/m1c-independent-review.md`; `cargo xtask review-status` reports whether it is current. The next slice is M1d.

M1d status: closed at tag `m1d`. Strict Rust plan validation and complete bounded VDP1 encoding are extracted and refined. Independent review is current, and full evidence passed 21 Rust tests, 110 proof-map obligations and 309 mutation steps, including 153 required rejections. [ADR 0005](spec/0005-m1d-plan-lowering.md) fixes implicit cursor spans over immutable source/target inputs, strict left-to-right errors, and the VDP1 document as the lowering target. `plan::validate` returns a private handle borrowing the exact source, target, and spans and preserving the caller's policy label. Every valid canonical plan succeeds; every success establishes the strict plan invariant; every error matches `Plan.check`; the function and its read-only accessors terminate without allocation. The `PolicyId` type and `DP_DELETE_FIRST_V1` constant are in `vdiff-contracts`, with no provenance or optimality claim attached. All 26 shared plan fixtures run in Rust and Lean, 184,500 candidate/input triples match an independent iterator oracle, and all 65,025 reference-diff binary pairs pass validation. The Lean strict-reading bridge and document-lowering proofs remain in place. `encoding::storage` computes payload and full document sizes without allocation; `preflight` also checks the intended staging capacity. Their refinement proves exact sizes, native overflow including the 144-byte header, caller quotas, capacity equality, and error precedence. Storage metadata is not a transferable authorization token; the encoder must preflight its own buffer. `tools/verify.py` records pending obligations and cannot close M1d while they remain. `encoding::spool` now preflights the actual buffer, clears its header, and writes the exact VDP1 payload directly from the bound target, preserving the suffix; every admission error leaves the entire buffer unchanged. Shared fixtures instantiate the byte theorem in Lean and run in Rust under both policy labels. `encoding::encode` now digests the bound source, target and actual staged payload through an explicit host provider, then writes the exact VDP1 header. Its full byte correspondence, unchanged suffix, errors, conditional termination and detached storage/policy metadata are proved. Admission rejection needs no provider contract. Shared finalized fixtures pin every wire byte and test both policy labels. The synchronous provider interface avoids transferable staging tokens; SHA-256 correctness remains a host assumption. The [independent review](evidence/m1d-independent-review.md) and [full evidence](evidence/m1d.json) record closure. Next: M1e, beginning with multi-crate extraction and the engine/kernel boundary, then admitted workspace allocation and budgeted execution.

M1 closes with all 65,025 pairs of binary sequences of length at most seven, parser/checker hostile-input fixtures, and an end-to-end byte diff/apply demonstration. Check DP's minimum cost against an independent exhaustive-subsequence LCS oracle; subsequently use DP to check Myers. Add policy-specific golden scripts. These tests complement the proofs.

Keep optional trimming disabled until its proof covers the pinned policy's normalized script, or introduce a separate policy ID. Retain `ab -> bb` as a suffix-trimming regression: full DP chooses `Delete, Keep, Insert`, while suffix-first trimming chooses `Delete, Insert, Keep`. Equal minimum cost alone cannot validate that optimization under `dp-delete-first-v1`.

M1e status: the engine/checker boundary is implemented with the pinned toolchain.
An unpublished `vdiff-verify` root explicitly calls public dependency leaves so
Aeneas retains them in one shared model. The unchanged DP implementation is in
`vdiff-engine`; checker and engine depend inward only on contracts. Existing
refinements and statements now reference the corresponding crate namespaces.
The [boundary ADR](spec/0006-m1e-kernel-boundary.md) records the failed re-export
probe, selected solution, configuration and completeness gates. The next slice
adds `vdiff-kernel::admission::reference_cells`, whose exact count, inclusive
quota, overflow precedence and agreement with the extracted engine are proved.
The kernel depends only on contracts; its result is a pure capacity request.
See the [admission ADR](spec/0007-m1e-reference-admission.md). The following slice
adds exact byte requests and span reservations, per-allocation bounds, and a
native `ReferenceWorkspace` that admits before either fallible reservation.
It reuses private buffers and checks input lengths before diff/validation; native
allocation/orchestration remains outside the extracted proof. See the
[workspace ADR](spec/0008-m1e-reference-storage.md). The cumulative fuel ledger
now separately reserves cleanup, bounds useful grants and charges actual work;
its independent state-sequence invariants and Rust refinement are specified in
[ADR 0009](spec/0009-m1e-fuel-ledger.md). ADR 0010 now extracts and refines a
borrowed DP/traceback session with one-cell/one-transition units, exact charging,
latched capacity failure, positive progress and arbitrary finite partition
equivalence of actual Rust calls. ADR 0011 replaces eager buffer initialization
with provider-backed one-element preparation, exact ledger settlement and
native admission/capacity/readiness guards; compatibility entry points stay
synchronous. ADR 0012 adds `vdiff-kernel::coordinator`, which admits one job and
owns its single cumulative ledger for the job's whole life. Every transition checks
the job/request/generation triple, phases advance in a fixed order, and cleanup is
reachable from every computation phase and from failure. The Lean model proves
44 specification theorems and six public claims, and all 65 are bound and audited.
Fifteen shared traces are checked by Lean and by the native kernel test.
ADR 0013 replaces the synchronous strict checker with a bounded session: one unit
inspects a span, compares one KEEP byte, or finishes coverage. The unit machine's
meaning is `Plan.checkFrom`, proved equivalent to `Plan.check` for any sufficient
budget, and grant partitions are observationally equal. The extracted session and
`validate` refine it, with nine semantic mutants checked (`evidence/m1e-checking.json`).
ADR 0014 drives checking under the job's owned ledger: a completed DP candidate
enters the checking phase, every unit is reserved and settled, and only a completed
session yields the validated handle. ADR 0015 latches decoder errors in the public
`Stream` handle: the first `stream_next` error is repeated, with no progress, and
`stream_finish` reports it; the stepping functions are crate-private, and the new
obligations are wrapper lemmas over the closed core proofs. ADR 0016 makes the cleanup
scan of a job buffer accounted work: `scrub` zeroes at most a grant from a cursor, is
refined by its extracted loop, and runs through the cleaning phase's protected pool;
an incomplete scan cannot finish (`evidence/m1e-cleanup.json`, 19 steps). M1e remains
open; next are the codec and digest scans, job-wide snapshot/staging admission and
kernel transitions. ADR 0017 stages an admitted plan as a bounded session of
record units under the coordinator's encoding phase, with the staged bytes equal
to the closed `spool`'s. ADR 0019 writes the header with the three digests as one
bounded unit and refuses a short output; its bytes equal the closed `encode`, with
finalize mutants rejected by Lean and the native test (`evidence/m1e-encode.json`,
24 steps). The streaming digest provider contract under the coordinator stays
pending. No M1e closure or release is claimed.

M1b's streaming proof connects arbitrary chunk partitions to the semantic `PatchDocument`; large ADD literals never require a matching in-memory allocation. Test truncation and boundaries inside headers, length fields and literals. M1e distinguishes tentative header/plan admission from final artifact validation. Test cancellation before and after the single-use commit authorization, duplicate commit events and generation exhaustion.

Basic safe publication belongs to the first file-producing CLI slice. Spec section 9's no-clobber, staging and ambiguous-outcome requirements cannot wait until M4; that later milestone expands host hardening and isolation. Unsupported platform/filesystem modes return an explicit error.

M1 is the development vertical slice. Before the planned M2 byte release, implement `cargo xtask release-check`, create the actual source packages and detached evidence, and verify operation-level `--require-proof` coverage for the running build. Broader registry distribution at M5 does not defer these release obligations. An earlier release using bounded DP would need the same section 17.3 gates.

## Working discipline

Each task moves through contract and acceptance cases, Rust implementation, regeneration, refinement, semantic checks and review. Plan the next implementation slice around the proof obligation that is understood, rather than building the whole engine before attempting correspondence.

Keep the verified core sequential and free of ambient I/O, clocks, randomness and hidden state. The kernel takes external observations as events. Slices expose explicit fuel and capacity; scans, copying, traceback, codec work and cleanup also need accounting. Rust implementation choices must respect both extraction support and the runtime resource contract.

Completion and error returns report consumed work through the same slice report. The kernel reserves each grant from the remaining job allowance before dispatch; per-call fuel never resets that allowance. Include zero-fuel behavior, progress under the minimum useful grant, exhaustion when that grant is no longer affordable, and reserved cleanup work in the resource contract before implementing bounded execution.

The four result fields in spec section 11.4 remain independent: exact/heuristic quality, reconstruction check, implementation evidence and optimality evidence. Successful tests, accepted runtime traces and kernel-checked model theorems each have a useful role without being interchangeable.

The release manifest eventually binds theorem coverage to the actual packaged source, dependency configuration and target. Host I/O, digest providers, extraction tools and compiler/code generation remain explicit assumptions or separately tested boundaries.

## Reference checks on 2026 10 10

Downloader was checked at HEAD `74b4d93b4a8bec39290a0ad5d57760f84c021614` with existing uncommitted host/kernel/facade changes. The following scoped commands passed:

```text
cargo test -p dl-core --quiet
  80 tests passed across five integration-test groups; 0 failed

lake env lean DlAudit.lean
  #audit_modules: all 26 modules under Dl/ are imported
  #audit_axioms: 5297 declarations use only [propext, Classical.choice, Quot.sound]

bash tools/no-axioms.sh lean/Dl/Extracted
  exit 0
```

The tool binaries reported Aeneas `d119a474`, Charon `0.1.281` at the revision above, Lean `4.31.0` and runtime Rust `1.88.0`. These checks establish the scoped baseline; they do not constitute fresh extraction or full repository CI. The older Phase 5c handover is superseded in parts by later code and commit history.

## Sources for the approach

- [Downloader verification architecture and pipeline](/Users/dmytro/github/downloader/docs/superpowers/specs/2026-10-09-foundation-http-design.md)
- [Downloader extraction spike and theorem review](/Users/dmytro/github/downloader/docs/spikes/2026-10-aeneas-spike.md)
- [Current allocator refinement](/Users/dmytro/github/downloader/lean/Dl/Refines/Alloc.lean)
- [maked model and Rust boundary](/Users/dmytro/github/maked/README.md)
- [DEFLATE bridge decision](/Users/dmytro/github/deflated/docs/adr/0003-rust-lean-bridge.md)
- [DEFLATE verification boundary](/Users/dmytro/github/deflated/docs/verification-boundary.md)
- [Barvinca operating process](/Users/dmytro/github/barvinca/AGENTS.md)
- [Grasida gate and claim discipline](/Users/dmytro/github/onepass/AGENTS.md)
- [Aeneas official documentation](https://github.com/AeneasVerif/aeneas): Rust through Charon/LLBC to Lean, matching Lean dependencies, supported safe Rust and explicit external models. Repository-specific coding restrictions above come from the pinned Downloader experiments.
