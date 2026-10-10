# Verified Diff/Patch
## Engineering Specification: QNX-Inspired Microkernel Architecture, Lean 4, and Rust

**Document version:** 0.1.1-draft

**Date:** 2026-10-10  
**Status:** Proposed implementation specification; not a claim that the software or proofs already exist  
**Working project name:** `vdiff` (package and command names are illustrative, not reserved)  
**Primary deliverables:** Reusable Rust libraries, a native CLI, a reusable Lean 4 proof package, and reproducible verification evidence

---

## 1. Objective and scope

Build a small, high-performance diff/patch system whose computational contracts are specified in Lean 4 and whose production implementation is written in Rust. The system must compute edit scripts, serialize patches, validate them, and reconstruct a target byte sequence from an explicitly identified source.

The architecture is an **application-level microkernel**, inspired by QNX's separation of a small kernel from services and its request/reply message-passing model. It is not a new operating system, a QNX implementation, a QNX ABI clone, or a claim of hard real-time behavior. QNX's message-passing and synchronization documentation provides the architectural reference, not a compatibility requirement. [R1, R2]

The product has three distinct goals:

1. **Correctness:** A successful, valid patch application reconstructs exactly the specified target.
2. **Defined optimality:** Exact diff minimizes inserted and deleted symbols under a named cost model.
3. **Measured efficiency:** Reduce execution time, memory, allocation, and I/O costs without silently weakening the first two guarantees.

A shortest edit script is not necessarily the smallest serialized patch, the most readable diff, or the fastest possible computation. Each objective must be identified separately.

### 1.1 Normative language

`MUST`, `MUST NOT`, `SHOULD`, and `MAY` express requirements within this specification. Proposed APIs, commands, and theorem names are implementation targets, not currently available interfaces.

### 1.2 Initial product boundary

The first complete release MUST support byte-exact diff and native patch application, an in-process library/CLI profile, bounded resources, a deterministic scalar engine, a checked parser/applier, and implementation-linked proof evidence for its advertised verified functions.

Lossless line diff and unified-diff rendering are the next release gate. Process isolation follows the same contracts but is a separate delivery milestone. These capabilities MUST NOT block delivery of the byte-level core.

Out of scope for the initial release: directory trees, Git object storage, three-way merge, fuzzy application, whitespace-insensitive patch semantics, distributed services, a daemon requirement, automatic plugin discovery, compressed patches, a new package registry, a GUI, and hard real-time certification.

## 2. Non-negotiable design rules

**A tiny core, not tiny functionality.** Routing, authority checks, job lifecycle, resource accounting, and deterministic transitions belong in the microkernel. Diff algorithms, formatters, filesystem operations, and cryptographic providers do not.

**No implicit authority.** Services receive explicit capabilities. Algorithm code does not discover paths, open files, read environment variables, access the network, or choose a commit destination.

**Policy is explicit data.** Tokenization, algorithm selection, tie-breaking, resource limits, output format, and required evidence are versioned request fields. There is no hidden fallback from exact to heuristic results.

**Proofs follow the implementation.** A Lean model of an algorithm is insufficient to advertise a separately written Rust function as verified. The release MUST identify the correspondence proof for the actual covered source/configuration.

**Proofs are reusable dependencies.** Consumers can use the Rust package without installing Lean. Formal consumers can import the specification and theorems without reconstructing their proofs. Proof sources and evidence are distributed separately from the runtime binary.

**No architectural tax in the inner loop.** Messages carry jobs, bounded work requests, immutable buffer references, and result batches—not individual character comparisons or patch bytes.

## 3. Domain model and exactness

### 3.1 Symbols and byte preservation

Let `A` and `B` be finite sequences over an alphabet `Sigma`, with lengths `n` and `m`.

The required symbolization policies are:

| Policy | Symbol | Equality | Reconstruction requirement |
|---|---|---|---|
| `bytes-v1` | One byte | Byte equality | Identity mapping |
| `lines-lf-preserve-v1` | A nonempty byte span ending in LF, or the final nonempty remainder | Exact byte-span equality | Concatenation reproduces every original byte |
| Future token policies | Explicitly defined tokens | Named exact equivalence | Separate losslessness and correspondence proofs |

Line policy examples:

```text
b""        -> []
b"a\n"     -> [b"a\n"]
b"a\r\n"   -> [b"a\r\n"]
b"a\nb"    -> [b"a\n", b"b"]
b"\n\n"    -> [b"\n", b"\n"]
```

There is no implicit UTF-8 decoding, newline conversion, Unicode normalization, case folding, or whitespace removal. Invalid UTF-8 and NUL bytes remain valid byte inputs.

Token interning is an optional acceleration. Its required invariant is `id(x) = id(y) iff x = y`. Hash matches alone MUST NOT establish equality. Collision resolution compares original bytes, and token-ID assignment must not depend on randomized map iteration. Until this correspondence is proved, a line-mode optimality claim must explicitly identify the unproved symbolization boundary.

### 3.2 Semantic edit language

The abstract edit language contains:

```text
Keep(count)       -- copy the next count source symbols
Delete(count)     -- consume the next count source symbols without output
Insert(symbols)   -- emit the supplied symbols without consuming source
```

All operations must be nonempty. A complete valid script consumes all source symbols. A replacement is a deletion plus an insertion; there is no unit-cost substitution or move operation.

Define:

```text
cost(Keep(k))    = 0
cost(Delete(k))  = k
cost(Insert(xs)) = length(xs)
cost(script)    = sum of operation costs
```

Cost counts symbols, not operation records or serialized bytes. A line-mode result is minimum-cost over lines, not necessarily over bytes.

### 3.3 Required semantic contracts

Separate the total mathematical solver from a bounded runtime invocation. Let `diff_spec(A, B)` return a semantic script for finite sequences, and let `apply_spec` implement section 3.2. The mathematical contracts are:

```text
apply_spec(A, diff_spec(A, B)) = Ok(B)

apply_spec(A, Q) = Ok(B)
    implies cost(diff_spec(A, B)) <= cost(Q)
```

For a bounded runtime invocation, completing with semantic script `S` MUST imply `apply_spec(A, S) = Ok(B)` and `cost(S) <= cost(Q)` for every semantic script `Q` reconstructing `B` from `A`. Competitors `Q` are not restricted to the runtime's operation, workspace or encoding limits. Reconstruction and optimality permit different minimum-cost scripts under different pinned policies.

Cancellation, resource exhaustion and faults return the named failure instead of a completed script. Each verified engine MUST also have a success/termination theorem: for inputs satisfying its explicit representation preconditions, sufficient documented capacities and total fuel, and no cancellation or external failure, execution completes successfully. Merely proving properties conditional on success would allow an implementation that always returns an error.

The reference edit distance satisfies:

```text
D(A, B) = n + m - 2 * LCS_length(A, B)
```

The relationship between longest common subsequences, shortest insertion/deletion scripts, and edit-graph paths is the mathematical basis described by Myers. [R3]

### 3.4 Three representations, not one overloaded type

The implementation MUST distinguish:

- **Semantic script:** The mathematical sequence of symbol operations.
- **Diff plan:** Checked source/target spans referring to immutable snapshots. Insert spans refer to `B`; equal spans are checked against both inputs.
- **Patch program:** Self-contained byte operations containing literal inserted bytes and lengths for retained/deleted bytes.

Lowering a plan to a patch requires a theorem that preserves reconstruction. A line-level cost claim remains associated with its symbolization policy; it MUST NOT be reinterpreted as a byte-level cost claim after lowering.

### 3.5 Canonicalization and reproducibility

Canonicalization removes no semantic information: merge adjacent operations of the same kind and reject zero-length operations. It must preserve reconstruction and edit cost and be idempotent.

Canonical encoding means one byte representation for the same normalized `PatchDocument`, including its header declarations and digest fields (section 8.3). The same operation program may have different source/target identities and therefore different documents. Canonical encoding does **not** mean that every minimum-cost algorithm produces the same script.

Reproducible diff output is required for identical inputs, algorithm ID, tie-policy version, symbolization policy, and semantic options. Changing the selected exact algorithm may change the script while preserving optimality. Release metadata and golden tests MUST make that distinction visible.

## 4. Architecture

### 4.1 Logical decomposition

```text
                    CLI / Rust API / future WASM or C API
                                     |
                         Host + workflow coordinator
                                     |
            +---------------- Application microkernel ----------------+
            | Typed endpoints | Capability table | Job state machine  |
            | Budget ledger   | Request/reply IDs | Cancellation      |
            +---------------------------------------------------------+
                |               |                 |              |
          Input service    Diff services    Validation/patch    Output service
          and tokenizer    reference/exact     services          and formatters
                |               |                 |              |
          immutable A/B     candidate plan    validated result   staged artifact
                                     |
                         Native transactional I/O adapter
```

The workflow coordinator owns the operation graph. The microkernel enforces legal transitions and authority but MUST NOT contain algorithm selection heuristics, hunk layout, filesystem policy, or patch-format parsing.

### 4.2 Kernel responsibilities

The kernel is a pure deterministic transition system:

```text
step(state, event) -> (next_state, bounded_effects)
```

It owns endpoint registration from a static table, request identity, capability validation, job state, bounded queues, resource reservations, completion tokens, and cancellation state. Events supply all external observations, including time and I/O completion.

The kernel MUST NOT call the operating system. The host interprets its effects and returns typed events. Kernel transitions MUST be allocation-free after initialization within a configured capacity.

The initial review budget is at most approximately 2,000 handwritten Rust lines for kernel logic, excluding contracts, tests, generated extraction, and proofs. This is a design review trigger, not a reason to hide logic in macros or omit checks.

### 4.3 Services and authority

| Service | Responsibility | Permitted authority |
|---|---|---|
| Input/snapshot | Acquire stable input bytes and report their identities | Explicit read handles; private snapshot storage |
| Tokenizer | Produce lossless symbol spans or IDs | Read-only input snapshots; bounded workspace |
| Diff engine | Produce a candidate edit plan | Read-only symbols; bounded workspace; result sink |
| Plan checker | Validate spans, equalities, coverage, and target reconstruction | Read-only inputs and candidate plan |
| Patch codec/applier | Parse, serialize, and execute byte patch operations | Input bytes; bounded staging sink; no final-path authority |
| Formatter | Render unified or machine-readable output | Validated plan and read-only snapshots |
| Transactional output | Stage, seal, and publish an authorized artifact | Destination capability and single-use commit authorization |
| Evidence adapter | Report actual supported guarantees | Read-only release manifest and operation metadata |

Algorithms and formatters are replaceable services. The parser, applier, checker, authority enforcement, and commit adapter remain part of the relevant trusted computing base even when located outside the microkernel.

### 4.4 Deployment profiles

**Embedded profile — required first.** Services are statically linked Rust modules/crates behind typed interfaces. Data references can be ordinary checked immutable slices. Calls may be inlined or batched. This provides architectural separation, not isolation from arbitrary malicious native code or process-wide faults. Third-party executable plugins are not admitted in this profile.

**Isolated profile — subsequent milestone.** Untrusted or experimental engines run in restricted worker processes. The parent retains validation and all commit authority. Workers receive only required immutable data, bounded output channels, and resource limits. OS-enforced restrictions on filesystem, networking, handle inheritance, and memory must be implemented and tested before claiming containment. A process boundary without those restrictions is not a sandbox.

**WASM profile — later.** The byte core operates on caller-provided memory. Filesystem operations and persistence are explicit host imports. WASM support is not a requirement to create a browser UI.

These profiles MUST use the same semantic contracts. They MUST NOT require a network connection or a resident daemon.

## 5. Message protocol, capabilities, and scheduling

### 5.1 Envelope and transport

Conceptual message fields:

```text
protocol_version, job_id, request_id, endpoint_id, service_generation,
capability_handles, budget_reservation, message_kind, payload
```

Messages include `StartDiff`, `RunSlice`, `CandidateReady`, `CheckPlan`, `ParsePatch`, `ApplySlice`, `SealOutput`, `Commit`, `Cancel`, `Reply`, and `Fault`.

An in-process enum representation is not a wire ABI. Process transports require an explicitly versioned, bounded encoding. Raw Rust layouts, pointers, references, and unchecked enum discriminants MUST NOT cross process boundaries.

Request/reply semantics borrow QNX's explicit communication model. This project uses an event-driven host rather than assuming QNX scheduling or synchronization guarantees. [R1, R2]

### 5.2 Capability model

A capability grants a named right over a specific resource and job. Relevant rights are `ReadSnapshot`, `UseWorkspace`, `SubmitCandidate`, `WriteStaging`, `SealStaging`, and `CommitDestination`.

The kernel validates the sending endpoint and capability-table entry; a numeric handle in an incoming message is not proof of authority. Generational handles prevent reuse after revocation. Rights may be narrowed, never implicitly expanded.

Job, request, generation and single-use authorization counters MUST use checked advancement. Exhaustion returns a typed failure or retires the exhausted slot; counters MUST NOT wrap and make a stale identity valid again.

Only the trusted coordinator may request commit. The kernel permits it only after validation and output sealing, bound to the same job, exact staging object, source identity, destination authorization, and service generation. Restart invalidates old worker responses and completion tokens. Candidate plans from workers must be copied into verifier-owned storage or protected by a tested immutable-sealing mechanism before validation; a read-only mapping is insufficient if a worker retains a writable alias. The exact immutable candidate that was checked must be the one subsequently encoded or applied.

### 5.3 Bounded scheduling

The verified computation is sequential. Each `RunSlice` executes a bounded number of defined work units and returns `Yield`, `Complete`, or a typed failure. Scans, initialization, traceback, serialization, and cleanup need budget accounting—not just the Myers outer loop.

Per-call fuel is distinct from the cumulative job limit. Each dispatch reserves a grant no greater than the remaining computation allowance, excluding reserved cleanup work. Every normal slice return, including completion and typed failure, MUST report `work_used <= grant <= requested_fuel`; the job ledger charges that amount and releases any unused reservation before processing the outcome. Repeated calls cannot replenish the job allowance. The work model MUST name its atomic units and the cost of bounded block operations. Call/transport overhead is measured separately and MUST NOT be used to hide an unbounded computational scan.

Zero fuel permits a no-progress yield or a previously determined terminal outcome. For nonterminal computation, the contract MUST specify a minimum useful positive grant and prove progress under that grant; it must not repeatedly yield forever while a pending operation needs more fuel than any allowed slice. If the remaining cumulative allowance cannot fund progress, return fuel exhaustion instead of an indefinite yield. Cleanup that requires charged work reserves capacity and fuel at admission, so it remains possible after computation exhausts its usable allowance.

The initial scheduler supports one active job; the protocol permits bounded multi-job scheduling later. Multi-job scheduling uses explicit priority and FIFO order within a priority, without claiming starvation freedom unless its assumptions and proof are supplied.

Services MUST NOT form synchronous wait cycles. Dependencies are coordinated centrally; completion events drive subsequent requests. Bulk bytes use immutable buffer handles or bounded blocks, never one message per symbol.

Required slicing theorem:

```text
For the same immutable inputs, options and external observations, executions with
sufficient capacities and cumulative fuel, no cancellation/fault, and finite slice
partitions satisfying the minimum useful grant complete with the same semantic result.
```

A work-unit bound is not a wall-clock deadline. Native host scheduling, page faults, allocation, and I/O are outside that bound. An isolated-profile watchdog may terminate a worker; the embedded profile provides cooperative cancellation only. Native QNX priority integration and any worst-case execution-time analysis are separate future work.

## 6. Job lifecycle and failure semantics

### 6.1 Lifecycle

```text
Created -> InputsReady -> Computing -> CandidateReady -> PlanValidated
        -> Staging -> Validated -> Sealed -> CommitRequested -> Committed
```

`PlanValidated` validates the immutable diff plan. `Validated` confirms completion and all checks required for the produced artifact; it binds the exact staging object and result metadata. Validation of a plan alone cannot authorize publication of a subsequently failed encoding.

Streaming patch application follows `Created -> InputsReady -> HeaderAccepted -> Applying -> Validated -> Sealed -> CommitRequested -> Committed`. `Applying` may write private staging while payload structure and source/target/payload digests are still being checked. `HeaderAccepted` is tentative admission, not successful parsing of the whole document. A materialized parse may finish fully before application, but still requires source/output validation before sealing. Read-only operations finish as `Completed` after their required validation instead of committing.

Before `CommitRequested`, jobs may enter `Cancelled`, `BudgetExceeded`, or `Failed`. The transition to `CommitRequested` consumes the single-use authorization and is the cancellation cutoff: cancellation accepted first prevents that transition; cancellation observed afterward cannot promise that publication was prevented. The host must resolve the in-flight publish or report `CommitOutcomeUnknown`. A completed publish whose durability step fails produces `CommittedDurabilityUnknown`. These states MUST NOT be reported as guaranteed rollback, and duplicate commit events cannot issue a second publish effect.

### 6.2 Required invariants

No output is committed before successful validation and sealing. No service can commit to a destination it was not granted. Cancelled or failed computation cannot authorize a later commit. Revoked or stale-generation replies cannot advance a job. Staging resources are never simultaneously writable by an engine and accepted as sealed by the output service.

Automatic retries are limited to pure computation using identical immutable inputs and pinned options. Commit is not retried blindly after an ambiguous failure. Recovery first resolves the transaction identity and destination state.

### 6.3 Error model

Errors MUST be typed and machine-readable. Required categories include malformed patch, unsupported version, unsupported policy, invalid range, integer overflow, source mismatch, target mismatch, input instability, workspace exhaustion, fuel exhaustion, output limit, cancellation, I/O failure, stale capability, worker fault, unsupported atomic mode, and ambiguous commit outcome.

Untrusted input MUST NOT trigger an intentional panic. Unexpected process aborts or allocator failures belong to the host-failure model; returning a typed error is not promised after an unrecoverable process termination.

## 7. Algorithm strategy

### 7.1 Reference solver

Implement a simple dynamic-programming insertion/deletion solver over bytes. Its suffix-distance recurrence is the executable oracle for small inputs and the basis for initial semantic proofs.

For deterministic traceback: keep equal symbols when that transition is optimal; otherwise choose the lower-cost delete/insert successor; prefer deletion on equal cost. Pin this as `dp-delete-first-v1`.

The reference solver may use quadratic table memory, but MUST enforce a configurable cell limit before allocation. It is a development oracle and bounded-input fallback, not the large-file engine.

### 7.2 Exact production solver

Implement Myers' shortest-edit-script algorithm without heuristic early termination. First deliver a trace-based version; then a separately verified linear-space reconstruction variant. Myers' paper establishes the output-sensitive approach and a linear-space refinement. [R3]

Required implementation invariants include frontier reachability, diagonal/parity validity, maximal equal-symbol extension, safe indexing, progress, and correct reconstruction. Reaching the target on the first complete edit layer establishes minimum edit cost only after the corresponding invariant is proved.

For the trace variant, visit diagonals in ascending order. With `x` as source consumption and `y` as target consumption, compare the reachable delete successor `V[k-1] + 1` with insert successor `V[k+1]`; choose the larger reachable `x`, preferring deletion on ties. Treat invalid predecessors as unreachable, not as unchecked sentinels. Use maximal equal-symbol extension and identical choices in traceback. Pin the policy as `myers-trace-delete-first-v1`.

The linear-space variant MUST specify forward/reverse ordering, overlap selection, empty-middle-snake handling, base cases, and recursion-to-work-stack order in a dedicated algorithm document before activation. It receives a distinct policy ID; matching the trace variant's exact script is not assumed.

### 7.3 Complexity targets

Let `N = n + m`, and let `D` be minimum edit cost.

| Component | Target | Accounting boundary |
|---|---|---|
| Reference DP | `O((n+1)(m+1))` table work and memory | Bounded small-input oracle |
| Myers exact | `O(N * (D+1))` symbol-level work | Includes the equal-input case; tokenization is additional |
| Trace storage | `O(N + D^2)` | Requires compact per-layer frontier storage, not full-width snapshots |
| Linear-space reconstruction | `O(N)` auxiliary storage | Excludes input snapshots, token indexes, and returned output |
| Byte plan checking | `O(source_bytes + target_bytes + operation_count)` | Full equality/coverage validation |
| Native patch application | Linear in bytes read/written and operation count | Includes source-integrity scan when enabled |

These are implementation targets to prove under an explicit cost semantics, not measured performance claims. Line equality may inspect multiple bytes; constant-time token equality requires a separately accounted interning/index construction. Output storage and snapshot storage MUST be included in reported total memory.

### 7.4 Safe optimizations

Start with preallocated workspace, operation coalescing, bounded block comparison, and reuse of scratch arrays. Common-prefix/suffix trimming may be added under the same proof and policy requirements. Every optimization enabled in a verified profile needs a preservation/refinement theorem or an explicitly stated boundary.

Preserving minimum cost and reconstruction does not necessarily preserve a named traceback policy. An optimization enabled under an existing algorithm/policy ID MUST preserve its normalized script; otherwise it receives a distinct policy ID and golden fixtures. For example, `dp-delete-first-v1` produces `Delete 1; Keep 1; Insert "b"` for `ab -> bb`, while fixing the common suffix first produces `Delete 1; Insert "b"; Keep 1`. Both have cost two. Suffix trimming therefore cannot be enabled for that policy on the strength of an optimality theorem alone.

Global minimum-cost claims MUST NOT survive arbitrary fixed-size chunking, unproved anchors, line-then-byte refinement, or parallel partitioning by assumption. Exact partitioning requires a decomposition theorem. Heuristic/histogram/patience engines may be added only under a distinct `quality=heuristic` policy.

SIMD is a later adapter, disabled in the verified-scalar profile. A scalar fallback does not prove a dispatched SIMD path. Verify the actual optimized code with an appropriate method or identify it as unproved in the evidence matrix.

### 7.5 Budget exhaustion and certificates

Exact mode returns `BudgetExceeded` when its resource contract cannot be met. It does not return a heuristic patch disguised as an exact result. A partial frontier may be retained for resumable in-memory computation, but it is not a patch.

The plan checker establishes reconstruction, not minimum cost. An edit script is an upper-bound witness; it does not establish a matching lower bound. Arbitrary external engines require an independently checked optimality certificate or a verified recomputation before their results receive an optimality claim. No universally cheap optimality certificate is assumed or required in version 1.

## 8. Native patch format: VDP1

VDP1 is a proposed project-local format, not an existing standard. It is deliberately simple and uncompressed. It contains no paths, permissions, commands, external references, or executable metadata.

### 8.1 Fixed header

All multibyte integers are unsigned little-endian. The header is exactly 144 bytes.

| Offset | Size | Field | Version 1 rule |
|---:|---:|---|---|
| 0 | 8 | Magic | Bytes `56 44 50 41 54 43 48 00` (`VDPATCH` plus NUL) |
| 8 | 2 | Version | `1` |
| 10 | 2 | Flags | `0`; reject unknown flags |
| 12 | 1 | Digest algorithm | `1`, defined by this format as SHA-256 |
| 13 | 3 | Reserved | All zero |
| 16 | 8 | Source length | Raw byte length |
| 24 | 8 | Target length | Raw byte length |
| 32 | 8 | Operation count | Number of encoded operations |
| 40 | 8 | Payload length | Exact number of following payload bytes |
| 48 | 32 | Source digest | Digest of complete raw source bytes |
| 80 | 32 | Target digest | Digest of complete raw target bytes |
| 112 | 32 | Payload digest | Digest of complete encoded payload |

The digest provider is replaceable behind an explicit interface, but VDP1's algorithm identifier is fixed. A provider's correctness is a separate verification/assumption entry. Content digests provide integrity checks, not sender authentication.

### 8.2 Payload

Each operation starts with a one-byte opcode followed by a `u64` length:

```text
0x00 KEEP n       -- copy the next n source bytes
0x01 DROP n       -- consume the next n source bytes
0x02 ADD  n data  -- append exactly n literal bytes
```

`n` MUST be positive. Adjacent operations with the same opcode are noncanonical and rejected. Unknown opcodes are rejected. The declared operation count and payload length must match exactly, and there must be no trailing bytes.

A complete program MUST satisfy:

```text
sum(KEEP lengths) + sum(DROP lengths) = source_length
sum(KEEP lengths) + sum(ADD lengths)  = target_length
encoded_file_length                 = 144 + payload_length
```

All arithmetic is checked before use. Conversion from `u64` to platform indexing types must succeed explicitly. Header lengths are declarations to validate against local limits, not permission to allocate.

The identity patch for nonempty data is one `KEEP`; empty-to-empty is zero operations. Example `ABC -> AXC`: `KEEP 1; DROP 1; ADD 1 "X"; KEEP 1`, with four operations and 37 payload bytes.

### 8.3 Parsing and encoding contracts

A `PatchDocument` contains the header declarations and the normalized operation program. Its source/target digest fields are data until checked against actual source/output bytes. Required properties are total parsing into `Ok` or a typed error within declared limits, semantic preservation, and round trips:

```text
strict_parse(encode(P)) = Ok(P)                  for a valid normalized PatchDocument
encode(P) = bytes                               when strict_parse(bytes) = Ok(P)
apply_spec_bytes(A, lower(valid_diff_plan(A, B))) = Ok(B)
```

Round trips assume sufficient caller limits and a valid canonical payload digest. Validity includes representability of all encoded fields and aggregate lengths. `apply_spec_bytes` is the mathematical byte-program evaluator; bounded runtime application has the success/failure obligations of sections 3.3 and 10.5. The strict parser validates structure, declared lengths, payload digest, opcode/range arithmetic, and full consumption. It cannot validate source or target digests from patch bytes alone; those checks belong to application against the supplied source and produced output. Structural parsing and digest evaluation must be separate functions so their proof assumptions remain visible.

Patch bytes carry no trusted claim of minimum cost. Symbolization, algorithm ID, proof identity, and cost reports belong in a detached result/evidence record. A report supplied by an untrusted author cannot make a patch verified by assertion.

### 8.4 Streaming behavior

Application can consume source and patch sequentially because source operations are monotone. The implementation MUST also read deleted source bytes when checking the complete source digest.

Output is streamed into private staging storage, not directly into an overwrite target. A digest failure discovered at the end invalidates staging and prevents commit. Memory use must be bounded by explicit buffers and parser state rather than target size; staging disk usage is bounded separately.

The owning `PatchDocument` in section 8.3 is the semantic/optional materialized representation. The required streaming parser MUST NOT collect all operations or an entire ADD literal before execution. It maintains bounded state, exposes literal chunks, and retains only the counters and previous opcode needed for global structure checks. Operation and literal boundaries may cross any input-buffer boundary. A truncated header, length or literal, a length/count mismatch, or trailing data invalidates the stream.

Incremental structural parsing refines parsing of the concatenated observed bytes, independent of chunk partitioning. Full parse success is available only after exact payload consumption, end-of-input and the required digest checks. A two-pass adapter MUST read the same immutable patch snapshot both times; the one-pass adapter validates the exact byte stream it executes.

Patch generation may require patch-payload spooling before the header is finalized. This storage and pass count must be included in resource estimates and benchmarks.

## 9. Filesystem safety and transaction boundary

### 9.1 Input identity

All semantic functions operate on immutable byte values. A file descriptor alone does not guarantee immutable file content. The native host must use private completed snapshots, a documented filesystem snapshot facility, or an explicit exclusivity contract.

Copying a concurrently modified file may capture a mixed-time byte stream. The application may define that completed capture as its input value, but MUST NOT advertise it as a coherent point-in-time filesystem snapshot. A caller requiring coherent acquisition must select a host mechanism that provides it or receive an unsupported-mode error.

Digest equality is never introduced into Lean as an unconditional axiom that two arbitrary byte strings are equal. Core theorems assume the actual specified input bytes; digest-based file identification adds a documented cryptographic/provider assumption.

### 9.2 Output protocol

For native file output:

1. Resolve and authorize the destination outside the patch language.
2. Create a private staging object on the appropriate destination filesystem.
3. Apply/encode into staging under byte and disk quotas.
4. Verify complete structure, lengths, source identity, and target digest; close writer authority.
5. Perform the requested durability actions and atomically publish using a supported host primitive.
6. Record whether publication and durability are confirmed, failed, or ambiguous.

The default creates a new destination and refuses overwrite. An atomic no-clobber primitive is required for the corresponding guarantee; a check-then-rename sequence is insufficient. Unsupported host/filesystem combinations must fail the requested atomic mode rather than emulate it with weaker semantics.

The first release MUST NOT modify the source file in place. Explicit replacement is a later feature with a separate authorization and conflict contract. Preventing lost updates against concurrent writers requires supported coordination; a pre-rename timestamp check is not an atomic compare-and-swap.

Rust's portable `rename` API documents platform-dependent behavior and cross-filesystem restrictions. The host adapter therefore needs platform-specific validation rather than assuming one portable call supplies all transaction guarantees. [R6]

### 9.3 Security and failure boundaries

The host must defend against symlink/reparse-point redirection, destination aliasing, unexpected file types, and capability-handle reuse using appropriate platform APIs. Do not silently preserve elevated mode bits, ownership, or other metadata from an untrusted source.

Pre-publication failure leaves the existing destination untouched. Post-publication durability failure may leave the new complete file visible without confirmed persistence; report this explicitly. OS and filesystem crash behavior remains an adapter assumption unless separately verified.

`stdout` is not transactional: validated staging may be copied to it, but downstream partial delivery cannot be rolled back. The CLI MUST disclose this profile and must never describe stdout output as an atomic file replacement.

## 10. Lean 4 verification architecture

### 10.1 Module structure

```text
VerifiedDiff/
  Spec/Sequence.lean
  Spec/Edit.lean
  Spec/Cost.lean
  Spec/Tokenization.lean
  Spec/Patch.lean
  Reference/Distance.lean
  Reference/Diff.lean
  Algorithms/MyersFrontier.lean
  Algorithms/MyersTrace.lean
  Algorithms/MyersLinear.lean
  Proofs/Apply.lean
  Proofs/Correctness.lean
  Proofs/Optimality.lean
  Proofs/Normalization.lean
  Proofs/Codec.lean
  Proofs/Slicing.lean
  Proofs/Resources.lean
  Kernel/Capabilities.lean
  Kernel/Lifecycle.lean
  Generated/                 -- extracted Rust models; never hand-edited
  Refinement/                -- actual implementation-to-spec correspondence
  Public.lean                -- stable consumer-facing theorem API
```

### 10.2 Required proof inventory

| Identifier | Obligation | Release role |
|---|---|---|
| `P-01` | Well-formed scripts apply deterministically and consume source exactly | Core |
| `P-02` | Reference diff reconstructs its target and terminates | Reference gate |
| `P-03` | Reference result has minimum insertion/deletion cost | Reference gate |
| `P-04` | Myers frontier and traceback reconstruct a target with minimum cost | Exact engine gate |
| `P-05` | Normalization preserves meaning/cost and is idempotent | Codec gate |
| `P-06` | Parser/encoder contracts, rejection safety and incremental chunk equivalence | Native format gate |
| `P-07` | Symbolization is lossless and preserves/refines equality | Line-mode gate |
| `P-08` | Plan-to-byte-patch lowering preserves reconstruction | Diff/patch composition gate |
| `P-09` | Kernel lifecycle/capability invariants survive every transition | Kernel gate |
| `P-10` | Bounded execution, progress/slicing equivalence, and cumulative resource counters | Bounded-mode gate |
| `P-11` | Extracted Rust functions refine the named Lean contracts | Verified implementation gate |
| `P-12` | Linear-space algorithm correctness and actual workspace bound | Optimized engine gate |

Every entry has `planned`, `in_progress`, `proved`, or `blocked` status and actual theorem identifiers. A release MUST NOT advertise a planned theorem as a guarantee. Some proofs may be conditional on explicit input or host assumptions; these must be recorded as theorem hypotheses, not hidden global axioms.

### 10.3 Rust correspondence workflow

Use Charon plus Aeneas as the first implementation-to-Lean route. Their documented pipeline translates Rust through LLBC into a functional model; Aeneas currently targets a subset of safe Rust and identifies limitations around unsupported constructs, unsafe code, and concurrency. Therefore compatibility must be established by a small pinned-toolchain experiment before building the whole engine. [R4]

The required cycle is:

```text
Lean semantic contract
    -> extraction-friendly Rust implementation
    -> pinned Charon/Aeneas extraction
    -> generated Lean model
    -> refinement, safety, termination, and property proofs
    -> release evidence for the exact covered source/configuration
```

Generated code MUST NOT be manually altered to make a proof pass. Changes belong in Rust, the extraction configuration, or explicit external models. Every handwritten external model must have a documented justification or remain a declared trust assumption.

Tests and differential execution support development but do not replace a refinement proof. Extraction failure is a design issue to resolve or a reason to narrow the advertised guarantee, not permission to relabel a handwritten approximation as the extracted implementation.

### 10.4 Trusted computing base and honest claims

The proof report must distinguish the Lean kernel, admitted logical axioms, extraction/model assumptions, standard-library models, Rust compiler/code generation, cryptographic provider, unsafe platform code, OS/filesystem, and hardware.

A source-level refinement proof does not automatically verify the generated machine code. Binary hashes and reproducible builds bind artifacts to a build process; they do not eliminate compiler assumptions.

CI must inspect transitive axiom dependencies of public theorems, reject `sorryAx`, reject unapproved custom axioms, and disallow proof-checking bypasses. The initial logical-axiom allowlist is `propext`, `Classical.choice`, and `Quot.sound`; a theorem may use any subset, and additions require explicit review. Native-evaluation or compiler-trust dependencies must be absent from the strict profile or explicitly declared. The pinned Lean validation workflow should include fresh proof rechecking where supported; Lean's documentation explains the distinction between successful elaboration, axiom inspection, and independent rechecking. [R5]

A theorem-statement review is mandatory: a valid proof of an accidentally weakened or irrelevant proposition does not satisfy this specification.

### 10.5 Required refinement obligations

For each covered entry point, define the abstraction from Rust values and state to the handwritten Lean contract. Representation preconditions MUST be enforced by checked construction or named API preconditions; they cannot silently assume away adversarial inputs accepted by the API.

The correspondence proof MUST cover successful values and state changes, typed error behavior, and termination. In the extracted model, a normal Rust `Err` return is distinct from a panic, arithmetic/indexing failure or divergence. A proof of well-formed inputs alone does not establish parser or applier rejection safety on malformed input.

Required success theorems state that valid inputs with sufficient capacities and fuel produce the specified successful output. Required rejection theorems state that the invalid cases covered by the contract return the specified error category. For inputs with multiple defects, the contract MUST define either an error precedence or the allowed set of errors; differential tests must use that rule.

Theorem-statement review MUST check that success preconditions are satisfiable and admit the documented valid cases, including nonempty edits. Include checked witnesses for representative cases; an impossible precondition or a validity predicate that excludes every useful input cannot establish the advertised contract.

For mutable buffers, postconditions MUST cover the written prefix, reported length/cursors and the untouched region. Failure may leave explicitly invalid partial output as in section 11.3; it MUST NOT yield a completion or sealing authorization. State preservation on error is promised only where specified and proved.

The proof map MUST cover every advertised entry point and its computational dependencies, identifying any external models or uncovered wrappers. Axiom inspection cannot establish that a handwritten external model matches its Rust dependency; that correspondence remains an explicit proof or trust assumption.

Production and extraction configurations MUST select the same covered computational code, or supply a separate correspondence argument for each difference. Record the effective target, pointer width, features, conditional compilation, dependency revisions and arithmetic configuration for both builds. Sharing a source commit while extracting a different feature branch or a different `usize` model is insufficient. Different compiler versions remain explicit compiler/model assumptions even when covered source selection agrees.

## 11. Rust organization and API

### 11.1 Workspace

Use logical boundaries first; avoid creating a general-purpose microkernel framework before a second utility needs it.

```text
Cargo.toml
Cargo.lock
rust-toolchain.toml
lean-toolchain
lakefile.toml
lake-manifest.json
crates/
  vdiff-contracts/    -- types, IR, policy IDs, errors, evidence schema
  vdiff-kernel/       -- pure lifecycle, routing, capability/budget tables
  vdiff-engine/       -- scalar reference and exact algorithms
  vdiff-check/        -- plan checking, byte patch semantics, strict codec
  vdiff-services/     -- tokenization, workflow coordination, rendering
  vdiff-host/         -- native snapshots, staging, transport, host effects
  vdiff-cli/          -- command-line adapter
formal/VerifiedDiff/
verification/        -- manifest schema, theorem map, proof/extraction reports
spec/                -- VDP1, IPC, policy and algorithm documents
conformance/         -- small fixtures and canonical format vectors
fuzz/
benches/
xtask/               -- reproducible project-specific automation
```

Dependencies point inward to contracts. The kernel MUST NOT depend on the engine, CLI, filesystem adapter, or formatter. Formal files may be configured under `formal/` while the Lake package and manifest remain rooted in the repository.

### 11.2 Verified Rust subset

Covered computational crates use safe, sequential, extraction-friendly Rust: explicit loops, checked arithmetic, slices/arrays, bounded indices, and simple enums/structs. Keep generics and traits minimal until toolchain support is demonstrated.

No `unsafe`, inline assembly, FFI, atomics, threads, async runtimes, clocks, randomness, environment access, logging side effects, or hidden global state in the verified core. Unsafe host/transport/SIMD code is isolated and counted separately.

Kernel and pure semantic modules SHOULD support `no_std`. Algorithm interfaces use caller-provided workspace; an ergonomic allocating wrapper may exist outside that boundary. Allocation failure and capacity planning must be explicit where recovery is promised.

### 11.3 Public API contracts

The following is an API sketch, not a compilable implementation:

```rust
pub enum Quality { Exact, Heuristic }

pub struct Limits {
    pub max_source_bytes: u64,
    pub max_target_bytes: u64,
    pub max_patch_bytes: u64,
    pub max_operations: u64,
    pub max_workspace_bytes: u64,
    pub max_staging_bytes: u64,
    pub max_work_units: u64,
}

pub enum Advance<T> {
    Yield,
    Complete(T),
}

pub struct SliceReport<T> {
    pub work_used: u64,
    pub outcome: Result<Advance<T>, Error>,
}

// All referenced inputs remain immutable for the entire session.
fn start_diff(source, target, options, workspace) -> Result<DiffSession, Error>;
fn advance(session, fuel, operation_sink) -> SliceReport<DiffSummary>;
fn validate_plan(source, target, plan, limits) -> Result<ValidatedPlan, Error>;
fn encode_patch(source, target, validated_plan, staging, limits) -> Result<PatchSummary, Error>;
fn apply_patch(source, patch_reader, staging, limits) -> Result<ApplySummary, Error>;
```

`ValidatedPlan` must not be publicly constructible without validation or an equivalent verified construction path. It is bound to the immutable inputs and policy, not transferable as an authority token for unrelated data.

Partial output in a caller-provided staging sink is permitted on error; it is explicitly invalid until completion/sealing. A convenience API that promises all-or-nothing buffer output must stage internally and account for that additional memory.

The unsliced convenience calls drive the same bounded state machines and cumulative ledgers internally. `SliceReport` applies to diff, parsing/application and other charged computation; a normal error return cannot discard work already performed. Blocking host I/O has separate timeout/fault handling and is not a wall-clock guarantee derived from computational fuel.

### 11.4 Evidence and quality are separate axes

Result metadata must independently report:

```text
quality: exact | heuristic | not_applicable
reconstruction_check: bytes_compared | digest_checked | not_performed
implementation_evidence: proved | model_only | tested | unavailable
optimality_evidence: proved_solver | checked_certificate | unavailable
```

The proof and result records also identify assumptions, policy versions, engine version, operation cost, input digests, and target/configuration. A digest check is not byte comparison. Formal engine evidence does not automatically cover tokenizer, transport, formatter, or commit adapter.

## 12. CLI and interoperability

Proposed commands:

```sh
vdiff diff OLD NEW --symbols bytes --quality exact --format vdp1 -o change.vdp
vdiff diff OLD NEW --symbols lines --quality exact --format unified
vdiff apply OLD change.vdp -o NEW
vdiff check OLD change.vdp --target EXPECTED
vdiff inspect change.vdp --json
vdiff evidence --json
```

All commands accept named resource limits. `diff` must support an explicit algorithm/policy selection for reproducibility and a `--require-proof` policy that rejects unsupported evidence coverage instead of trusting a label.

For `diff --require-proof`, coverage MUST include the selected symbolization, engine correctness/optimality, plan checking/lowering, invoked codec or formatter, and relevant kernel/resource contracts for the running configuration. Evidence for one helper cannot satisfy the whole requested operation. Resolve this coverage from evidence bound to the running build; a patch author's sidecar or user-supplied assertion cannot grant proof status. Host, cryptographic and compiler assumptions remain listed. Unsupported combinations fail before publication.

`apply --dry-run` performs full validation using a bounded noncommitting sink and produces a report. It does not create or replace the requested destination. Temporary private storage may be used only as documented and within staging limits.

For `diff`, exit status `0` means equal inputs, `1` means different inputs successfully processed, and `2` means failure. For other subcommands, `0` means success and `2` means failure; structured JSON carries detailed error codes. Document signal/cancellation behavior separately.

Unified diff is a rendering adapter, not the native patch semantics. It must preserve exact source bytes in its internal plan and handle missing final newlines explicitly. When outputting an interoperable patch, use the format's literal representation rather than terminal escaping; unsafe terminal content should be refused or rendered in a separate, clearly non-applicable display mode. Initial `apply` accepts only VDP1.

Git exposes distinct minimal, Myers, patience, and histogram choices, which are useful comparison configurations rather than proof oracles. VCDIFF is a separate standardized delta format and may become a later adapter; VDP1 must not claim VCDIFF compatibility. [R7, R8]

## 13. Resource and threat model

Assume adversarial patch bytes, corrupt/truncated input, malicious declared lengths, repeated symbols, maximal edit distance, cancellation at any yield point, I/O faults, disk exhaustion, and worker crashes. In the isolated profile, also assume an engine may return arbitrary candidate plans.

The covered goal is no unauthorized commit, no acceptance of malformed patch structure, no unchecked indexing or arithmetic, no silent weakening of exactness, and bounded admitted work/storage. Protection against a compromised host kernel, malicious compiler, or hostile administrator is outside the initial model.

Every allocation and output expansion has an admission check. Queue capacity, operation count, snapshot bytes, token-index bytes, workspace, patch spool, staging disk, and work fuel are independently bounded. Headers and worker messages cannot override caller quotas.

A mandatory verified-scalar feature profile disables experimental algorithms and SIMD. Additional dependency features must not silently replace a covered implementation. Proof evidence is configuration-specific; feature combinations without evidence cannot inherit another build's verified status.

## 14. Testing and conformance

### 14.1 Semantic testing

Exhaustively test every pair of binary sequences of length at most seven, including empty sequences: 65,025 pairs. Compare exact edit cost with the DP oracle and reconstruct the target. For the DP solver itself, use a structurally independent small-input oracle, such as exhaustive subsequence enumeration for LCS length, so the test does not compare the implementation with itself. Different valid minimum-cost scripts are permitted when policy IDs differ; golden fixtures pin each named policy's own script.

Property tests must cover application correctness, normalization idempotence, parse/encode round trips, line losslessness, checked arithmetic, deterministic replay, and equivalence of bounded execution with uninterrupted execution.

Test empty inputs, identical inputs, insert/delete-only edits, all symbols equal, alternating/repeated patterns, shifted blocks, unrelated data, long lines, missing final LF, mixed line endings, invalid UTF-8, zero bytes, and representation-limit boundaries.

### 14.2 Negative and hostile inputs

Fuzz the strict parser, byte applier, plan checker, message decoder, and line tokenizer. Include malformed opcodes, every header field truncated, unsupported flags/versions, zero-length operations, duplicate adjacent operation kinds, count mismatches, overflow, trailing bytes, digest mismatch, oversized output, and forged/stale capabilities.

The checker MUST reject an engine result that is structurally valid but reconstructs the wrong target. It MUST NOT infer optimality merely because reconstruction succeeds.

### 14.3 Host fault testing

Inject failures before and after every staging/commit boundary: short reads/writes, full disk, permissions changes, source mutation, worker exit, cancellation, duplicate replies, delayed stale replies, service restart, and host restart after publication but before acknowledgement.

For each supported platform/filesystem profile, demonstrate destination behavior and distinguish precommit failure from ambiguous or nondurable postcommit outcomes. File-level crash tests are evidence for the tested adapter, not a proof of every filesystem.

### 14.4 Differential testing

Compare against pinned Git configurations and `imara-diff`, recording selected modes. `imara-diff` documents heuristic optimizations and multiple algorithms, so its default output must not be treated as a minimum-cost oracle. [R7, R9]

Use the reference DP solver as the small-input optimality oracle. Compare external tools on reconstruction, cost, and performance under aligned semantics, not byte-identical presentation.

## 15. Performance engineering

Maintain separate benchmarks for the computational core, symbolization, checking, encoding, application, and full file workflow. Also measure embedded versus isolated profiles so IPC overhead is visible.

Record input sizes in bytes and symbols, true/reference edit distance where available, algorithm and policy ID, target CPU/ISA, compiler/options, active features, proof coverage, memory high-water mark, allocations, bytes read/written, staging usage, median and tail latency, and total elapsed time.

The benchmark corpus must include tiny files, similar large files, high-distance data, long repeated regions, skewed lengths, huge lines, and malformed patches. Pin public datasets by content identity; do not include private user data.

Optimization promotion requires semantic/refinement evidence for the claimed profile, all conformance tests, and a reproducible benchmark comparison. Any regression above 5% on a designated reference workload requires review and an explicit decision rather than an automatic quality downgrade. The threshold is a proposed project policy, not a universal significance test.

Do not claim a universal theoretical speed limit. Publish distinct evidence for minimum edit cost, asymptotic/counted work, memory bounds, and measured throughput. Any claimed proximity to memory bandwidth or storage throughput must state the machine, access pattern, pass count, and measurement method.

## 16. Publication and reusable guarantees

Publish coordinated Rust and Lean packages. Cargo provides versioned Rust package publication, and Lake supports external Lean dependencies. The runtime package must not require executing Lean during normal installation or execution. [R10, R11]

Provide `Public.lean` with stable theorem names and definitions. Downstream proofs should use these contracts rather than engine internals. Strengthening a precondition, changing symbol semantics, or weakening a theorem guarantee is a breaking contract change even when Rust signatures remain unchanged.

A detached verification manifest must include:

```text
schema version
Rust package name/version and actual .crate digest
proof-source commit and archive digest
specification and theorem-statement identities
Rust/Lean/Charon/Aeneas toolchain identities
extraction configuration and generated-model digests
target, features, dependency lockfile digest, build options
public function -> model -> theorem mappings
axiom/model assumptions and uncovered modules
verification commands, results, and evidence-artifact digests
```

Generate evidence from the actual packaged source and its mapped dependencies. Keep a manifest containing the package digest outside that package to avoid a self-hash cycle. CLI binary digests and build provenance are additional records, not substitutes for source correspondence.

A registry may index these records later. No registry service is required for use, verification, or release. A signature identifies an attester; it does not make a mathematical proposition true.

## 17. Build, CI, and implementation gates

### 17.1 Reproducible automation

Pin compatible toolchains and dependencies during the first milestone; do not select floating `latest` versions in verification jobs. The supported runtime compiler and the extraction compiler may differ, but both must be recorded with the configuration relationship.

The project MUST implement the following automation interface:

```sh
cargo xtask test              # unit, property, conformance, and CLI tests
cargo xtask extract           # regenerate Rust-derived Lean models
cargo xtask verify            # build public proofs and check axiom policy
cargo xtask evidence          # emit function/theorem/configuration evidence
cargo xtask release-check     # validate packaged source and release artifacts
```

These are project commands to implement, not commands supplied by existing tools. A clean checkout with pinned prerequisites must be able to reproduce the evidence. CI cannot mark a release verified solely because the general test job passed.

`verify` MUST regenerate into a temporary directory and compare generated file contents and membership, rebuild the project's proof modules from their recorded sources, audit all required modules and transitive axioms, and check that every required proof-map entry resolves. A missing theorem, empty required scope, unimported module or stale extraction fails the relevant gate. Cached dependencies require recorded identities; successful loading of stale project proof objects is not a fresh verification result.

`evidence` MUST report missing or failed obligations as such and cannot manufacture success from planned names. `release-check` performs the source/configuration checks on the actual packages and mapped dependencies named by the detached manifest. Local development evidence may identify a working tree by content digests; a Git commit alone does not identify uncommitted proof or Rust changes.

### 17.2 Milestones and acceptance

| Milestone | Required result | Exit gate |
|---|---|---|
| M0 — Toolchain and contract spike | Byte semantics; one checked Rust patch loop extracted to Lean; policy/format ADRs | Actual refinement proof from pinned Rust source; no handwritten substitute for extraction |
| M1 — Small complete vertical slice | Bounded reference byte diff, plan checking/lowering, streaming native codec/apply, pure kernel, CLI staging and an initial supported publication adapter | DP correctness/optimality; parser/apply/checker/kernel refinement; slicing/resource gates; exhaustive small tests and host fault checks |
| M2 — Exact production engine | Trace-based Myers, bounded slices/workspace, release evidence for the selected byte profile | Exactness/termination/refinement gates; documented memory and fuel behavior; section 17.3 release gates |
| M3 — Text and interoperability | Lossless lines, optional exact interning, unified rendering | Tokenization/lowering correspondence; byte-exact reconstruction fixtures |
| M4 — Hardened host | Restricted worker profile and expanded supported publication adapters | Capability/fault tests; explicit platform and crash assumptions |
| M5 — Optimization and distribution | Linear-space engine, registry distribution of Cargo/Lake packages, expanded detached evidence | Optimized-engine proof coverage; benchmark report; package-to-proof binding |

Experimental SIMD, C ABI, WASM packaging, inversion/composition, unified-patch import, and VCDIFF adapters follow these gates independently. They are not prerequisites for the initial byte-core release.

M1 is a development milestone, and M2 is the planned first verified byte-release gate. A release at any earlier milestone would still have to satisfy section 17.3 in full for its explicitly bounded selected engine. Package digests, detached proof evidence and an initial supported safe-publication adapter cannot be deferred to M4/M5 merely because broader hosting and registry distribution occur there.

### 17.3 Initial verified release definition of done

A release may call its byte core verified only when the byte-level semantic model, reference oracle, selected exact Rust engine, native codec/applier, plan lowering/checking, and advertised kernel invariants have implementation-linked evidence for the declared configuration. Uncovered host or cryptographic boundaries remain explicitly listed.

It must ship an offline library and CLI, deterministic fixtures, explicit resource failures, precommit-safe staging, reproducible verification commands, a proof/assumption inventory, actual package digests, and documentation explaining which guarantees downstream users can import.

No release gate may be satisfied by placeholder theorem bodies, synthetic success reports, benchmark-only evidence, or proofs attached to a different feature/target configuration.

## 18. Extension contracts

Inversion requires access to deleted source content unless the patch format stores it. VDP1 does not store that content, so a future `invert(source, patch)` API must require the original source or another explicitly sufficient input.

Composition correctness does not imply composed edit-cost optimality. A future composition operation may preserve reconstruction while reporting no minimum-cost guarantee; obtaining an exact diff from the initial to final value is a separate computation.

A future third-party engine contract MUST include accepted symbolization, deterministic policy, work/memory bounds or enforcement hooks, result format, isolation requirements, and evidence status. Adding an engine must not modify patch semantics or grant filesystem authority.

Generalize the kernel/protocol for other utilities only after a second concrete implementation demonstrates which abstractions are genuinely shared.

## 19. Primary references

References establish the existing algorithms and tool capabilities cited above. The component boundaries, VDP1 format, APIs, quotas, milestones, and acceptance rules are original proposed requirements of this document. Web documentation was checked on 2026-10-10; verification builds must use pinned versions rather than these moving documentation URLs.

- **[R1] QNX — A small microkernel and message passing.** https://www.qnx.com/developers/docs/8.0/com.qnx.doc.neutrino.getting_started/topic/s1_msg_Microkernel_and_messages.html
- **[R2] QNX — Synchronization via message passing.** https://www.qnx.com/developers/docs/8.0/com.qnx.doc.neutrino.sys_arch/topic/kernel_Sync_message_passing.html
- **[R3] Eugene W. Myers — An O(ND) Difference Algorithm and Its Variations (1986).** https://publications.mpi-cbg.de/Myers_1986_6330.pdf
- **[R4] Aeneas — Official repository, usage, supported subset, and external models.** https://github.com/AeneasVerif/aeneas
- **[R5] Lean Language Reference — Validating a Lean Proof.** https://lean-lang.org/doc/reference/latest/ValidatingProofs/
- **[R6] Rust standard library — `std::fs::rename`.** https://doc.rust-lang.org/std/fs/fn.rename.html
- **[R7] Git — Diff options.** https://git-scm.com/docs/diff-options
- **[R8] RFC 3284 — The VCDIFF Generic Differencing and Compression Data Format.** https://www.rfc-editor.org/rfc/rfc3284
- **[R9] imara-diff — Official implementation and documented heuristics.** https://github.com/pascalkuthe/imara-diff
- **[R10] Cargo Book — Publishing on crates.io.** https://doc.rust-lang.org/cargo/reference/publishing.html
- **[R11] Lean Language Reference — Lake.** https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/

## 20. Other utility candidates

- Fixed-string search (`grep -F`)
- Sorted-stream merge
- Sorted deduplication (`uniq`)
- Sorted-set comparison (`comm`)
- Integer bit packing
- Huffman coding
- DFA minimization
- Bitmap and integer-set operations
- External sorting
- Binary comparison (`cmp`)
- File splitting and joining
- Checksum-manifest verification
- Content-defined chunking
- File synchronization/delta transfer
- Dependency graph and build scheduling
- Deterministic archive packing and extraction
