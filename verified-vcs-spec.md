# Verified Version Control System

**Document version:** 0.1.0-draft  
**Date:** 2026-10-11  
**Status:** Proposed engineering specification; implementation and proof obligations are not yet discharged  
**Working name:** `vvcs`; command, package, and policy names are illustrative and not reserved  
**Deliverables:** Rust libraries, a native CLI, Lean 4 specifications and implementation refinement proofs, reproducible evidence, and a Git interoperability adapter

## 1. Objective

Build a version control system for people and multiple coding agents working concurrently. Its defining properties are explicit repository transitions, durable retention of acknowledged work, recoverable operations, structured conflicts, and proofs connecting the production Rust core to independently specified Lean 4 contracts.

The initial product is a local VCS with a library API and CLI. A hosted collaboration platform, pull request service, CI/CD system, and organization management are separate products. Existing Git hosting should remain usable through an adapter.

The product hypothesis is that users will adopt a new VCS when concurrent work becomes easier to review, integrate, and recover. Formal verification supports that experience by establishing specific guarantees. Adoption, usability, performance, and correctness are separate evaluation dimensions.

`MUST`, `MUST NOT`, `SHOULD`, and `MAY` express requirements. All interfaces, policies, milestones, and theorem names below are proposed targets. A release may claim only the capabilities and guarantees demonstrated by its evidence manifest.

## 2. Product outcomes

### 2.1 Primary workflow

A developer gives several agents separate workspaces based on a recorded revision. Each agent creates an immutable proposal revision. The developer inspects the exact changes, their declared dependencies, applicable checks, and any conflicts before accepting them into a named branch.

An agent restarting, another proposal being accepted, or a command losing its connection MUST NOT silently replace an acknowledged proposal. Acceptance MUST identify the exact proposal revision and expected branch tip. If either changes, the previous acceptance request cannot silently target the new state.

### 2.2 Required user outcomes

1. Users can identify which recorded changes came from which proposal and which repository operation accepted them.
2. Independent proposals can be integrated without losing either contribution.
3. Overlapping changes produce a defined result or an explicit conflict with recoverable inputs.
4. A failed or interrupted command has a discoverable outcome.
5. Restoring a retained repository view creates a new operation and leaves an audit trail.
6. Users can export supported, resolved history to Git without moving their whole team to a new hosting platform.
7. A machine client can determine outcomes without parsing human prose.

“Recorded” and “acknowledged” mean the durability conditions in section 8 were met. These guarantees do not extend to arbitrary unsaved editor buffers, unrecorded workspace files, expired retention, or external actions such as a completed remote push.

### 2.3 Competitive evaluation

The evaluation MUST compare complete workflows against documented Git and Jujutsu baselines, including their recovery facilities. It MUST NOT manufacture an advantage by omitting an existing tool's relevant features.

Measure task completion, recovery success, mistaken destructive actions, manual intervention, elapsed time, storage growth, and peak memory. Include concurrent agent proposals, rejected acceptance against a stale tip, conflict resolution, interrupted recording, and restoration after a mistaken integration.

No release may claim general superiority in speed, storage efficiency, usability, or merge quality from proof coverage alone.

## 3. Initial design decisions

| Area | Initial decision | Consequence |
| --- | --- | --- |
| Recorded content | Immutable, content-addressed snapshots and revisions | Exact reconstruction has a small semantic foundation |
| Work in progress | Immutable proposal revisions with separately controlled current pointers | Review binds to stable content even while an agent continues working |
| History | Revision ancestry and repository operation history are distinct | Restoring a repository view does not pretend to erase an operation |
| Local publication | One logical root, compare-and-swap semantics, serializable publication | Concurrent preparation is allowed; conflicting publication is explicit |
| Conflicts | Typed values containing exact inputs and policy identity | Conflict markers are a rendering, not authoritative storage |
| Initial merge | Conservative three-way tree merge | Same-file edits may remain conflicts until a later content merge policy is proved |
| File identity | Paths and content in snapshots | Rename recognition is initially advisory and has no hidden effect on merge semantics |
| Automation | Explicit requests, permissions, limits, and expected state | An agent has no special implicit authority |
| Git support | Boundary adapter with a declared representable subset | Native conflicts and operation history are not silently flattened into Git commits |
| Verification | Lean contract, actual Rust extraction, refinement, mutation gates | A handwritten model alone cannot establish a production implementation claim |

The first implementation MUST NOT require a novel patch algebra, automatic history rewriting, a daemon, a distributed consensus service, or a hosted account.

## 4. Semantic model

### 4.1 Bytes and paths

File content is a finite byte sequence. Recording and reconstruction MUST preserve bytes exactly, including NUL, invalid UTF-8, CRLF, and a missing final newline. Display decoding and line tokenization are explicit policies.

A logical path is a sequence of nonempty byte components. Components MUST exclude NUL, `/`, `.` and `..`. The native repository metadata namespace is reserved and cannot be materialized from versioned content. Logical path equality is byte equality.

A host filesystem may impose additional restrictions. Case collisions, Unicode normalization collisions, reserved device names, and unsupported component encodings MUST cause an explicit materialization error before affected destinations are overwritten. The host MUST NOT silently rename or normalize paths.

### 4.2 Stored values

The semantic object vocabulary is:

```text
Blob              exact bytes
Tree              finite map from component names to entries
Entry             File(blob, executable) | Directory(tree)
                  | Symlink(targetBytes) | Conflict(conflictId)
Revision          tree, ordered parent revisions, descriptive metadata
ProposalRevision  proposal identity, base revision, candidate tree,
                  exact dependency versions, declared scope, metadata
Conflict          kind, base inputs, alternatives, policy, provenance
RepositoryView    named revision refs, proposal pointers, workspace anchors,
                  integration records, retention pins, policy references
Operation         previous operation, resulting view, request identity,
                  intent, outcome metadata
```

These are semantic categories, not a frozen binary layout. M0 needs regular files, directories, revisions, a single branch reference, and operation history. Symlinks MUST be treated as inert target bytes when introduced; traversal through them is never an implicit storage or checkout operation.

Trees contain unique component names, deterministic ordering in their canonical representation, no cycles, and no explicit empty directory entries. Executable mode is one bit. Devices, sockets, ownership, ACLs, timestamps, and Git submodules require later profiles; unsupported entries return typed errors.

Directory versus file conflicts are represented at the affected subtree boundary so the stored tree remains structurally valid.

### 4.3 Identities and metadata

Content object IDs MUST include an object kind, format version, and algorithm identifier. The digest input MUST be domain-separated and include unambiguous framing. Metadata included in an object's canonical encoding participates in its identity.

Digest equality is not an unconditional mathematical proof of byte equality. The formal model MUST either use exact canonical bytes as identity or declare the collision-resistance assumption used by the implementation relation. When an existing ID is presented with different canonical bytes, the store MUST reject it and report corruption or a collision; it MUST NOT overwrite the existing object.

A proposal identity groups successive immutable proposal revisions. It is not a content identity, authorization credential, or proof that two revisions have the same effect. Actor labels, timestamps, and task descriptions are descriptive metadata. Authenticated authority comes from the host capability contract.

Wall-clock order MUST NOT determine revision ancestry, overwrite precedence, or conflict resolution. Generation counters and request identities MUST NOT silently wrap or be reused while their old meanings remain valid.

### 4.4 Repository views and histories

A repository view contains the logical state against which an operation is evaluated. An immutable operation record names the resulting view and its predecessor. The initial local operation history is linear after successful publication; independent clones have independent local operation histories.

Revision ancestry records content history. Operation history records actions such as moving a reference, updating a proposal, accepting a proposal, or restoring a prior view. One MUST NOT be inferred from the other.

Workspace anchors reference recorded revisions or proposals. Host paths, open file descriptors, and process identities belong to local workspace metadata and are not replicated as revision content.

History links are audit commitments, not an unconditional promise of infinite retention. The current view and every protected historical view MUST have complete mandatory object closures. Explicitly expired historical views may return `HistoryExpired`; a missing object inside a protected closure is corruption.

Mandatory content edges and historical audit edges MUST be distinguished by the object schema and reachability specification. Revision parents are mandatory in the initial full-history profile. A historical operation's view may expire only through the retention protocol; traversing an audit link MUST NOT accidentally promise that its released payload is still available.

## 5. Core state and invariants

The logical kernel is a deterministic sequential transition system. The host may perform concurrent preparation and I/O, but publication events are serialized through the repository root contract.

```text
step(state, request, admittedObservations, budget)
  -> newState, effects, outcome, consumedWork
```

The kernel has no ambient filesystem, network, clock, environment, randomness, or process access. Observations arrive as explicit inputs associated with outstanding requests. Unsolicited, duplicate, stale, and out-of-order observations have specified rejection or idempotent handling.

Required invariants are:

| ID | Invariant |
| --- | --- |
| INV01 | Every published reference resolves to a validated revision and complete required content closure |
| INV02 | Existing immutable objects retain their exact bytes |
| INV03 | Every successful repository mutation creates an operation record and publishes one whole resulting view |
| INV04 | A stale expected root cannot silently overwrite a later publication |
| INV05 | A retained acknowledged proposal or revision remains reconstructible |
| INV06 | Acceptance binds proposal content, target state, policy, authority, and required evidence |
| INV07 | Conflict inputs remain reconstructible for as long as the conflict is protected |
| INV08 | Restoring content history does not restore expired authority or erase later audit history |
| INV09 | Unsupported or invalid data cannot enter a published valid view |
| INV10 | Budget exhaustion and cancellation have defined state and resource consequences |

Preservation MUST be proved for successful transitions and every represented error path. A theorem restricted to already successful executions is insufficient.

## 6. Proposal and acceptance workflow

### 6.1 Workspace isolation

Each concurrently running agent SHOULD receive a distinct workspace rooted at an exact revision. Multiple processes writing the same ordinary working directory are outside the automatic snapshot-consistency guarantee unless the host provides an enforceable snapshot or isolation mechanism.

A workspace lock coordinates cooperating VCS processes. It MUST NOT be described as protection against an arbitrary editor or process that ignores it. Recorded repository state remains separate from the mutable working directory.

### 6.2 Proposal revisions

Recording a proposal produces an immutable `ProposalRevision` and durably retains its content closure. The operation that advances its current pointer MUST check the expected prior pointer and the writer's authority.

A proposal revision names:

- its exact base revision and candidate tree;
- exact dependency proposal revisions, where applicable;
- its declared changed-path scope;
- descriptive author and task metadata;
- optional evidence references bound to its content and environment.

Declared scope MUST be checked against the actual base-to-candidate tree difference. A prompt saying “edit only tests” is not an access-control mechanism.

Dependencies constrain versions and workflow order. They do not establish semantic correctness of the resulting program. If dependency inputs change, the client MUST obtain an explicit updated proposal or an explicitly authorized reevaluation. An old “accepted” label is not proof that a dependency's effect is still present after later reverts.

### 6.3 Preparing and accepting

Acceptance has two stages. Preparation produces a reviewable immutable result describing the candidate tree, merge policy, conflicts, relevant preconditions, changed paths, and evidence. Publication validates an acceptance token against current state.

The token MUST bind:

```text
repository identity
proposal revision identity
target reference and expected target revision
prepared result identity and merge policy version
dependency inputs
authority and policy generation
required evidence identities
request identity and expiry policy
```

Publication MUST reject stale or mismatched tokens. Reusing the same request identity with the same request returns its recorded outcome; reusing it for different content returns `RequestIdentityMismatch`.

If the target advances, acceptance returns `StaleTarget` and keeps the proposal retained. Automatic recomputation MAY produce a new preparation result, but it MUST NOT reuse an approval or evidence whose bound inputs changed.

An integration record identifies the exact proposal revision and resulting repository revision. Rejecting a proposal changes its workflow status and retention policy; it does not immediately destroy its content.

The initial acceptance policy publishes only resolved result trees. A preparation containing conflicts remains a retained, inspectable artifact and requires explicit resolution before acceptance. Resolving it creates a new prepared result, so previous acceptance tokens no longer apply.

### 6.4 Authority

Capabilities distinguish reading, recording proposals, updating owned proposal pointers, publishing named references, resolving conflicts, changing retention, exporting, and invoking external actions. Permission is checked again at publication against the current policy generation.

Restoring an old repository view MUST preserve current authorization policy and append to the current audit history. Descriptive historical policy IDs may remain visible without becoming active grants.

The initial capability boundary protects mediated API actions. An agent with unrestricted operating-system write access to the repository store can bypass that boundary. Strong isolation requires a host service or OS sandbox and separate validation; it is not established by a pure kernel theorem.

## 7. Merge and conflict semantics

### 7.1 Initial policy

The first policy is `tree-three-way-conservative-v1`. It takes an explicit base tree `B` and two descendant candidate trees `L` and `R`. At an entry or compatible subtree:

```text
if L = R: choose L
else if L = B: choose R
else if R = B: choose L
else if directory structures permit recursion: merge children
else: create a structured conflict containing B, L, and R
```

The initial input domain contains resolved trees with validated revision/base relationships. A previously conflicted input returns `UnresolvedInput`; inspection and explicit resolution remain available. Merging conflicted inputs is a later policy, and the laws below quantify over the initial resolved input domain.

Absence is an explicit alternative. Deletion versus modification, divergent additions, file versus directory, and incompatible modes are covered cases. Simultaneous nonidentical changes to a regular file initially produce a file conflict, even if a future content policy could merge them.

The canonical conflict representation MUST make swapping `L` and `R` equivalent while preserving associations between alternatives and their provenance. A policy that uses preferred sides must have a separate identity and must not claim this symmetry.

### 7.2 Required laws

For well-formed admitted inputs and sufficient resources:

```text
merge(B, X, X) = resolved(X)
merge(B, B, X) = resolved(X)
merge(B, X, B) = resolved(X)
merge(B, L, R) ≈ merge(B, R, L)
```

Here `≈` is a defined semantic equivalence including conflict alternatives, independent of nonsemantic display ordering. Canonical encoding has a separate uniqueness theorem.

Changes to disjoint tree regions commute only under an explicit independence predicate that excludes ancestor-path, entry-kind, and metadata interference. The theorem MUST state that predicate and prove it for concrete nontrivial fixtures.

Every unresolved alternative MUST retain its exact content and base relationship. A conflict resolution is a new explicit operation bound to a conflict identity. Reapplying a saved resolution to different inputs requires a separate policy and evidence; matching filenames is insufficient.

### 7.3 Base selection and later policies

The first merge API requires the base explicitly and checks its ancestry obligations. An automatic base selector MUST use all relevant common-ancestor information. When several best bases exist, the initial implementation returns `AmbiguousMergeBase` unless a separately specified and proved virtual-base policy is enabled. It MUST NOT select a convenient base by map iteration or timestamp.

Arbitrary merge associativity, arrival-order independence, and preservation of source-program meaning are not implied by the laws above. A later distributed or patch-based policy must establish its own laws before advertising such properties.

Automatic line merging, rename propagation, moves, directory renames, and resolution propagation are later policies. Each needs counterexamples, deterministic rules, refinement proofs, and a versioned policy identity.

### 7.4 Conflict materialization

Conflicts are stored as typed data. A human view MAY render markers or separate alternatives. Binary content, marker-like original bytes, and files without a final newline MUST remain distinguishable and recoverable.

Deleting visible marker strings is not sufficient evidence of resolution. The client MUST submit an explicit resolution for the expected conflict identity and replacement value. Recorded resolved revisions MUST contain no unresolved conflicts in their mandatory tree closure.

Jujutsu demonstrates that structured conflicts can be recorded and manipulated independently of their textual rendering. This specification adopts that design direction while requiring its own semantics and implementation evidence. [Jujutsu conflict documentation](https://github.com/jj-vcs/jj/blob/main/docs/conflicts.md)

## 8. Storage transactions and crash recovery

### 8.1 Publication contract

A successful repository transaction publishes one immutable operation and resulting view through one logical root. Readers pin a root and observe the entire view associated with it. They MUST NOT assemble a view from independently changing reference files.

Expected-root checks use operation identity or an equivalent nonreused generation, not only tree content. Returning to an earlier tree through restoration must not make an obsolete request appear current. A retry against a fresh root must rebuild its transition from that view and revalidate all bound acceptance preconditions while preserving unrelated concurrent changes.

The host adapter MUST implement the following ordering under a documented platform and filesystem profile:

1. Stage and validate every new object and required dependency.
2. Make the new object closure durable.
3. Make the operation record, resulting view, and prepared request record durable.
4. Compare the current root with the expected root and atomically publish the new root, using locking or equivalent synchronization as needed.
5. Complete the durability barriers required for the published root and its directory metadata.
6. Return a durable success receipt.

Publication failures may leave unreachable staged objects. They MUST NOT leave a published root pointing to incomplete content. The exact storage layout, root record framing, durability primitives, and recovery algorithm MUST be fixed in a storage ADR and proved against a crash model before the durable milestone closes.

A durable prepared record is not a committed receipt. Receipt resolution MUST establish publication through the authoritative root/history protocol and complete any required recovery durability barriers. An unreachable staged operation cannot establish success. Definitive noncommitment requires fencing the old attempt so it cannot publish after the lookup returns.

Git supports checked reference updates and grouped updates, but its documentation explicitly notes that a concurrent reader can observe only a subset of a multi-reference update. The single-view read requirement above is a deliberate native contract, not an assumed property of the Git adapter. [Git update-ref documentation](https://git-scm.com/docs/git-update-ref)

### 8.2 Outcomes and retry

Results distinguish:

| Outcome | Meaning |
| --- | --- |
| `Committed(receipt)` | The durability profile's publication and acknowledgement conditions were met |
| `NotCommitted(error)` | The request did not publish a new root |
| `OutcomeUnknown(requestId)` | Publication may have occurred; resolve the receipt before retrying |
| `StaleRoot(currentRoot)` | Expected-root validation failed; no publication by this attempt |

An I/O error after the publication point MUST NOT be reported as a definite rollback. Receipt lookup MUST remain possible for the declared retry retention interval. Once a request identity's resolution record has expired, a retry MUST return `RequestExpired` rather than silently execute the request again.

The identity scheme MUST make expiration recognizable, for example through durable epoch retirement or retained tombstones. Merely deleting an old receipt and treating its identity as unseen violates the retry contract.

Recovery MUST be idempotent. For one interrupted transaction, it must recover the previous complete state or the new complete state, or report detected corruption outside the stated crash assumptions. It MUST NOT invent a mixed state or report success after discarding acknowledged retained content.

The platform profile MUST distinguish process termination, machine power loss, partial writes, storage corruption, and unavailable storage. An fsync failure is not a successful durability acknowledgement. Unsupported filesystems or locking modes MUST be rejected or exposed under a clearly weaker named profile.

### 8.3 Working directory updates

Repository publication and modification of a directory containing many ordinary files are different transactions. A root swap does not make a multi-file checkout atomic.

Materialization MUST preflight path validity, destination collisions, available permissions, and protected untracked files. It MUST use a journal or an equivalent recoverable protocol. Resume and rollback must detect files modified since the operation began and preserve those edits or stop with an explicit conflict.

Preflight alone does not prevent path substitution races. The host MUST bind writes to the authorized destination using directory handles, no-follow operations, or an equivalent documented mechanism, and revalidate state at destructive steps. A filesystem profile without the required guarantees cannot claim safe in-place materialization.

For the first host profile, restoring into a new empty directory is required. In-place restore is introduced only with its own interruption and concurrent-edit tests. Destructive replacement of unrecorded files requires an explicit user action bound to the affected paths and observed state.

Snapshot capture from a mutable directory MUST document its consistency model. Stable per-file reads alone do not prove a globally simultaneous snapshot. Strong snapshot claims require an isolated input tree, a host snapshot primitive, or an enforced writer protocol. Otherwise the result is explicitly a capture of the bytes observed during the scan.

## 9. Recovery and retention

`restore-view` creates a new operation that restores the selected content references and proposal pointers from a retained view. Current authority, current audit ancestry, and active safety pins are preserved. It does not undo remote pushes, sent messages, deployed software, or unrecorded workspace edits.

Selective revert is distinct from whole-view restoration. Reverting an earlier integration while keeping later work requires an explicit inverse or three-way transformation and can create conflicts. It MUST NOT be implemented by moving the root back and silently dropping later operations.

Retention is a visible policy. It distinguishes live branch ancestry, active proposals, explicit pins, protected operations, retry receipts, active readers, in-progress transactions, and expired history. The initial release retains all recorded objects and performs no destructive garbage collection.

Before garbage collection is enabled, its proof MUST show that no object in the mandatory closure of any protected root can be deleted. Concurrent readers and writers require pins or epochs covered by the model; a scan of branch tips alone is insufficient. Clock changes cannot silently expire protection. Expiration is an explicit admitted event under a named policy.

Local recovery retention is not a backup. Replication and backup policies are separate, and the UI MUST distinguish local durable storage from confirmed replication.

## 10. Native synchronization

Native synchronization transfers immutable objects and explicitly requested reference or proposal updates. Local operation logs are not implicitly merged or ordered by timestamps.

Incoming objects are quarantined until their framing, kind, identity, structural validity, resource limits, and required dependency closure have been validated. Reference updates are published only after validation and expected-state checks.

Duplicate object transfer is idempotent. Reordered transport frames do not change object meaning. Partial transfer does not publish dangling references. Cancellation leaves either an unchanged published view or a recorded committed outcome, with staged data subject to its stated retention policy.

Divergent branch tips are retained as separate tips or reported as an explicit divergence. Transport MUST NOT choose a winner by arrival order. Reconciliation invokes a named merge or explicit reference-selection operation.

Transport authentication, peer authorization, signatures, digest providers, and availability are separate assumptions or verified components. Hash identity proves neither authorship nor permission. Automatic fetching MUST NOT execute repository-supplied hooks, filters, build scripts, or credential commands.

Global availability, consensus between servers, partial clones, sparse promises, and automatic convergence of arbitrary edits are outside the first native synchronization profile.

## 11. Git interoperability

The adapter is an adoption path and a separately evidenced boundary. Native repository semantics remain defined without reference to a Git implementation.

### 11.1 Initial supported subset

The initial adapter handles resolved revisions with regular files, executable bits, representable paths, supported metadata, and ordered parent edges. Symlinks follow only after their storage and materialization profile exists. Conflicts, submodules, unsupported names or modes, shallow missing parents, and unknown required extensions return explicit errors.

Import MUST preserve supported file bytes, paths, modes, and parent order. Export MUST reconstruct those fields in the declared subset. A round-trip theorem concerns this semantic projection; it does not automatically promise identical native IDs, Git IDs, signatures, auxiliary refs, or operation history.

Exact Git object preservation, where offered, requires retaining original object bytes and a checked mapping. Importing descriptive signature bytes is not signature verification. Transforming signed content invalidates any claim that the original signature authenticates the transformed object.

### 11.2 Information loss and publication

The adapter MUST report native information without a Git representation, including unresolved conflicts, proposal relationships, permission state, retention policy, and local operation history. It MUST refuse a conversion requiring loss unless the user selects a documented conversion policy for that exact export.

An unresolved conflict MUST NOT be exported as an ordinary clean file containing conflict markers and described as a faithful export.

The first export targets a separate Git repository or a staging namespace in a separate adapter-managed Git store. It does not mutate a colocated `.git` directory during native publication. Updating Git references has its own expected-old-value checks and receipt. Native and Git stores are not one atomic transaction; interruption must leave a discoverable adapter state that can be resumed safely.

Git CLI invocation, object parsing, and transport are outside the proved native core until explicit correspondence evidence covers them. Reusing a Git command does not inherit a proof of its behavior. Git's import interface is a possible implementation boundary, subject to a pinned version and validated conversion contract. [Git fast-import documentation](https://git-scm.com/docs/git-fast-import)

## 12. Lean 4 and Rust correspondence

### 12.1 Development cycle

```text
Independent Lean semantics, errors, invariants, and success conditions
                              |
                     guide Rust design
                              v
                 Safe sequential Rust core
                              |
                  Charon LLBC and Aeneas
                              v
                    Generated Lean model
                              |
                  Refinement and totality proofs
                              v
          Configuration-specific implementation evidence
```

The handwritten specification and generated implementation model MUST remain separate. Generated bodies MUST NOT be manually changed to make proofs pass. Lean does not generate the production Rust in this development approach.

The extraction bridge MUST be demonstrated on the actual bounded representation before the implementation expands. Runtime Rust, extraction Rust, Charon, Aeneas, its Lean support library, Lean itself, target, features, conditional compilation, dependencies, and arithmetic settings are independently recorded and pinned. The Charon/LLBC/Aeneas pipeline and matching Lean support package follow the [Aeneas documentation](https://github.com/AeneasVerif/aeneas).

Compiler and extraction trust remain explicit. A proof checked against one code selection cannot silently cover a different target or feature set.

### 12.2 Required theorem families

| Family | Required statement |
| --- | --- |
| Representation | Checked decoding establishes the semantic validity predicates; accepted values have canonical interpretations |
| Reconstruction | Reading a valid retained snapshot reconstructs its exact tree and bytes |
| Transition refinement | Actual extracted Rust outcomes and state changes match the independent transition contract |
| Invariant preservation | Each admitted transition preserves the applicable INV obligations |
| Nonvacuous success | Valid inputs with adequate resources succeed with the specified result |
| Invalid input behavior | Malformed represented inputs terminate with the defined typed error, rather than an extraction-level failure |
| Frame | Unaffected objects, references, proposal pointers, and protected state remain unchanged |
| Publication | Expected-root checks and root publication refine the transaction state machine under the host contract |
| Recovery | Allowed crash states recover to permitted complete states; recovery is idempotent |
| Merge | The selected policy satisfies its stated identity, symmetry, conflict preservation, and independence laws |
| Retention | Collection preserves the required closure of all protected roots |
| Interoperability | The declared conversion preserves its supported semantic projection |

Termination, bounds, and error precedence belong in the contracts. Proofs MUST distinguish a Rust `Err` from an Aeneas panic, overflow, failed index, or divergence. A valid-input theorem whose hypotheses cannot be met does not satisfy the success obligation; concrete witness fixtures with explicit capacities are required.

Cryptography, physical persistence, authorization sources, and foreign components MUST appear in the assumption inventory. The system MUST NOT claim that a mathematical merge theorem establishes source-program correctness.

### 12.3 Verification gates

Required gates are fresh extraction comparison, proof rebuilding, complete module import coverage, function-to-model-to-theorem coverage, generated external-model review, and transitive axiom auditing. The initial Lean axiom allowlist is `propext`, `Classical.choice`, and `Quot.sound`; `sorryAx` and unapproved evaluation axioms fail the gate.

Fresh extraction comparison MUST compare complete file membership and bytes, including before changes are committed. Git status is not a freshness oracle.

Disposable Rust mutations MUST be re-extracted and rejected by refinement or invariant proofs as each affected feature is introduced. Required examples include copying the wrong blob, skipping expected-root validation, dropping one retained proposal, losing a merge alternative, and returning errors for every valid request. Test-only rejection does not establish the implementation-to-proof connection. Pipeline mutations MUST also demonstrate rejection of stale generated content, an unimported proof module, a missing required theorem mapping, and a forbidden axiom dependency.

Theorem statements require review independent of their proof author before a milestone is described as verified. Review must examine omitted fields, vacuous hypotheses, admission assumptions, error states, representation changes, and the advertised user claim.

## 13. Relationship to the diff and patch tool

The adjacent [Verified Diff/Patch specification](verified-diff-patch-spec.md) supplies a compatible development approach and a possible future byte transformation component. This VCS specification does not expand that tool's current implementation milestone.

A diff/patch component may support display, transport deltas, or later content merge policies. Its reconstruction theorem is useful only when the source identity, target identity, byte interpretation, error contract, and resource assumptions are connected explicitly to the VCS caller.

A correct byte patch does not establish rename identity, change independence, merge correctness, crash safety, or repository retention. Those are separate VCS obligations. Initial snapshot storage SHOULD work without delta compression so repository semantics do not depend on an unfinished optimization.

## 14. Architecture and resource discipline

The implementation separates:

1. Semantic data and checked representation contracts.
2. A pure kernel for transition validation, policy, authority checks, lifecycle, and resource accounting.
3. Snapshot, merge, encoding, and reachability algorithms with explicit inputs.
4. Host adapters for storage, working directories, cryptography, transport, and Git.
5. Human and machine clients.

This is an application library boundary. Process separation MAY strengthen host enforcement later, but is not required to prove the first computational slice. The initial core MUST avoid unsafe code, ambient I/O, hidden allocation policy, and scheduler-dependent semantics.

Each operation receives limits for input bytes, decoded objects, tree depth, graph traversal, output bytes, working memory, and total work. Limits MUST be checked before unbounded allocation or recursion. Cycles, duplicate objects, excessive fanout, and decompression or delta expansion are charged against explicit limits.

Long scans, copying, hashing, encoding, recovery, and cleanup require accounting. Incremental execution MUST report consumed work on completion and error as well as suspension. Per-call grants cannot reset a cumulative job allowance. Zero budget cannot cause a busy loop, and cancellation requires a reserved path to release resources safely.

The publication linearization point is the cancellation cutoff. A request canceled after publication cannot be reported as uncommitted. A later compensating operation is a new request.

Safe optimizations require semantic correspondence and resource evidence. Compression, packfiles, indexes, caches, parallel hashing, and alternative merge implementations MUST NOT change identity or policy results without a format or policy version change. No universal latency or memory target is claimed until the workload profile is fixed.

## 15. Formats and policy evolution

The semantic model precedes a durable binary format. Before persisted data is considered stable, the format specification MUST fix object tags, byte order, length framing, canonical ordering, string and path representation, algorithm identifiers, extension rules, and maximum values.

Decoders MUST reject duplicate map keys, noncanonical mandatory representations, truncated payloads, trailing data where disallowed, invalid references, integer overflow, and unknown required features. Encoding uniqueness and decoding round trips are separate proof obligations.

Every behavior affecting content, conflicts, history transformations, or compatibility has a versioned policy identity. A new optimization that changes tie-breaking or conflict structure requires either a proof of equivalence under the existing policy or a new policy version.

Migration MUST be an explicit recoverable operation with old data retained until the new representation is validated and durably published. Unsupported newer data must remain untouched and produce an actionable error. The initial draft does not freeze a wire format or promise compatibility with a future release.

## 16. CLI and machine interface

The command vocabulary SHOULD expose explicit actions such as `record`, `proposal create`, `proposal inspect`, `proposal accept`, `merge prepare`, `conflict resolve`, `history`, `restore-view`, `recover`, and `git export`. Names may change before interface freeze; their semantic boundaries must remain explicit.

Read-only inspection MUST NOT silently snapshot workspaces or advance repository state. A preview result names the exact state it describes and does not authorize publication. Mutating requests return operation and request identities suitable for later lookup.

Machine responses have a versioned schema and distinguish committed, not committed, unknown outcome, stale state, content conflict, unsupported representation, invalid input, permission failure, resource exhaustion, and corruption. Human output SHOULD explain what remains retained and how to inspect or recover the operation.

An optional proof requirement MUST bind the complete invoked operation and configuration to the running build's evidence. A sidecar filename, a claim that Lean was run, or proof coverage of only one helper is insufficient. Unsupported coverage MUST fail before mutation under that requirement.

Checks and signatures have explicit subjects and environments. Passing tests on an earlier proposal revision is not evidence for a later one. External commands execute only through a separately authorized host action and never as an implicit consequence of reading a repository.

## 17. Acceptance scenarios

| ID | Scenario | Required result |
| --- | --- | --- |
| A01 | Record empty and nonempty trees, including arbitrary byte content | Exact reconstruction and concrete successful proof witnesses |
| A02 | Two commands prepare against one root and race publication | One linearization order; stale preparation cannot overwrite the winner |
| A03 | Ten agents record proposals based on one revision | All acknowledged proposal revisions remain independently inspectable |
| A04 | Two proposals change independent paths | Both changes survive successful integration under the independence predicate |
| A05 | One proposal deletes a path while another edits it | Explicit conflict retaining deletion, edit, and base information |
| A06 | Agent revises a proposal after human preparation | Acceptance of the old token applies only to its exact version or fails |
| A07 | Branch moves after preparation | `StaleTarget`; proposal retained; no silent reapproval |
| A08 | Authority is revoked after preparation | Publication denied under current policy |
| A09 | Lost response immediately after publication | Receipt resolves the request without duplicate execution |
| A10 | Crash at every modeled storage boundary | Permitted complete recovery state; no acknowledged retained object lost |
| A11 | Disk fills during object staging or root persistence | Defined failure or unknown outcome; no false durable acknowledgement |
| A12 | Restore an older retained view after later work | New operation, preserved audit history and safety pins, explicit restored content refs |
| A13 | Selectively revert an integration with dependent later changes | Defined transformation or conflict; no silent loss of later work |
| A14 | Checkout encounters untracked files, symlink traversal, or path collisions | Protected data preserved; explicit materialization error |
| A15 | A file changes during capture or interrupted checkout recovery | Outcome obeys the declared capture and recovery consistency profile |
| A16 | Sync receives malformed, cyclic, oversized, or incomplete objects | Bounded rejection; no invalid published view |
| A17 | Export a resolved supported history and reimport it | Declared semantic projection preserved |
| A18 | Export a native conflict or unsupported metadata | Explicit refusal or separately selected documented conversion policy |
| A19 | Garbage collection races a pinned reader or unpublished writer | Protected objects survive; collector cannot use stale roots unsafely |
| A20 | Deliberate implementation and proof-pipeline mutations | Corresponding gates demonstrably fail |

Acceptance tests MUST include error precedence, partial host failure, zero and exhausted budgets, malformed values, and boundary lengths. Random testing complements deterministic fixtures and exhaustive enumeration of small modeled histories. Each test belongs to its implementation milestone; no unimplemented scenario is reported as passed.

## 18. Milestones

### M0 Verified repository transition slice

Define regular-file tree semantics, revisions, one named reference, retained views, and request outcomes in Lean. Implement a bounded Rust slice that validates a snapshot, records a revision, advances the reference with an expected-root check, and restores a retained content view as a new operation.

Extract the real Rust and prove reconstruction, exact transition outcomes, invariant preservation, frame conditions, termination, invalid-input safety, and success for valid sufficient-capacity inputs. Use an in-memory store and an explicit atomic publication observation. This milestone makes no physical crash-durability claim.

Required exit evidence: toolchain and representation spike, nonvacuous fixtures, extraction freshness, theorem coverage, axiom audit, and Rust mutations that break the relevant proofs. No hosted service, merge engine, Git parser, or destructive collector is required.

### M1 Durable local repository

Specify the on-disk format and host crash model. Implement durable objects, operation receipts, root publication, read pinning, recovery, and materialization into a fresh directory on one explicitly supported platform/filesystem profile.

Exit only after recovery proofs under stated assumptions, fault injection at every modeled storage boundary, interruption tests, unsupported-profile rejection, and a usable CLI. Retain all recorded objects. Physical I/O assumptions and tested platform behavior remain visible in the evidence.

### M2 Concurrent proposals and conservative merge

Implement isolated workspace anchors, immutable proposal revisions, scope validation, acceptance tokens, current-policy checks, conservative tree merge, structured conflicts, explicit resolution, and integration records.

Exit with the ten-agent scenario, stale-state races, revoked authority, dependency-version changes, merge-law proofs, and exact proposal attribution. Sequential publication with concurrent preparation is sufficient; lock-free publication is not a milestone requirement.

### M3 Git interoperability and practical adoption

Implement import/export for the supported resolved subset, validated mappings, explicit loss reports, expected-old-value updates, and resumable adapter receipts. Run end-to-end workflows against existing Git hosting through the adapter and evaluate against Git and Jujutsu baselines.

An initial public preview is appropriate only with reproducible packages, scoped proof evidence, clear supported profiles, and demonstrated recovery. It MUST NOT advertise unsupported merge policies or complete Git compatibility.

### M4 Synchronization and retention

Add bounded native object transfer, quarantine, divergence handling, retention expiration, and safe garbage collection with reader/writer protection. Prove the new invariants and exercise hostile input, disconnect, retry, and collection races.

### M5 Content merge and broader usability

Add a deterministic content merge policy, selected rename or move semantics if justified, selective revert, richer workspace recovery, additional host profiles, and measured storage/performance improvements. Each capability earns its own correspondence and behavior evidence.

A collaboration server or hosted platform requires a separate specification covering tenancy, authentication, remote policy enforcement, availability, audit, and operations. It is not implied by completion of this VCS roadmap.

## 19. Evidence and release claims

Each release MUST identify:

- covered Rust symbols and exact source/configuration digests;
- generated Lean declarations, independent contracts, and refinement theorem names;
- proof and axiom audit results, toolchain pins, and dependency identities;
- applicable host, filesystem, cryptographic, compiler, and extraction assumptions;
- supported commands, policies, formats, targets, and resource profiles;
- acceptance scenarios actually executed and observed mutation failures;
- package identities, reproducible commands, and known unsupported cases.

Evidence statuses distinguish specified, model-proved, implementation-refined, host-tested, and integration-tested. A component can have several statuses; they MUST NOT collapse into one unqualified “verified” badge.

Missing required theorem coverage, stale generated output, failed checks, or absent host evidence MUST prevent the corresponding release claim. Initial evidence tooling is part of M0; package and operation-level claim binding is required before the first public preview.

## 20. Design review requirements

Before implementation of each new semantic area, review executable examples and counterexamples separately from the proof scripts. Questions include whether the rules match user intent, whether recoverability excludes an important class of work, whether permission restoration is unsafe, and whether an error outcome can hide a committed side effect.

Before M1, resolve the storage root protocol, canonical format, supported host profile, and receipt lifetime. Before M2, resolve canonical conflict encoding, proposal dependency handling, and acceptance token framing. Before M3, freeze the supported Git projection and conversion loss report. Later decisions MUST NOT silently weaken earlier published guarantees.

Formal proofs establish the specified rules under their assumptions. User studies, workflow trials, benchmarks, fault injection, and security review address different questions and remain necessary.

## 21. Design references

Jujutsu's operation log records repository views and supports restoration; it is a precedent for separating repository operations from content ancestry, not proof evidence for this design. [Jujutsu operation log](https://github.com/jj-vcs/jj/blob/main/docs/operation-log.md)

Patch theory studies algebraic models of edits and merging. A patch-based replacement for the initial snapshot merge policy would need its own representation, laws, complexity analysis, and Rust correspondence. It is intentionally a separate research decision. [A Categorical Theory of Patches](https://arxiv.org/abs/1311.3903)

The local [Verified Diff/Patch specification](verified-diff-patch-spec.md) and [first tool development plan](first-tool-plan.md) describe the related Lean/Rust development approach. Their implementation work and evidence remain scoped to that tool.
