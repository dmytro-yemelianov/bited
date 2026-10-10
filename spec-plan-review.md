# Specification and plan review

Four sequential review passes revised the [specification](verified-diff-patch-spec.md) and [implementation plan](first-tool-plan.md). The specification is now `0.1.1-draft`. These were document and algorithm-contract reviews by the same assistant; the independent review required to close an implemented milestone remains a separate gate.

## Pass one Semantic contracts

| Finding | Consequence | Draft correction |
| --- | --- | --- |
| The diff equations conflated a total mathematical function with a runtime operation that can exhaust its budget. | A failed invocation had no script to which the stated equations could apply. | Section 3.3 distinguishes mathematical semantics, successful runtime results and sufficient-resource success/termination. Optimality quantifies over all semantic competitors, independently of runtime quotas. |
| Successful-result properties alone admit an implementation that always rejects. | Proof checking could succeed without proving useful execution. | Sections 3.3 and 10.5 require success theorems, typed rejection and satisfiable admission conditions. M0 includes an always-error mutation and checked witnesses for valid cases. |
| Canonical encoding was stated for an operation program without its header identities. | Identical operations on different source values can encode different digest fields. | Section 3.5 makes canonical encoding a property of the complete normalized `PatchDocument`. |
| The refinement requirements left error and mutable-state correspondence implicit. | A proof could miss incorrect cursors, output lengths, partial writes or panic behavior. | Section 10.5 specifies abstraction relations, enforced representation preconditions, typed errors versus execution failure, output frames and dependency coverage. |

## Pass two Streaming and state transitions

| Finding | Consequence | Draft correction |
| --- | --- | --- |
| The lifecycle placed validation before staging, while streaming validation finishes after bytes have been written privately. | Implementers could confuse a checked plan/header with a validated final artifact. | Section 6.1 introduces `PlanValidated`, tentative `HeaderAccepted`, and final `Validated` with separate diff and streaming-apply paths. |
| An owning `PatchDocument` was the only explicit parse representation. | A straightforward implementation could collect all ADD bytes and violate the streaming memory contract. | Section 8.4 requires an incremental bounded parser and chunk-partition equivalence with the semantic document. It binds execution and validation to the same observed bytes. |
| The API reported work only for `Yield`, and cumulative grants, zero fuel and cleanup were underspecified. | Completion/error work could escape the ledger, calls could exceed remaining allowance, or slices could yield indefinitely. | Sections 5.3 and 11.3 require a report for every normal outcome, reservation before dispatch, progress conditions, exhaustion and cleanup reserves. |
| Cancellation and identifier reuse were not fully specified at commit. | A late cancellation could promise rollback while publication was in flight; wrapped identities could revive stale messages. | Sections 5.2 and 6.1 specify checked identity advancement, single-use commit authorization, the cancellation cutoff, duplicate-event handling and ambiguous outcomes. |

## Pass three Implementation order and proof evidence

| Finding | Consequence | Draft correction |
| --- | --- | --- |
| Task 1 required Lean proof checking before Task 2 created the Lake workspace. | The plan's first gate was not executable in order. | A minimal Task 0 now establishes the workspace and pinned tools before semantic work. |
| Matching source revisions alone did not ensure matching covered code, and verification steps did not explicitly reject every stale/missing artifact. | Different features, pointer widths or cached proof objects could support an incorrect coverage claim. | Sections 10.5 and 17.1 require effective configuration correspondence, fresh extraction comparison, project proof rebuilding, module/axiom audits and required proof-map coverage. |
| DP was both the first implementation and the stated small-input test oracle. | Its tests could compare the implementation with itself. | Section 14.1 and M1 require an independent exhaustive-subsequence LCS oracle for DP, then DP for Myers. |
| Plan checking, bounded execution, safe publication and detached evidence appeared in milestones later than the first useful/verified release needed them. | An earlier release could omit mandatory dependencies. | Section 17.2 and the plan align M1's complete development slice, M2's planned byte release, and the later expansion of hosting/distribution. |
| `--require-proof` did not define how much of the requested operation had to be covered. | A proved helper or untrusted sidecar might be mistaken for evidence for the whole operation. | Section 12 requires coverage of the invoked computational pipeline, bound to the running build, with remaining host/compiler/provider assumptions stated. |

## Pass four Adversarial examples and regression review

A temporary Python interpretation of the stated DP and Myers policies checked every pair of binary sequences of length zero through seven. Minimum cost was checked independently by enumerating subsequences and finding the longest common subsequence. The observed results were:

```text
65,025 input pairs
DP and Myers costs matched the independent subsequence oracle on every pair
Both policies reconstructed the target on every pair
37,356 pairs had different DP and Myers scripts
```

Different scripts across those policy IDs are permitted. A separate counterexample exposed a policy-preservation gap in the optimization rules:

```text
source: ab
target: bb
full dp-delete-first-v1: Delete 1; Keep 1; Insert "b"
suffix-first trimming:  Delete 1; Insert "b"; Keep 1
cost of both scripts: 2
```

Section 7.4 now requires an optimization to preserve the existing policy's normalized script or use a distinct policy ID. The plan retains this counterexample as a future regression fixture.

This pass also checked the revised fuel rule against repeated oversized requests, resulting in explicit reservation from the remaining job allowance before dispatch. It aligned codec/application notation with the mathematical-versus-runtime distinction introduced in pass one, and added checks that theorem preconditions admit useful inputs.

Arithmetic checks confirmed the original VDP1 header fields cover exactly 144 bytes without gaps or overlaps, the `ABC -> AXC` example has a 37-byte payload, and the binary input-pair count is 65,025. These values required no correction.

The probes test interpretations of the draft contracts. They are neither production Rust tests nor Lean proofs, and do not close any implementation milestone. The final document checks covered code fences, local links, whitespace changes, lifecycle/API terminology and milestone dependencies.

## Remaining implementation gates

M0 remains unimplemented. Its first tasks establish the workspace, define the executable byte contract and demonstrate extraction of the actual chosen Rust representation. The contract must be feasible for both the safe Rust implementation and its pinned extraction toolchain.

Exact theorem names, the concrete patch-operation representation and M0 error precedence are outputs of those tasks. Subsequent implementation must establish streaming correspondence, the resource cost model and platform publication behavior through the gates already listed; this review does not supply those proofs or measurements.

## Review baseline

The reviewed input files were untracked workspace documents. Their pre-review SHA-256 identities were:

```text
verified-diff-patch-spec.md
04d14ebe90862d15536892536de7380edfd3583d005e60b48e3636e5ec9d2c7c

first-tool-plan.md
5d5fcbabff0aeea08b3ce436bdd9d13ea4366d9836e3a2d3c90dd0af36b6d26c
```
