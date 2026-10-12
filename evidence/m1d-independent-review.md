# M1d independent review

Date: 2026-10-12

## Scope and result

Independent review of the complete M1d delta from `m1c` through the current finalized-encoding worktree state. This covered strict plan validation, storage admission, payload spooling, finalized header/digest encoding, detached policy metadata, reviewed propositions and bindings, generated and shared fixtures, native tests, mutation wiring, and the M1d ADR.

**Result: pass; no blocking findings.** The milestone remains open: the full historical mutation/evidence run was not executed by this reviewer and had not yet been completed at review time.

## Findings

No severity-1 or severity-2 finding was identified.

The final encoder takes only the private `ValidatedPlan` bound to immutable source, target, and span slices. It reruns admission against its actual output slice, spools the payload, invokes the provider in source/target/exact-payload order, and writes the header only after all three provider calls return. The refinement relates successful bytes to `Plan.lower digest ... .encode`, keeps the suffix frame, and gives exact admission errors without a provider premise. The explicit provider WP premise includes normal return and equality to the chosen mathematical digest; it deliberately does not claim SHA-256 correctness. The panic test confirms that an interrupted provider leaves the zeroed, non-final header staging for the caller to discard.

The VDP1 fixed bytes, all four little-endian length fields, all three complete 32-byte digest fields, payload range `[144, total)`, and retained payload bytes are covered by the extracted proof and native checks. `Encoded` carries only the exact `Storage` and the original caller policy label; policy is not placed on the wire and no provenance or optimality claim is made. `EncodedPolicy`, the success/refinement/rejection statements, and their `Contract.lean` bindings prevent these claims from being silently weakened.

Nonblocking observation: the Lean build reports existing linter warnings for unused simp/tactic arguments in encoding/spool/finalization files. They do not introduce axioms or affect the successful kernel audit, but may be cleaned up in ordinary maintenance.

## Independently executed checks

All commands below ran in a disposable copy created with `tools.mutations.snapshot`, rooted at `/tmp/m1d-review.fee2RS`; no production source or generated file was changed by the review.

* `cargo xtask test` — passed. The workspace ran 21 Rust tests, including six encoding tests. The private header test varied all 96 digest bytes and checked full-width length fields and the output suffix.
* `cargo xtask verify` — passed. It regenerated and compared extraction, rebuilt Lean, checked fixture freshness and the reviewed theorem map, then reported all 40 project modules imported and 5,568 declarations using only `propext`, `Classical.choice`, and `Quot.sound`.
* A targeted public-statement mutation was independently exercised: adding `∧ False` to `Statements.EncodeSuccess` made `lake build VerifiedDiff.Contract` fail at `Contract.lean:161`, where the public `encode_success` no longer inhabited the reviewed statement. Restoring the statement made the same command pass. This establishes that the contract binding rejects a false, unsatisfiable reviewed claim.

## Evidence limitations and follow-up

I reviewed the current implementation and formal artifacts directly, rather than relying on the author report. I did not rerun the complete historical mutation suite or `cargo xtask evidence`; those are still required before closure. The author was independently pre-testing the nine finalization mutants while this review ran; their final result must be recorded by the full evidence gate. At the time of the initial review, it followed the complete encoder and all-digest-byte native test; later changes were limited to reviewed proof-script hardening, gate metadata, and documentation, not Rust, specifications, refinements, or public theorem statements.

## Finalization-proof hardening re-review

Re-reviewed 2026-10-12 after the finalization mutation pre-test exposed an
elaboration-depth failure for the shifted payload-view mutant. The scoped
`maxRecDepth 4096`, the local slice-length arithmetic fact, and the separated
private-field unfolding in `Refinement/Finalize.lean` do not alter the theorem
statement, Rust extraction, assumptions, provider contract, or public API.
They make the existing byte/policy obligations reachable for the intended
mutants. In a fresh disposable snapshot, `lake build
VerifiedDiff.Refinement.Finalize` passed.

I also independently exercised the newly wired vacuity mutation: adding a
`False` hypothesis to public `encode_success` made `lake build` fail at
`Contract.lean:161`, with the public theorem having type `False → ...` rather
than `Statements.EncodeSuccess`. After restoration, `lake build
VerifiedDiff.Contract` passed. This confirms the new full-gate mutation tests
the intended vacuous-guarantee regression.

A second proof-only re-review covered the final header-composition tactic
ordering. The composition theorem is now attempted only after the actual
header rewrite succeeds. This preserves the clean proof and leaves a swapped
digest as a false byte-equality obligation, instead of asking definitional
equality to expand it until the heartbeat limit. It changes neither the
theorem nor its assumptions; the reported digest-order mutant now rejects with
an unsolved semantic goal.

## Final signoff

The final gate and ADR delta was re-reviewed on 2026-10-12. The nine
finalization mutants and restored controls report 42 selected successful
pre-test steps with 18 required semantic/native rejections; earlier
depth/heartbeat failures are explicitly excluded. `PENDING_OBLIGATIONS` is
empty only because the implementation, fixtures, reviewed statements and
isolated mutation evidence are present. This is consistent with the remaining
requirement for a full historical `cargo xtask evidence` run before milestone
closure. No blocking finding was introduced by the final gate/documentation
updates. The review is suitable for pinning now.

## Mutation-log integrity re-review

Re-reviewed 2026-10-12 after the first full-evidence attempt found two
historical mutation cases named `error-kind`. Their log path collision could
overwrite normalization evidence while leaving its old record hash in place.
The attempt was stopped without a closure record, and its artifacts were
preserved outside the final evidence location. The DP case is now uniquely
named `diff-error-kind`, and the mutation command rejects any duplicate step
name before it starts a subprocess or writes a log. This is a narrow
evidence-gate repair: it changes no Rust, Lean specification, theorem,
fixture, or mutation semantics. The existing implementation is sufficient to
prevent the observed overwrite class for all subsequently recorded steps. Full
evidence must be restarted from a clean mutation-log directory; no prior run
is used as milestone evidence.

