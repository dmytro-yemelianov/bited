# MVCK implementation roadmap

- **Version:** 0.1.0
- **Status:** Planned work packages and acceptance gates

The research track preserves the published codec contracts and establishes new
claims incrementally. No proposed cursor/parser theorem belongs in current
`verification/coverage.json` until its implementation and proof exist.

## Phase gates

| Phase | Work package | Acceptance gate |
|---|---|---|
| 0 Research | D1 survey, candidate selection and pilot protocol | Reviewed primary-source survey; frozen pilot tasks and measurement fields |
| 1 Binary core | Repair baseline evidence; implement bounded cursor | CUR-01–CUR-10, independent fixtures, source extraction and target checks pass |
| 2 Registry | Implement local record validation and evidence admission | Candidate/qualified distinction, digest/semantic checks and rejection cases pass |
| 3 Composition | Frame and tagged-record adapters; reviewed manual graphs | FRM/CMP obligations, source linkage and measured A–D tasks complete |
| 4 Transfer and specialization | Three applications, held-out task and E4 arms | Unseen-domain results and specialization tradeoffs reported |
| 5 Maintenance and economics | E6 packets, amortized/marginal cost analysis and D7 | Adopt/narrow/reject decision with uncertainty and failed attempts included |

Phase 0 protocol work can proceed alongside baseline correction. Freeze the
kernel and evaluation requirements before a held-out application is exposed.
Automated discovery waits for the manual-value gate in [the protocol](experiments.md).

## Baseline evidence corrections

| ID | Change | Completion evidence |
|---|---|---|
| BASE-01 | Separate preliminary u64 fast-path reads from scan consumption in the resource model | Source-access accounting covers both branches, including 12 reads on a ten-byte fallback, and resource claims/limitations agree |
| BASE-02 | Reject or explicitly record effective benchmark profile overrides | Bench/release overflow checks, optimization, LTO and other claimed flags match actual compiler invocations |
| BASE-03 | Isolate execution of untrusted PR and experimental code from persistent CI state | Reviewed runner policy and execution configuration prevent reuse of compromised workers/state |

BASE-01 is required before reusing a source-access bound. BASE-02 is required
before accepting comparative performance evidence. BASE-03 is required before
running untrusted contributor or discovery-generated code on shared infrastructure.
BASE-01 now has the compiled conservative profile and a 66,817-input instrumented
check. BASE-02 has a shared settings guard and ten regression tests. BASE-03 remains
an infrastructure work item; these changes do not establish runner isolation.

## Cursor implementation sequence

1. Add independent list/Nat cursor semantics and new fixtures. Freeze offsets,
   rollback and arithmetic contracts from [binary-core.md](binary-core.md).
2. Implement `Cursor` in `src/cursor.rs`, export its explicit types/methods, and keep
   all existing APIs and original fixture bytes unchanged. Use safe borrowed slices.
3. Extend pinned extraction roots for all new explicit methods. Regenerate model
   files with the existing toolchain; generated files must remain machine-produced.
4. Prove the CUR obligations in proposed `Bited.Reference.Cursor` and
   `Bited.Refinement.Cursor` modules, splitting helpers when useful. These module
   names identify planned destinations, not existing proof artifacts.
5. Add property/state-sequence tests, independent differential cases and fuzz
   operations. Execute host debug/release and 32-bit WASI tests; compile RISC-V.
6. Extend the public import, theorem/axiom inventory, source-access accounting and
   package checks. Run the complete verification gate before updating proof status.

Public API and proof package versions ship together under the existing release
policy. Source changes and new artifacts require refreshed sidecars; a historical
0.1.1 success report cannot qualify a changed implementation.

## Registry and composition sequence

Use the checked-in schema and candidate records as the first validator fixtures.
Validate structural constraints, required evidence, exact file digests, statement
identities, path containment and target claims. Add negative cases for semantic
policy mismatch, stale implementation/model, changed statements, unsupported
targets, missing reports, disallowed axioms and reference-only resource evidence.

After the cursor gate, create the experimental parser package and an independent
Lean reference for frame/record parsing. Configure a separate pinned extraction
profile for adapter entry points and namespace, preserving generated model identity.
Implement and prove FRM/CMP obligations. Register manual composition records with
all edge obligations resolved before implementing semantic matching automation.

Keep the root codec free of message-format policy. Application maximums and the
frame/record format live in the adapter. Extend extraction/report inventory tooling
to cover the experimental package rather than implicitly claiming the root crate's
proofs cover its source.

## Required artifacts per completed work package

Record source and contract digests; exact changed clauses; reused/new obligation
ledger; assumptions and target profile; theorem statements and axiom closure;
regeneration/replay results; test/fuzz failures; raw timing samples; engineering,
AI and review cost; and acceptance outcome. Failed candidates retain these records.

Development 0.2.0 implements all eight cursor methods and CUR-01–CUR-10, including
metered source byte-read composition with result erasure. A local cursor/offset
pilot exposed and recovered inlining overhead; longer samples did not confirm
the initial noisy noncanonical-header penalty. Registry records remain candidates pending admission and
registry admission remains pending. The separately extracted frame/record package now has
functional, rollback, extent and byte-read composition proofs. Matched timing pilots
retain initial failures and remaining error-path costs. The next gate is independent
specification review and controlled baseline/cost measurement before held-out transfer;
no economic finding or automated discovery capability is established.
