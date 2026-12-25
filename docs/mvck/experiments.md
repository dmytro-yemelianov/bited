# MVCK experimental protocol

- **Version:** 0.1.0
- **Status:** Proposed protocol; prospective outcomes remain unmeasured

The unit of evaluation is a component task with independently reviewed behavioral
requirements and a fixed acceptance oracle. Economic comparisons concern the cost
of delivering the same required guarantees. Runtime comparisons separately state
differences in validation work and error contracts.

## Comparison groups

| Group | Available starting material |
|---|---|
| A Independent implementation | Task specification and common toolchain; no reusable implementation or kernel proofs |
| B Conventional reusable library | A pinned conventional library and documentation; no MVCK formal contract or proofs |
| C Formally specified shared kernel | Pinned shared implementation and reviewed formal specification; no supplied correctness or composition proofs |
| D Verified kernel and composition evidence | Pinned implementation, specification, refinement proofs and applicable prior composition evidence |

Record the actual library selected for B before execution and pin its version.
For codec timing, the existing leb128/integer-encoding comparison is useful prior
evidence; it does not substitute for these engineering-cost comparison groups.

Use a common behavioral acceptance gate and, for formal comparisons, the same
required theorem obligations. Groups A–C must pay for any missing proofs needed
to reach that gate. A task that reaches only a testing gate is reported separately
and cannot count as a cheaper delivery of the formal guarantee. Tasks that exceed
their budget remain censored/failed outcomes rather than disappearing from cost
statistics.

## Controls and run records

Before exposing a task, freeze its requirement clauses, test oracle, permitted
dependencies, target profile, performance budget, stopping rules, human/AI effort
limits and analysis plan. These fields are required in a run record; missing values
make a run exploratory. A pilot may set numeric thresholds and sample sizes, but
its tasks and data are excluded from confirmatory evaluation.

Run records must include task/group IDs; source and specification digests; model
provider/version; prompts, sampling parameters and tool access; input/output token
and monetary budgets; human active minutes by activity; unattended compute time;
retries and failures; proof-check time; compiler/Lean/extractor versions; exact
dependency/profile settings; outcome and artifact digests. Record unavailable
provider/model identity and narrow the reproducibility claim accordingly.

Use independent operators or fresh isolated agent contexts. Counterbalance task
order where learning cannot be eliminated; do not let later groups inherit private
solutions from earlier groups. Separate authoring and independent specification
review effort. Match compute budgets across groups and report actual usage.

## Experiments

| Experiment | Procedure | Required result |
|---|---|---|
| E1 Minimal binary core | Add the bounded cursor; compare shared u64 machinery against direct width-specific alternatives | Complete CUR obligations, behavior equality, state/resource measurements and cost log |
| E2 Compositional parser | Build frame and tagged-record parsers in A–D; freeze common acceptance requirements | FRM/CMP proofs, integration effort, new/reused obligation ledger and performance |
| E3 Cross-domain reuse | Use the same frozen kernels in protocol framing, file-record parsing and streaming-data decoding tasks | Three distinct consumers, adaptation costs and new integration obligations |
| E4 Verified specialization | Compare a generic implementation, manual specialization and, later, generated specialization under a common contract | Separate result-equivalence and resource proofs, timings, code size and generation/repair costs |
| E5 Automated discovery | Give agents independent implementations after the manual-value gate; compare discovered and manually designed abstractions | Discovery cost, semantic review, failed candidates and unseen-application results |
| E6 Proof maintenance | Apply frozen change packets to each relevant group and dependent consumer | Breakage, detection, repair, requalification and invalidated-consumer costs |

At least one of the three E3 applications must be selected and kept hidden by an
independent evaluator before kernel freeze. Its requirements, fixtures and expected
solution stay outside discovery/design prompts. Freeze digests in a sealed evaluator
record. No application used to design the kernel counts as held-out evidence.
Examples in the current crate are training material, not three independent domains.

If a held-out task requires kernel changes, record the attempt as an adaptation
failure or partial success under the original freeze. Evaluate a revised kernel
on a new held-out task; do not relabel the exposed task as unseen.

E4 begins with scalar specialization. Add monomorphization, partial evaluation,
compile-time generation, SIMD, layout and cache-aware variants only as explicit
experimental arms with their own targets and trust assumptions. Report specialized
implementations that outperform a reusable abstraction and unsuccessful attempts
to recover its overhead. Existing manual bited timings are historical evidence,
with the CPU and workload limits in [the performance report](../../verification/performance/RESULTS.md).

## Metrics and cost accounting

Freeze a reviewed ledger of required behavioral clauses and proof obligations
before implementation. Count each item once regardless of how many theorem files,
helper lemmas or implementation functions discharge it. Record splits/merges with
a mapping to the original ledger to prevent denominator changes after results.

| Metric | Operational definition |
|---|---|
| Kernel reuse rate | Applicable requirement clauses implemented using an unchanged admitted kernel / all applicable clauses; record applicability decisions |
| Proof reuse rate | Required obligations discharged by unchanged prior evidence plus a checked applicability step / all required obligations; adaptation lemmas count as new work |
| Composition overhead | Integration, compatibility review, adapter proof and qualification effort, reported separately from kernel creation |
| Trusted core size | Inventoried logical axioms, primitive models, translation/checking tools and compiler/runtime assumptions, with code/semantic complexity where measurable |
| Specialization overhead | Runtime ratio `specialized / generic - 1`, code-size change and specialization/proof-repair effort, per workload/target |
| Proof maintenance cost | Active repair/review effort, compute, broken obligations and affected-consumer requalification per change packet |
| Semantic coverage | Required clauses with reviewed explicit contracts / all required clauses; report proved coverage separately |
| Cross-domain transfer | Success at the fixed gate, unchanged-kernel reuse, new obligations and adaptation cost on each unseen domain |

For every task, report marginal cost as integration + new specification + new
proofs + validation + review + required qualification. Keep human hours, tokens,
compute hours and money as separate measures. Convert them into a monetary total
only with recorded rates and sensitivity analysis.

For N consumers, total cost includes discovery, kernel creation/verification,
all consumer marginal costs and all maintenance. Report both the upfront cost and
the amortized cost per accepted consumer. Estimate a break-even consumer count
only when observations support it; retain a no-break-even outcome.

Source size, proof-source size and primitive counts are descriptive dimensions.
Zero runtime dependencies do not imply zero verification or toolchain trust.
State-space descriptions distinguish representation capacity from reachable states.
No single line-count or reused-code percentage defines practical minimality.

## Performance and correctness measurements

Check behavior against independent oracles before timing. Record policy, malformed
input semantics and output atomicity for every participant. Pin compiler flags,
target, CPU, binary/source digests, datasets, seed, cache procedure, repetition count
and invocation. Reject or explicitly record profile/environment overrides.

Retain raw samples and paired comparisons where runs are paired. Report uncertainty,
noise and failures; determine repetitions from the pilot before confirmatory runs.
Measure complete consumer code size when inlining moves code into callers. Logical
consumption, source accesses and processor loads are separate quantities. Target
execution, source refinement and compiler correctness retain separate claim levels.

## Maintenance change packets

| Packet | Controlled change | Expected assessment |
|---|---|---|
| Implementation | Equivalent loop/fast-path change | Outcome proofs may transport; access/resource proofs need independent checking |
| Specification | Change a decoding policy, error or cursor atomicity rule | New contract identity, affected consumers and revised obligations |
| Dependency | Upgrade one pinned Lean/Aeneas/Charon/compiler input | Extraction/proof breakage and full repair/requalification effort |
| Architecture | Move a recorded configuration to 32-bit usize or a second architecture | Conversion behavior, target assumptions and missing formal coverage |

Apply packets separately before studying interactions. Freeze their exact diffs,
expected changed clauses and budget in evaluator records. Record time from change
to detection and from detection to accepted repair. A fresh proof build that still
checks an old specification is not detection of a missed semantic requirement.

## Falsification and decision rules

Predeclare task-specific economic and performance margins after the pilot and
before confirmatory runs. Evaluate D against both A and B, and use C to separate
the value of a formal specification from supplied reusable proofs.

Narrow or reject the hypothesis where total or marginal complexity/cost rises,
composition proofs exceed independent verification cost, unacceptable performance
cannot be recovered within budget, held-out transfer fails, maintenance costs grow
disproportionately, abstractions omit domain constraints, or trust assumptions grow
without a measured compensating benefit. Report each boundary by task family.

The manual-value gate for E5 requires accepted E2 compositions, an E3 held-out
success with unchanged kernels, and lower observed marginal cost for D against B
at equal guarantees under the preregistered decision rule. If uncertainty or
incomplete samples prevent the comparison, record the result as inconclusive and
continue manual evaluation rather than start automated discovery.
