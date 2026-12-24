# Request for independent MVCK review and task selection

**External disposition: not reviewed.** Separate AI-context reviews have since
returned scoped contract and sealed-gate acceptance, recorded in the
[preparation guide](controlled-study.md). This original request is still ready for
external handoff; it has not been sent. The guide distinguishes the baseline
snapshot, later pilot kernel freeze and unfinished study protocol.

## Review scope

Review the exact archived source, not a later checkout. Record reviewer identity,
conflicts and prior exposure. A kernel/parser author cannot fill the independent
review role. Cite file/declaration identities and record each blocking or
nonblocking finding with its resolution.

1. Do the byte, decoding, cursor and parser definitions capture intended behavior,
   including malformed/noncanonical inputs, error precedence, absolute versus
   relative offsets, rollback, payload limits and target-size conversion?
2. Do exported theorem statements establish those requirements rather than merely
   restating executable references? Are missing clauses explicit?
3. Does the pinned extraction and declaration correspondence link the supplied
   Rust implementation to the proved model? Review parser dependency matching,
   primitive models, generated artifacts and the applicability of normalized
   packet manifests.
4. Are logical axioms, translator/compiler assumptions, finite word sizes,
   supported targets and unreachable-panic arguments explicit and adequate?
5. Does metered accounting describe source byte reads, with erasure/linkage and
   composition obligations, without implying CPU-load or constant-time guarantees?
6. Do A–D disclosure boundaries and equal acceptance obligations isolate the
   intended comparison? C/D must start with identical runtime behavior. Does B
   provide a reasonable conventional baseline for the selected task?

The full verification report records a formal `aarch64-apple-darwin` extraction
profile and separate execution/compile checks for other targets. Do not extend
formal coverage to those targets from a passing test alone. Registry candidates
and `release_ready=false` retain their current status during review.

## Independently selected task

Select an application outside the kernel/parser design examples. State its domain,
selection method and prior exposure in a private evaluator record. Preserve
requirements, fixtures, acceptance oracle, required theorem ledger, target/profile
and expected constraints before the final kernel/protocol freeze. Do not choose a
task merely because an existing parser already solves it.

Prepare a sealed bundle and return only its SHA-256 commitment plus separate gate
and ledger digests to the study coordinator. Keep the content out of the designer
conversation. Record selection/freeze chronology and custody: a digest alone does
not establish concealment or when selection happened. Evaluate changes needed
after exposure against the original freeze; a changed kernel requires another
unseen task for a new confirmatory claim.

## Return record

Provide reviewer and selector identities; independence/conflict attestations;
baseline and reviewed-specification digests; findings and unresolved blockers;
accept/revise/reject disposition; comparator-suitability rationale; sealed-task,
gate and ledger digests; selection/freeze chronology; and any scope restrictions.
No acceptance is presumed if fields are absent. Keep private task content separate.

The operator must then complete model/metering, equal budgets, isolation, sampling,
stopping and analysis rules in the draft plan. A pilot result is exploratory; a
single successful task cannot establish general reuse economics.
