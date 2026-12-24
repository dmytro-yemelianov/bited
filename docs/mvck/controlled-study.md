# Controlled reuse study: preparation and handoff

The A–D starting packets are prepared and compile-checked. Separate AI contexts
have now reviewed the frozen kernel contracts, selected and sealed a new task,
and reviewed its gate. No participant has received the task and no engineering-cost
observation exists. This is preparation for the [experimental protocol](experiments.md),
not a completed E2/E3 experiment or external human qualification.

Study records named below live in `verification/mvck/study/`. They are kept private
and are not distributed with this repository or its packages; commands that read
them need a private copy at that path.

The active record (`active.json`) now selects
plan v4 (`plan-v4.json`) and
treatments v2 (`treatments-v2.json`). The user selected
preparation without API spending. Four separate preview exports (`packet-exports-v2.json`)
are available; no participant has been launched.

The [offline executor rehearsal](executor-rehearsal.md) now tests per-container
filesystem/network/resource boundaries and teardown with public synthetic probes.
It leaves full AI execution and the frozen macOS formal profile unqualified.

## Review-stage results

| Item | Recorded result |
|---|---|
| Frozen contracts | Scoped acceptance (`independent-review.json`); no concrete correctness blocker found by the static review |
| New task | Opaque commitment (`sealed-task-commitment.json`); contents remain outside the designer conversation |
| Task gate | Accepted by the other AI reviewer (`sealed-gate-review.json`); detailed findings remain private |
| Kernel candidate | Pilot artifact freeze (`kernel-freeze.json`), after task selection; study protocol remains draft |
| Comparator B | Packet review (`replacement-b-packet-review.json`) and offline release check (`replacement-b-preparation.json`); exact replacement source/configuration prepared; task-specific proofs remain future B work |
| Command isolation | Synthetic Linux rehearsal (`runner-qualification-v2.json`) passed; full agent/runtime qualification remains open |

The reviewers used fresh conversations but share the OS/filesystem. These results
do not attest enforced isolation, external timestamping or human independence.
The contract reviewer inspected source, reference/refinement statements and archived
checks; it did not perform a new Lean replay. The custody check (`custody-check.json`)
records hash-only checks and durable private copies. A mistaken gate-file locator
was corrected by reproducing the original preimage; original task bytes and digests
were preserved. The designer model has seen opaque metadata, not the task contents.

The original evaluator handoff remains the immutable **pre-review** packet. It does
not contain these later reports or the updated draft plan. Its digest and checks
still describe that original packet, not a completed or preregistered study.

The historical v1 B preview contains `leb128` 0.2.5 and is unsuitable for the sealed
task. V2 replaces it with `nom` 8.0.0, defaults disabled and explicit `std`, plus
`memchr` 2.5.0. Both pinned archives are vendored, with registry checksums and an
exact two-package runtime lock. The pin rationale (`replacement-b-pin-rationale.json`)
uses the direct package's reviewed upstream lockfile for reproducibility; it makes
no latest-version or optimal-performance claim. A/C/D packet bytes are unchanged.

Generic library identities were disclosed only after both agents judged them
non-revealing. The task, fixtures, oracle and task-specific adapter rationale remain
private. The first alternative candidate was rejected for a material semantic
mismatch; lack of pre-existing proofs was not itself grounds for rejection.
Translation support for the chosen library is still unknown and must be measured
with new adapters/proofs as B work, rather than treated as supplied evidence.

The sole build script is the reviewed `memchr` script. Its exact source hash and
one setup compile were recorded in the approval (`replacement-b-build-approval.json`)
and preparation log. Cargo/rustc 1.88.0, `aarch64-apple-darwin`, release overflow
checks, empty rustflags, selected features and dependency edges were verified.
Compilation used offline vendoring and a controlled Cargo environment without
inherited compiler wrappers or user Cargo configuration. This setup check does
not qualify executor isolation or prove any new task implementation.

## Baseline identity

The snapshot descriptor (`baseline-snapshot.json`)
identifies the archived development 0.2.0 implementation and its verification
evidence. Its content identifier is
`788d34424b27549eee1ced431fbfcc1e36680165ff4941c8f8f05473ef512253`.
The parent source commit is `9d4a6991d0eb19988a6768657a1f5146aba589cc`, with a dirty
working tree. `release_ready` is false. Source identity comes from archive digests,
not from treating that parent commit as the complete implementation.

This snapshot preserves previously checked artifacts. It does not freeze the
current working tree or itself establish independent review or task concealment.
The later pilot kernel freeze references the same artifact bytes and records task
selection before that freeze. The study protocol is still unfrozen. Any revised
implementation or contract needs a new qualified snapshot and packets; preserve
the original attempt and do not relabel an exposed task as unseen for a revision.

The local content-addressed store is `experiments/mvck/study/artifacts/`. It is
ignored by Git and survives `cargo clean`; descriptors alone are insufficient to
reproduce the packets. Preserve and transfer the store with the descriptors to
the evaluator. Hash checks establish content identity, not authorship or independence.

The original evaluator archive is retained for historical replay:

```sh
python3 scripts/mvck-handoff verify experiments/mvck/study/artifacts/mvck-evaluator-788d3442.tar.gz --sha256 e8b0772c1d057d1d3ee72ca3de733a89ec3ece008f61ce27eaf945bd2c95806d
```

Its verifier checks packet derivation, source identity, exact member inventory
and report applicability using Python alone. It can run from the archive's `packet/`
directory on another machine without this checkout. Public toolchains and their
dependency caches are not bundled. Give this archive only to the evaluator: it
contains all four historical treatments and is unsuitable as a participant
workspace. Use the v2 individual exports for current preparation. The legacy
`mvck-handoff export` does not assemble an active v2 evaluator bundle.

## Prepared treatments

| Group | Starting material |
|---|---|
| A | Empty task crate and common Rust/Lean toolchain |
| B | A plus the pinned, vendored `nom` 8.0.0 / `memchr` 2.5.0 closure and offline registry configuration |
| C | Common scaffold, bited/cursor/prior parser Rust source and five formal definition modules; supplied proofs removed |
| D | Identical C runtime plus the archived Lean proof modules and source-extraction configuration |

Treatment descriptors (`treatments-v2.json`) inventory
every packet member. A and B receive no MVCK implementation or specifications.
C and D include the same prior frame/record implementations, so those components
cannot serve as unseen tasks. C retains formal definitions and reference behavior;
D adds the existing theorem and refinement evidence.

The export recipe is deliberately pinned to the current five definition modules.
It rejects unreviewed Bited imports and definitions interleaved after theorem
declarations. This is not a general Lean proof-removal tool. Both runtime manifests
omit development-only dependencies, targets and publication metadata. Rust source
bytes are preserved, C/D manifests match, and extraction applicability is checked
again inside the D packet.

The replacement builder derives B from the frozen A scaffold and exact source
archives; checks reject extra implementation, source/lock substitutions, changed
features and changes to A/C/D. The empty task library remains unchanged. Cargo
metadata resolves the graph without running build scripts; an exact approval is
required before the scaffold compile path. Keep tool limitations separate from
evidence about reuse economics.

## Reproduce preparation checks

From the repository root:

```sh
python3 scripts/mvck-replacement check verification/mvck/study/treatments-v2.json
python3 scripts/test_mvck_replacement.py
python3 scripts/test_mvck_pilot.py
python3 scripts/mvck-pilot assess
python3 scripts/mvck-pilot export --group B --output /tmp/mvck-B-preview.tar
```

Export paths must be new; the command never overwrites an existing packet.
`assess` checks active plan, packet, compiler/build evidence and frozen-kernel/task
references. It deliberately exits 2 while trial prerequisites remain incomplete.
It cannot authenticate independence, prove isolation, approve spending or launch
participants. The current active mode permits preparation only.

The v1 smoke evidence checked all four original Rust scaffolds, C definition modules,
D extraction applicability and the full D Lean build. V2 reuses unchanged A/C/D
evidence and adds the reviewed B `cargo check --locked --offline --release --lib`
result. Those setup checks are not participant engineering costs. Preparation and
review effort was not metered and must not be counted as zero.

For another B preparation, pass
`verification/mvck/study/replacement-b-input-reproducible.json` to
`scripts/mvck-replacement prepare`, with the v1 base descriptor and a new output
descriptor. This input references durable source blobs; the original reviewed
input retains its historical temporary paths. A new descriptor needs its own
exact approval/report before compilation; no existing descriptor is overwritten.

The `snapshot` command requires source inputs to still match a successful full
verification report. For another preparation, use `prepare SNAPSHOT_JSON
--conventional-crate PATH --output NEW_DIRECTORY`; pass the canonical snapshot
record from `artifacts/snapshots/`, not the enclosing descriptor. Existing study
descriptors are never overwritten by this command.

## Independent handoff and final freeze

Send the [review request](review-request.md), the archived baseline and descriptors
to an evaluator who did not design the kernels or parsers. No message has been
sent automatically. Keep private task requirements, fixtures, solution, acceptance
gate and obligation ledger outside this repository and the designer conversation.
Return opaque digests and the review disposition; expose task requirements only
to authorized participants after preregistration.

The active draft plan (`plan-v4.json`) references the AI contract
review, opaque task/gate/ledger commitments and pilot kernel freeze. Broader
independence qualification, task execution qualification, model identity, metering, sampling
configuration, monetary cap, isolation and analysis rule remain incomplete.
Token/time caps are proposals, not authorization to spend.
Choose task families, repetitions, task order, performance/economic margins and
the primary cost measure before recording a decision rule. A pilot may calibrate
these choices; its data cannot later become confirmatory evidence.

Fresh sessions need enforced boundaries: each participant sees only its packet,
the same task requirements and allowed public dependencies. Deny access to the
root working tree, repository history, sibling packets, the designer conversation,
the global codebase graph and evaluator-only files. Share no Bited build products
with A–C. Packet layout and this host's smoke checks do not provide that isolation.
Any agent execution also requires explicit worker authorization for this session;
this preparation tool does not start agents.

## Observation records

Copy the run-record template (`run-record.template.json`)
for each attempt. Preserve prompts/tool transcripts and raw usage evidence, actual
model revision, source/specification hashes, activity times, retries, failed
attempts, acceptance evidence and raw performance samples. Distinguish authoring,
proof work, independent review and automated checking. Count reused/new obligations
against the frozen ledger, not against the number of generated theorem files.

Stop at the first budget cap and retain that outcome as censored. Reaching a
testing gate without the required formal guarantees is recorded separately.
Unknown historical kernel creation cost stays unknown: this study can measure
prospective marginal cost, but cannot reconstruct an amortized break-even claim
from the existing prototype's unrecorded authoring effort.
