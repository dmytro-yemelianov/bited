# Minimal Verified Computational Kernels

> **Paused since 2026-12-25**, together with the [bited freeze](../../README.md).
> The controlled study has not been run.

MVCK is the proposed RQ-07 research track of Verified Software Factory (VSF).
This package specifies how bited becomes its first binary kernel case study and
how subsequent components will measure the value of verified reuse.

- **Specification version:** 0.1.0
- **Status:** Cursor and frame/record composition prototypes; controlled research evaluation pending
- **Baseline:** bited source commit `9d4a699`; Rust and Lean package version 0.1.1

| Document | Purpose |
|---|---|
| [Research specification](research-specification.md) | Hypothesis, research questions, selection criteria, deliverables and architectural role |
| [Binary core and parser contracts](binary-core.md) | Bounded cursor, frame and record semantics, errors and proof obligations |
| [Kernel registry](kernel-registry.md) | Semantic identity, evidence records, admission and composition workflow |
| [Experimental protocol](experiments.md) | E1–E6, comparison groups, metrics, held-out applications and falsification |
| [Controlled study preparation](controlled-study.md) | Frozen artifacts, checked A–D starting packets, independent review handoff and unfilled run records |
| [Offline executor rehearsal](executor-rehearsal.md) | Container boundaries, cleanup regression and the remaining formal-runtime/AI qualification gap |
| [Implementation roadmap](roadmap.md) | Ordered work packages, dependencies and acceptance gates |
| [Source-access accounting](source-access-model.md) | Metered read events, erasure, bounds and accounting trust |
| [Cursor performance pilot](cursor-pilot.md) | Paired cursor/offset measurements, optimization and remaining penalty |
| [Parser prototype](parser-prototype.md) | Extracted frame/record composition, proof ledger and matched performance pilot |
| [Record schema](../../verification/mvck/kernel-record.schema.json) | Structural validation of candidate and qualified kernel records |

The original [codec specification](../specification.md), its pinned fixtures and
wire contracts remain the baseline. Development 0.2.0 implements the cursor with
eight explicit entrypoint refinements, whole-state rollback and finite lifecycle
totality. CUR-10 adds metered source byte-read composition bounds. A separate
experimental package implements and proves frame/record composition, including
12/13-read budgets. That experimental package is unpublished and not release-ready;
the `bited` crate is released separately. Proof claims retain the
[documented extraction and trust boundary](../trust-boundary.md).

## Starting evidence

Bited provides Varint, ZigZag, exact and prefix decoding, atomic buffer output and
incremental state transitions. The baseline inventory maps 40 explicit public
functions and methods; development adds eight cursor refinements. Signed adapters,
streaming lifecycles and cursor integer reads compose existing proofs.

| Experiment | Starting position |
|---|---|
| E1 | CUR-01–CUR-10 have scoped functional/resource proofs; registry admission remains pending |
| E2 | Frame/record source refinements, rollback and resource composition are implemented; controlled A–D cost evaluation remains pending |
| E3 | Usage examples exist; independent cross-domain transfer remains to measure |
| E4 | Manual verified specializations and matched timings exist; generated specialization remains to investigate |
| E5 | Manual kernel is a comparison candidate; automated discovery waits for reuse results |
| E6 | Source and proof change history exists; controlled maintenance costs remain to measure |

The [candidate records](../../verification/mvck/candidates/) catalogue the development
codec and cursor with explicit working-tree provenance. Neither has passed MVCK
admission. The research track must measure marginal engineering cost, including
new proofs and maintenance, before claiming an economic benefit.

The baseline accounting and benchmark-setting corrections have development checks.
The next research gate is the controlled cost comparison and independent review
in [the roadmap](roadmap.md), followed by held-out cross-domain reuse.

The [controlled study record](controlled-study.md) now includes a scoped AI contract
review, a sealed unseen task and gate review, and a pilot kernel artifact freeze.
The active v2 packets include a reviewed, vendored conventional B and its offline
release scaffold check. Task-specific evidence and trial execution controls remain
open. Preparation is complete without an API pilot; no A–D engineering-cost
observations or economic conclusion exist.
