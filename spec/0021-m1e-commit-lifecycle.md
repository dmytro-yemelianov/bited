# M1e commit lifecycle and identity issuer

Status: implementation slice; M1e remains open.

## Decision

One sealed artifact has a pure lifecycle in `vdiff_kernel::lifecycle`, with one
transition function `step(&State, Event) -> Result<State, Error>`. The phases are:

- `Tentative`: admitted by `admit(identity, expected)`. The host supplies the identity,
  which the lifecycle carries, and the expected artifact length. Admission is not final.
- `Sealed`: `seal(len)` from `Tentative` only, with `len` equal to the admitted length.
- `Validated` or `Rejected`: final validation, `validate(ok)`, from `Sealed` only.
  `Rejected` is terminal.
- `Authorized`: the single-use commit authorization, `authorize(destination)`, from
  `Validated` only. It records the destination.
- `Committed`: `commit(artifact, destination)` from `Authorized`, and only when the
  artifact is the admitted identity and the destination is the authorized one.
- `Cancelled`: `cancel` is allowed in `Tentative`, `Sealed` and `Validated`. Once the
  authorization is outstanding, cancellation is cut off (`Cutoff`). `Cancelled` is terminal.

Errors name their rule: `Length`, `Exhausted`, `Phase` (out of order or terminal),
`Cutoff`, `Binding` and `Duplicate` (a second commit). A refused event returns its error
and no state.

The state's fields are private and the state is not `Copy`. Only `admit` and `step`
produce states, so a committed state cannot be written by hand. Read accessors are
`phase`, `expected`, `identity` and `destination`.

## Identities and generations

`Issuer` gives out identities in `first..last`. `issue(issuer)` consumes the issuer and
returns the next identity and the successor issuer. It is refused with `Exhausted` when
no identity below `last` remains, and it never wraps. Because the issuer is consumed, a
copy cannot issue the same identity twice. The host admits each lifecycle with an
identity from an issuer. Freshness across lifecycles is host discipline, not a kernel
guarantee: one issuer cannot repeat an identity, but a second issuer over the same range
can, and the kernel does not persist issuers across processes. The destination identity
is likewise a host value. The lifecycle binds a commit to that identity, not to a file path.

This replaces the earlier per-lifecycle counter, which could issue only one identity per
lifecycle and so proved nothing about exhaustion or reuse.

## Why no shared fixtures

The lifecycle claims are universally quantified over states and events, so the Lean
theorems cover every trace. The native table tests exercise the transitions with
nonzero identities. The shared-trace convention of ADR 0012 is not used. This departs
from that convention; the reviewer accepts it on the strength of the universal theorems.

## Obligations

- `lifecycle-step`, `lifecycle-admit`, `lifecycle-issue`: the extracted transitions and
  the issuer agree with `Spec.Lifecycle` through `Refinement/LifecycleAbs`.
- `lifecycle-commit-authorization`: a commit succeeds only from `Authorized`, and names
  the admitted identity and the authorized destination.
- `lifecycle-cancel-before-authorization`, `lifecycle-authorized-cutoff`: cancellation
  succeeds only before the authorization is outstanding, and is cut off after it.
- `lifecycle-committed-final`, `lifecycle-rejected-final`, `lifecycle-cancelled-final`:
  each terminal phase refuses every further event.
- `lifecycle-authorize-validation`, `lifecycle-validate-seal`: authorization needs a
  validated artifact and validation needs a sealed one.
- `lifecycle-seal-tentative`: a seal comes from the tentative phase with the admitted
  length and keeps the admitted identity.
- `lifecycle-issue-fresh`, `lifecycle-issue-exhausted`, `lifecycle-issued-increase`: an
  issue gives the next identity below the bound; an exhausted issuer refuses; identities
  from one issuer strictly increase.

## Acceptance

`crates/vdiff-kernel/tests/lifecycle.rs` has six tests: the commit path with a nonzero
identity, binding and duplicate refusals; cancellation before and after the authorization;
final validation as a separate step, with rejection terminal; the admitted length, with
refusals keeping the state; the issuer's fresh identities and typed exhaustion without
wrap; and distinct identities binding distinct lifecycles.

The issuer-step mutant is killed in two ways. Its Lean refinement breaks at an unknown
identifier in the proof script, so the Lean kill is by proof shape; the native tests carry
the semantic kill, a wrong next identity.

`tools/mutations.py::lifecycle_mutations` runs six kernel mutants: the cutoff error label,
a commit that drops the destination check, an inverted length check, an issuer bound of
`<=`, an issuer step of two, and an inverted validation branch. Each must fail a Lean goal
over the refinement or a native test. The focused runner `evidence/m1e-lifecycle-runner.py`
records the clean control, the mutants, the restore and the restored verify.

## Not in this slice

Persisted identities across processes, the host wrapper that holds a lifecycle across a
job, the full historical mutation suite and the independent review remain part of the M1e
goal.
