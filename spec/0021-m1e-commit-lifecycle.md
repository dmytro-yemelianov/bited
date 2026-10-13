# M1e commit lifecycle: tentative admission, final validation, single-use commit

Status: implementation slice; M1e remains open.

## Decision

One sealed artifact has a pure lifecycle in `vdiff_kernel::lifecycle`, with one
transition function `step(&State, Event) -> Result<State, Error>`. The phases are:

- `Tentative`: admitted by `admit(expected, last)`, which fixes the artifact length
  and the identity bound. Admission is not final: nothing is sealed or valid yet.
- `Sealed`: `seal(len)` from `Tentative` only, with `len` equal to the admitted
  length. It issues the next identity, which is below `last`, and records it.
- `Validated` or `Rejected`: final validation, `validate(ok)`, from `Sealed` only.
  A rejected artifact is terminal.
- `Authorized`: the single-use commit authorization, `authorize(destination)`, from
  `Validated` only. It records the destination.
- `Committed`: `commit(artifact, destination)` from `Authorized`, and only when both
  values equal the sealed artifact identity and the authorized destination.
- `Cancelled`: `cancel` is allowed in `Tentative`, `Sealed` and `Validated`. Once
  the authorization is outstanding, cancellation is cut off (`Cutoff`).

Errors name their rule: `Length`, `Exhausted`, `Phase` (out of order or terminal),
`Cutoff`, `Binding` (a commit that names another artifact or destination) and
`Duplicate` (a second commit). A refused event returns its error and no state, and
the kernel takes the state by shared reference, so the caller keeps what it had.

## Identities and capabilities

Identities play the generation role: each seal issues the next identity below the
bound, identities are never reused, and the counter never wraps. When no identity
remains, sealing fails with the typed `Exhausted`. The "capability" is the recorded
pair of sealed-artifact identity and authorized destination. The pure model does not
mint unforgeable tokens; that would need a host secret outside the verified core, and
the host owns the identities it passes in. Publication (next slice) binds the commit
to the real file through these identities.

## Why no shared fixtures

The lifecycle claims are universally quantified over states and events, so the Lean
theorems cover every trace. The native table tests exercise the implementation on the
transitions that matter. The shared-trace convention of ADR 0012 is therefore not used
here. This is a deliberate deviation for the reviewer to accept or reject.

## Obligations

- `lifecycle-step` and `lifecycle-admit`: the extracted transitions agree with
  `Spec.Lifecycle` through the abstraction in `Refinement/LifecycleAbs`.
- `lifecycle-commit-authorization`: a commit succeeds only from `Authorized` and binds
  the sealed artifact and the authorized destination.
- `lifecycle-cancel-before-authorization` and `lifecycle-authorized-cutoff`: cancellation
  succeeds only before the authorization is outstanding, and is cut off after it.
- `lifecycle-committed-final`: a committed lifecycle refuses every further event, so the
  commit is single-use.
- `lifecycle-authorize-validation`, `lifecycle-validate-seal`: authorization needs a
  validated artifact and validation needs a sealed one, so tentative admission is never
  final.
- `lifecycle-seal-identity` and `lifecycle-seal-exhausted`: a seal comes from the
  tentative phase with the admitted length, issues the next identity below the bound,
  and is typed exhausted when none remains.

## Acceptance

`crates/vdiff-kernel/tests/lifecycle.rs` has five tests: the commit path with binding
and duplicate refusals; cancellation before and after the authorization; final
validation as a separate step with rejection terminal; the admitted length and
refusals that keep the state; and identity exhaustion, which is typed and does not wrap.
`tools/mutations.py::lifecycle_mutations` runs five kernel mutants: the cutoff error
label, a commit that drops the destination check, an exhaustion bound of `<=`, an identity
step of two (whose overflow bound the proof cannot establish, since `n + 2` may exceed `Usize.max`), and an
inverted validation branch. Each must fail a Lean
goal over the refinement or a native lifecycle test. The focused runner
`evidence/m1e-lifecycle-runner.py` records the clean control, the mutants, the restore and
the restored verify.

## Not in this slice

Host publication and native staging, no-clobber file behavior and durability outcomes,
the host wrapper that holds a lifecycle across a job, the byte CLI, the full historical
mutation suite and the independent review remain part of the M1e goal.
