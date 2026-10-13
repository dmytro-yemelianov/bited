# M1e bounded header finalization under the coordinator

Status: implementation slice; M1e remains open.

## Decision

Writing the header over a staged payload is one bounded unit, driven through the
job's owned ledger (ADR 0009, 0012, 0017). Its work is fixed: the header is 144
bytes, so the unit is the whole write and needs no cursor.

- `vdiff_check::encoding::finalize(validated, payload, out, source, target, pd)`
  refuses an output shorter than `FINALIZE_COST` (144) with `OutputCapacity` and
  changes no byte. Otherwise it writes the header through the same `write_header`
  the closed encoder uses: the plan's source length, target length and operation
  count, the given payload length, and the three digests as given.
- The digests are host inputs. The provider hashes the source, the target and the
  staged payload; the header carries exactly the digests given, in the order
  source, target, payload. That the provider hashes correctly is the same host
  assumption as `DigestProviderSpec` (ADR 0005), and it stays outside Lean.
- `JobCoordinator::finalize(validated, payload, out, digests)` requires the
  encoding phase. It reserves `FINALIZE_COST` as both request and minimum from the
  computation pool, runs the unit, settles 144 on success and 0 on failure, and
  returns a typed `WorkspaceFailure`. A refused write never reports a partial header.

## Why one unit and not a per-byte scan

A per-byte cursor would need an invariant over a half-written header that no
caller can observe. The fixed-size write is either complete or refused, so the
ledger only needs the minimum to be the whole header.

## Obligations

- `encode-finalize-header`: with `144 ≤ out.length`, finalize returns `Ok`, keeps
  the buffer length, and writes the closed encoder's header of the plan's lengths,
  the payload length and the three digests at the start of the buffer, leaving the
  rest of the bytes as they were (`Spec.write`).
- `encode-finalize-short`: with `out.length < 144`, finalize returns
  `OutputCapacity` and every byte of the buffer is unchanged.

The proof goes through `write_header_spec` and the accessor specs of the validated
plan; the direct statement is derived from the existential form
`finalize_header_spec` by `spec_mono`.

## Acceptance

- Native: `finalize_writes_the_closed_header_and_refuses_short_output` checks that a
  bounded spool followed by finalize equals `encode` byte for byte under the same
  three digests, that a 143-byte buffer is refused and keeps every byte, and that a
  144-byte buffer receives exactly the closed header.
- Host: `bounded_encoding_matches_the_closed_encode_end_to_end` drives the job from
  checking into encoding under one ledger, finalizes through the coordinator, and
  compares the staged buffer with the closed reference.
- Mutants (encode section of `tools/mutations.py`), each must fail a Lean goal over
  the extracted model or the native test: the capacity guard (`<=` for `<`), and
  two digest permutations (source and target swapped; source and payload swapped).
  The guard fails at the capacity split (`scalar_tac` cannot derive the contradiction);
  the permutations fail at the header equation (a type mismatch on the final
  conjunct, where the written digests no longer equal the specification's header).
  Mutants that remove an accessor or binding are not used: the name-based proof
  would fail before reaching the claim, which would not be a semantic kill.

## Residual: the staged-complete precondition

`JobCoordinator::finalize` checks only the encoding phase. The precondition that the payload
is fully staged is documented on `encoding::finalize` and is met by the workflow's order
(encode to completion, then digest, then finalize). The coordinator does not enforce it, and
a caller that bypasses the workflow could finalize over an incomplete payload. Closing this
needs a staged token from `into_staged`, which the coordinator would then require; it is open.

## Not in this slice

The streaming digest provider contract under the coordinator (the host
`StreamingDigest` assumption, its independent review), the SHA-256 provider, job-wide
snapshot and staging, lifecycle and capabilities, publication and CLI, the full
historical mutation suite and the independent review remain part of the M1e goal.
