# M1e latched decoder errors

Status: implementation slice; M1e remains open.

## Decision

The public streaming handle latches its first error. The stepping machine
underneath stays what it was (ADR 0003 and the M1b proofs) and is no longer
callable from outside the crate.

- `vdiff_check::vdp1::Stream` is the handle a caller holds. It is built by
  `stream(limits)`, advanced by `stream_next(&mut Stream, chunk)` and closed by
  `stream_finish(&Stream)`. `Stream::decoder()` gives read access to the state
  for `header_bytes` and `apply_event`.
- `stream_next` latches the first error. While latched, every call returns that
  error, consumes no bytes, reports no event and leaves the state unchanged.
- `stream_finish` returns the latched error before any declared-length check.
  It is a pure check and does not latch: called before the input is complete
  it reports `Truncated`, and a caller may still feed more bytes afterwards.
  Only a `stream_next` error latches.
- `Decoder`, `decoder`, `next` and `finish` become `pub(crate)`. Callers outside
  the crate cannot step past a failure, and the `Decoder` type stays public only
  as a read-only view.
- `apply_patch` keeps driving the core directly. It returns on the first error,
  so it has no use for a latch, and it never sees one.

## Why a handle rather than a field on `Decoder`

A `failed` field on `Decoder` would need a preservation conjunct in every step
lemma that returns a decoder: `header_byte`, `opcode_byte`, `complete`,
`length_byte`, `literal_byte`, `payload_byte`, `step`, `literal_run`, `next_loop`
and `patch_step`. The handle keeps every closed core proof as it is: the latch
is a fact about the stream, so the core never reads or writes it, and the new
obligations are wrapper lemmas about `stream_next` and `stream_finish` only.

Rejected alternatives:

- Keep the status quo and document "discard the decoder after an error". That is
  caller discipline, and the public `next` remains able to step past a failure.
- A `Failed` variant of `Phase`. It changes `absPhase`, every `Wf` conjunct on
  the phase and the exhaustive matches, which is far more churn for the same
  guarantee.

## Obligations

- `vdp1-stream-decoder`: `stream` yields an unlatched stream whose decoder
  satisfies `Wf`, with the initial specification state.
- `vdp1-stream-latched`: once latched with `e`, `stream_next` returns `Err e`
  and leaves the stream as it was, and `stream_finish` reports `e`.
- `vdp1-stream-next`: for an unlatched, well-formed stream, `stream_next` agrees
  with the core `next` refinement on the decoder, and records the error in the
  handle if it reports one.
- `vdp1-stream-finish`: for an unlatched, well-formed stream, `stream_finish`
  is the core `finish`; a latched error is covered by `vdp1-stream-latched`.

## Acceptance

Native tests:

- every shared fixture that fails is fed to the handle until its first error,
  then the whole patch is fed again, twice; each later call returns the same
  error with no event and no progress, and `stream_finish` returns it;
  a fixture that fails only at end of input is reported by `stream_finish`;
- valid bytes fed after a limit rejection, which the decoder would otherwise
  accept, are still refused;
- the existing chunk partitions, the apply tests and the limit tests use the
  handle.

Shape-preserving mutants must each fail a semantic goal and a native test:

- the latched error replaced by a constant (`Some(e)` becomes
  `Some(DecodeError::Truncated)` in `stream_next`);
- the latched return replaced by a constant (`return Err(e)` on the latched
  path);
- the error not recorded (`s.failed = Some(e)` becomes `s.failed = None`);
- `stream_finish` reporting a constant instead of the latched error.

## Not in this slice

The decoder is not the last M1e item. Codec and digest scans, staging, the
lifecycle, publication, the CLI, the full historical mutation suite and the
independent review remain part of the M1e goal.
