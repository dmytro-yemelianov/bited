# M1e bounded spool (codec) under the coordinator

Status: implementation slice; M1e remains open.

## Decision

The payload encoding of an admitted plan is a bounded session, driven through
the job's owned ledger (ADR 0009, 0012). The closed `spool` of M1d stays as it
is; the session is an alternative that stages the same bytes in accounted
units.

- `vdiff_check::encoding::spool_start(validated, limits, out)` admits the plan
  against the output exactly as `spool` does (the same `preflight`). An error
  leaves the output unchanged. Success yields a `SpoolState`: positions only,
  with the cleared flag, the record index, the target cursor and the output
  cursor. The state holds no borrow, so the host keeps the output.
- `spool_advance(validated, state, out, grant)` performs whole units while they
  fit the grant. A unit is either the clearing of the 144 header bytes (cost
  144) or one span record (cost 9 bytes, plus the literal bytes of an INSERT).
  A call's work is at most its grant and equals the bytes it wrote.
- `spool_next_cost(validated, state)` is the cost of the next unit, or `None`
  once the document is staged. The host requests at least that cost, so a unit
  that does not fit is never starved: the grant is refused as a typed minimum
  error, never silently partial.
- `JobCoordinator::start_encoding` admits the plan first, then enters the
  encoding phase, so a failed admission changes neither the buffer nor the
  phase. `JobEncoding::advance(requested)` reserves from the computation pool
  with the next unit's cost as the minimum, scrubs nothing, and settles the bytes
  written. `into_staged` yields the buffer only from a completed session.

## Why units are records, not bytes

The byte-unit design (ADR 0016's cleanup scan) needs a per-byte state machine
with its own invariant. The record unit reuses `write_span`, whose proof already
exists (`write_span_spec`), and the payload loop's induction. Its cost is bounded
by the largest record, which the minimum request already covers.

## Why the digest is not part of this slice

`DigestProvider::digest` takes a whole slice and is part of the closed M1d
contract, which is proved against `encode`. Bounding the digest needs a streaming
contract (`update`/`finish`) and a host assumption about its chunked result. That
is a separate decision with its own review, so the digest scans and header
finalization remain pending. The spool session writes only the header's 144 zero
bytes and the payload; it never writes a digest.

## Obligations

- `encode-spool-start`: a successful start admits the plan as `spool` does, with
  the cursor at the header's end and the invariant holding.
- `encode-spool-advance`: one advance keeps the invariant, stages exactly the
  bytes between the cursors, does at most its grant, and is done exactly when
  every record is staged.
- `encode-spool-next-cost`: the next unit's cost is 144 before clearing, the
  record cost afterwards, and none once the document is staged.
- `encode-spool-done`: a single advance that completes the document stages the
  closed `spool`'s bytes. The composition over a sequence of advances is native:
  each advance preserves the invariant, which the host tests exercise.
- `encode-spool-records`: the record loop stages the records it can in order,
  with the cursors and the budget moving by exactly those records.

## Acceptance

Native host tests drive a job from checking into encoding under one ledger: the
staged bytes equal the closed `spool`'s, the computation pool is charged exactly
the bytes written, a grant below the next unit is a typed minimum error that
leaves the session unchanged, an exhausted pool is typed and writes nothing, and
starting outside the encoding phase writes nothing. Native encoding tests compare
every grant partition with `spool`. Shape-preserving mutants must each fail a
Lean goal or a native test: the header length (143 for 144), the record cost (8
for 9), and the clearing threshold (`>` for `>=`).

## Not in this slice

Digest scans and header finalization (a streaming digest contract), job-wide
snapshot and staging, lifecycle and capabilities, publication and CLI, the full
historical mutation suite and independent review remain part of the M1e goal.
