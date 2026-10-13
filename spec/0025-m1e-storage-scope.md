# M1e storage scope: bounded in-memory snapshots and no-clobber file publication

Status: scope decision for the M1e closure; M1e remains open until its closure gates pass.

## Decision

M1e's storage requirement is met by two things, and the job-wide storage item of the M1e
checklist is closed on that basis:

- Bounded, immutable input snapshots. The byte workflows read each input once, within the
  policy's limits (`Policy::standard`: 64 KiB per input, a 1 MiB patch), into an owned
  buffer that is never mutated afterwards (ADR 0023). A file over its limit is refused
  without being read in full.
- Staging and no-clobber publication to a file. The finished output is staged under a hidden,
  predictable name beside the destination. Its contents are synced before the link, and the
  directory is synced after it. The stage is published by a hard link that never overwrites
  (ADR 0022). That is the file-backed step of the pipeline.

The following are out of M1e and are recorded as post-M1e work:

- Spooling staged payload bytes to a file during encoding. The encoder writes into a
  caller-owned buffer whose size is fixed by `encoding::storage` and bounded by the policy.
- Reading inputs from native file storage incrementally, or memory-mapping them.
- Persisting identities and generations across processes (ADR 0021, 0023).

## Why this is the right scope

The policy caps both inputs and output at sizes that an in-memory buffer holds without
pressure, and the reference diff is quadratic in input length, so the cell quota (4 Mi
cells) is the binding limit, not the byte buffers. A file-backed spool would add a second
storage path with its own failure modes (partial writes, fsync ordering, cleanup on crash)
and would not change any bound the verified core proves. Those failure modes are real, and
a post-M1e slice should own them with their own ADR and proofs.

## What this changes

- The pending list of `tools/verify.py` loses the job-wide storage item.
- ADR 0023's "Not in this slice" section keeps its description of the in-memory design and
  refers here for the scope decision.
- Nothing is claimed about larger inputs, crash recovery of partially written inputs, or
  streaming output.

## The pending list and the closure gates

The pending list of `tools/verify.py` is empty. The mutation and review item of the M1e
checklist is not a scope item: it is the closure gate itself. The full evidence run supplies
the mutation evidence, and the review pin supplies the review. `evidence()` records both in
`evidence/m1e.json`. The report that sets `milestone_closed` is written only after the full
mutation run passes, so the mutation evidence and the review are current together. The checklist entry
stays open until that record exists.
