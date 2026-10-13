# M1e bounded cleanup scan

Status: implementation slice; M1e remains open.

## Decision

Cleanup is accounted work (`verified-vcs-spec.md` section 14: long scans,
copying, hashing, encoding, recovery and cleanup require accounting). This
slice makes the cleanup scan of one job buffer a bounded, cursor-driven pass,
charged to the protected cleanup pool of the job's ledger.

- `vdiff_kernel::cleanup::scrub(buf, next, grant) -> (used, next')` zeroes at
  most `grant` bytes of `buf` starting at the cursor `next`, one byte per unit.
  It returns the work it did and the new cursor. Bytes before the cursor are
  zero, bytes at or after it are unchanged, and the buffer length is preserved.
  A cursor at or past the end does no work.
- The host drives it through the coordinator. `JobCoordinator::clean(buffer)`
  enters the cleaning phase (`start_cleanup`) and returns a `JobCleaning`.
  `JobCleaning::advance(requested)` reserves a grant from the ledger, scrubs at
  most that many bytes, and settles the work actually used. `JobCleaning::finish`
  leaves the cleaning phase only when the whole buffer is scrubbed and no grant
  is outstanding; an incomplete scan returns the cursor and cannot finish.
- Cleanup grants come from the protected cleanup pool, which the ledger already
  switches to once cleaning starts (ADR 0009). No fuel rule changes.
- If the cleanup pool is exhausted, the reservation fails with the typed fuel
  error and the buffer is left partly scrubbed. The host must not treat that
  buffer as clean; the job stays in the cleaning phase.

## Why one byte per unit

The checker session (ADR 0013) and the codec work use one unit per byte, so the
proof of "at most `grant` units" and the proof of exact charging have the same
shape. Block copies would need a separate partial-copy lemma per block and would
not make the bound tighter.

## Obligations

- `cleanup-scrub-refines`: the extracted `scrub` equals the specification
  `Spec.Cleanup.scrub` on the buffer, the cursor and the grant, and its work is
  at most the grant and at most the bytes remaining, with the cursor advancing by
  exactly that work (`Refinement.scrub_refines`).
- `cleanup-scrub-loop`: the extracted loop zeroes exactly the range up to its
  loop end, with the cursor and work that the grant or buffer end determines.
- `cleanup-drive-complete`: grants that reach the end of the buffer leave every
  byte from the start zero, with the cursor at the end and the work the bytes
  remaining. Stated over the specification's sequence of scans.
- `cleanup-partitions-equivalent`: grant sequences with the same total give the
  same final buffer, cursor and work. Stated over the specification's sequence.
- `cleanup-drive-bounded`: the work of any sequence of scans is at most its
  grants and at most the bytes remaining.

The host composes extracted steps: each `JobCleaning::advance` is one call to the
extracted `scrub`, and the sequence of such calls is the specification's sequence.
That composition is native, covered by the host tests, not by a Lean induction
over the host loop, which is not extracted.

## Acceptance

Native host tests drive a job from preparation through cleanup under one ledger:
the cleanup work equals the buffer length, the cleanup pool is charged exactly
the work used, a grant larger than the remaining bytes is charged only the
remaining bytes, `finish` is refused while a grant is outstanding or the buffer
is incomplete, and an exhausted cleanup pool is typed and leaves the cursor in
place. Kernel mutants must each fail a semantic Lean goal in the scan refinement and a
native kernel test: the grant comparison admits one extra byte, a stored byte is
1 instead of 0, and the scan stops one byte early. The stored-byte mutant surfaces
as heartbeat exhaustion in the refinement proof rather than as a clean unsolved
goal, and the harness accepts that marker for the kernel mutants because the
refinement is still unprovable. A cursor-step mutant was tried first and rejected
for a rewrite-shape failure instead of a semantic goal, so it was replaced. Host mutants
must fail the host tests: the settlement charges nothing, and the completion
check is removed.

## Not in this slice

Encoding copies, digest hashing, the streaming digest contract, job-wide
snapshot and staging, lifecycle and capabilities, publication and the CLI
remain part of the M1e goal.
