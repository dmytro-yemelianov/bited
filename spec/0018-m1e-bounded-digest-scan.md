# M1e bounded digest scan under the coordinator

Status: implementation slice; M1e remains open.

## Decision

Digest work is accounted like the other scans (`verified-vcs-spec.md` section 14:
hashing requires accounting). The verified part is the scan cursor, not the hash:

- `vdiff_kernel::digest::Scan { total, offset }` walks `total` bytes in chunks.
  `advance(grant)` takes `min(grant, total - offset)` bytes: the work is the chunk
  length, never more than the grant, and the offset moves by exactly that much.
  `done` holds once the offset reaches `total`. The kernel never touches bytes.
- The provider stays host code. `StreamingDigest` (host only, not extracted) has
  `begin`, `update` and `finish`. The host feeds each chunk the scan reports, in
  order, and calls `finish` once the scan is done. A provider's correctness is
  the same host assumption as `DigestProviderSpec` (ADR 0005): the digest is the
  chosen function of exactly the bytes supplied.
- Why not extract the provider: it is a host hash, and the claim worth proving is
  that the chunks partition the input. The chunks that were fed are the input's
  own bytes, in order, each one bounded by its grant.

## Obligations

- `digest-scan-advance`: the chunk length is `min(grant, total - offset)`; the
  work equals it and never exceeds the grant; the offset advances by it; the scan
  is done exactly when the offset equals the total.
- `digest-scan-partition`: for any sequence of grants, the chunks the scan reports,
  concatenated in order, are exactly the input (the bytes of `input` at each
  offset, with no gap and no overlap).

## Acceptance

Native tests drive a scan over every input length in a small range with grant
patterns, check that every chunk is at most its grant, that the concatenation of
the fed chunks equals the input, and that a zero grant does nothing. A host test
feeds a recording provider through the coordinator's encoding phase under one
ledger: the provider sees the source, target and staged payload exactly once each,
in order, and the computation pool is charged the bytes scanned. Shape-preserving
mutants must fail the Lean advance or partition claim and the native tests: the
chunk comparison (`<` for `<=`) and the offset step (zero instead of the chunk).

## Not in this slice

The digest values in the header and the header write itself (a bounded finalize
unit), the SHA-256 provider crate, job-wide snapshot and staging, lifecycle and
capabilities, publication, CLI, the full historical mutation suite and the
independent review remain part of the M1e goal.
