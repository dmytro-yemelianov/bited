# M1e native SHA-256 digest provider

Status: implementation slice; M1e remains open.

## Decision

The digest of the source, the target and the staged payload is SHA-256, provided
natively by `vdiff_host::sha256::Sha256`. It implements both digest contracts:

- the closed `vdiff_contracts::encoding::DigestProvider`, used by the closed `encode`
  of M1d (ADR 0005) and by the bounded finalization (ADR 0019), and
- the host `StreamingDigest` (`begin`, `update`, `finish`), driven by the
  coordinator's bounded digest scan (ADR 0018).

The implementation is hand-written FIPS 180-4 SHA-256 in `vdiff-host`, with no
external crate. The reason is the project's own gate: `tools/verify.py` pins each
native crate's dependency set to its inward path crates, so an external hash crate
would change a pinned boundary. A pinned `sha2 = "=0.10.9"` was built and tested
in this slice and then withdrawn for that reason. Adopting such a crate is a
policy change to `NATIVE_CRATES`, to be decided by the project owner; this ADR
does not make it. `vdiff-host` forbids `unsafe`, and the extracted crates are not
touched.

## What is claimed

The provider's digest is the SHA-256 of exactly the bytes supplied, in order.
That is the host assumption that ADR 0005's `DigestProviderSpec` names; it is not
proved in Lean. The native evidence checks it against independent references: the
FIPS 180-4 vectors, Python `hashlib` digests at the padding boundaries (55, 56, 63,
64, 65, 119, 120 and 128 bytes, and a 300-byte mixed message), streaming equal to
one-shot under every partition in the test, and the encoder's header carrying the
three digests at offsets 48, 80 and 112.

## Obligations

No Lean obligation is added. The native obligations are:

- NIST vectors: the empty message, `abc`, the 448-bit and 896-bit messages, and one
  million `a` bytes equal their published digests.
- Padding boundaries and a mixed 300-byte message equal the independent reference.
- Streaming equals one-shot under the partitions in `tests/sha256.rs`, including
  empty chunks.
- The encoded header equals the SHA-256 of the source, the target and the staged
  payload, in that order.

## Acceptance

`crates/vdiff-host/tests/sha256.rs` has four tests, all passing under `--locked`.
`tools/mutations.py::sha256_mutations` runs four host mutants, each rejected by a
panic in that test file: a one-shot digest of half the bytes, a streaming update
that drops its last byte, a finish that flips the last digest byte, and a padding
loop that stops one byte early. The focused runner `evidence/m1e-sha256-runner.py`
records the clean control (the project verify), the control tests, the mutants,
the restore and the restored verify.

## Not in this slice

The publication and CLI paths, job-wide staging files, native file storage,
lifecycle and capabilities, the full historical mutation suite and the independent
review remain part of the M1e goal.
