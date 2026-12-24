# Cursor performance pilot

This is a local E2 feasibility measurement, not the controlled A–D research
experiment. It compares the same transactional `length + payload` operation
using `Cursor` or a handwritten offset. Both use the same canonical u64 decoder,
limit/conversion/bounds checks, borrowed payload and commit-on-success behavior.
Failures retry the unchanged state. Payload contents are not scanned or copied.

Run `python3 scripts/benchmark-cursor`. The settings guard rejects compiler/profile
overrides. The benchmark checks equal batch results before timing, allocates inputs
outside timing and alternates paired measurement order. Each of 15 pairs contains
256 rounds of 4,096 attempts. Raw samples, compiler identity, host, settings and
input digests are retained in
`verification/mvck/measurements/cursor-{before,after}-inlining.json`.
Those archived exploratory runs used 256 rounds per sample. The current runner
uses 8,192 rounds to reduce scheduling noise; its fresh output is
`verification/reports/cursor-benchmark.json`.
The first longer run is frozen in
`verification/mvck/measurements/cursor-after-inlining-long.json`. Its median
cursor/offset ratios were 0.855–0.869 for 0/8-byte payloads, 0.626–0.647 for
127/128/1,024-byte payloads, and 0.994–1.008 for malformed headers. In particular,
the noncanonical-header ratio was 1.004 (paired range 0.979–1.041); the earlier
24% median penalty did not reproduce in this longer run.

The first run exposed missing cross-crate inlining of the tiny cursor methods.
Adding `#[inline]` recovered that overhead without changing their behavior. These
are separate runs, so changes between runs also include uncontrolled system noise.
The within-run paired ratios are the primary comparison: values below 1 favor
the cursor.

| Input | Before: cursor/offset | After: cursor/offset |
|---|---:|---:|
| Valid payload, 0 bytes | 4.705 | 0.905 |
| Valid payload, 8 bytes | 4.468 | 0.905 |
| Valid payload, 127 bytes | 3.251 | 0.608 |
| Valid payload, 128 bytes | 1.557 | 0.633 |
| Valid payload, 1,024 bytes | 1.595 | 0.638 |
| Truncated header | 1.384 | 0.999 |
| Ten-byte overflow | 1.346 | 0.979 |
| Noncanonical header | 1.671 | 1.236 |
| Limit exceeded | 2.992 | 0.882 |
| Truncated payload | 3.173 | 1.000 |

The optimized cursor is competitive on these successful cases. The noncanonical
header case has a worse median in the exploratory run, with substantial noise;
this is not a stable latency penalty estimate. No universal speedup, optimality,
production latency, cold-cache behavior, cross-domain reuse or engineering-cost
saving follows from this single-host hot-input pilot. The manual baseline itself
has no formal proof. Its shared decoder makes this a cursor-overhead comparison,
not a comparison with conventional parser libraries.

The next experiment needs extracted frame/record implementations, independent
reference semantics, integration proofs, a conventional-library baseline and a
held-out application. The benchmark-local frame helpers are not qualified parsers.
