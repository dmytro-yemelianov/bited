# Changelog

## 0.2.0 — bounded borrowed cursor

- Add the proposed MVCK research contracts, registry schema and experimental protocol.
- Add a bounded borrowed Cursor, atomic byte/extent/Varint reads, independent
  reference semantics, eight public-entrypoint refinements, whole-state rollback
  theorems and totality for arbitrary finite public call sequences. Registry records
  remain candidates pending admission.
- Add mechanically metered source byte reads, result-erasure proofs and universal
  cursor sequence bounds (CUR-10), with an explicit accounting trust inventory.
- Inline small cursor methods after a paired cursor/offset pilot exposed cross-crate
  call overhead. Preserve raw timings, malformed inputs and longer noise checks.
- Correct the u64 resource allowance for up to two preliminary fast-path reads:
  the whole-call allowance is twelve reads, while scan transitions remain at ten.
  The exported resource theorem now uses u64PrefixCost; this changes its Lean
  statement and leaves integer wire behavior unchanged.
- Check benchmark environment, inherited Cargo configuration, selected profiles
  and actual compiler version before timing; add regression checks to verification.
- Add the unpublished frame/record experiment with independent reference semantics,
  source refinement, rollback, extent and 12/13-byte-read composition proofs.
  Check shared dependency definition identity during extraction. Add WASI/RISC-V
  checks, differential sequences, ASan fuzzing and a matched manual-offset pilot.
- Force small parser adapters inline after observing cross-crate record overhead;
  the extracted definitions remain byte-identical. Retain unsuccessful settings,
  error-path overhead and the absence of a controlled engineering-cost finding.
- Keep study custody records out of the Cargo and Lean archives, and reject packaged
  files that contain the local home path.
- Check omitted benchmark profile keys against Cargo defaults, disable configured
  compiler wrappers for measurements and record the verified settings.
- Run the cursor example, parser experiment and script regression tests in CI;
  run the study-harness tests in `scripts/verify`.

## 0.1.1 — inline decoder fast path

- `decode_u64` inlines one- and two-byte successes and keeps the verified scan
  out of line; results are unchanged for every input and policy, proved in Lean
  (`decode_u64_eq_scan`). Decode wrappers and ZigZag mappings are `#[inline]`.
  On the recorded Apple M5 comparison, short-weighted decoding uses about 81% less CPU time per value;
  see `verification/performance/RESULTS.md` for every dataset and its interval.

## 0.1.0 — first release candidate

- Allocation-free unsigned 32/64-bit base-128 encoding and signed ZigZag mappings.
- Exact encoded lengths, initialized fixed storage and caller-provided buffers.
- Canonical and explicitly selected bounded noncanonical decoding, prefix/exact APIs,
  and fixed-state incremental decoders with precise errors and consumption counts.
- Atomic short-buffer failure and preservation of the unused output suffix.
- Eighteen Lean 4 proof obligations, including source-level Rust correspondence,
  canonical uniqueness, shortest encoded length and streaming equivalence.
- Bounded-capacity encoder specialization; the recorded Apple M5 comparison reduces
  full-width u64 encoding time by about 53% and large traversal time by about 40%.
  Short-input results and other-CPU performance are separate measured questions.
- Rust 1.88 MSRV, no runtime dependencies, no_std and forbidden unsafe library code.

The working package name was verified-varint. The first public name is bited;
historical specifications and measurement records retain their original identities.

Publication date and registry status are recorded when the release is published.
