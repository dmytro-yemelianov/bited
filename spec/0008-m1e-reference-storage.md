# M1e reference workspace bytes and native allocation

Status: implementation slice; M1e remains open.

## Decision

Extend pure kernel admission with `reference_storage(n, m, layout, limits)`.
It requests `(n + 1) * (m + 1)` distance cells and `n + m` spans, a sufficient
output capacity for every reference diff. `layout` supplies cell/span byte
sizes and the maximum bytes in a single allocation. `limits` bounds cells,
reserved spans and the sum of both buffers' requested bytes. Equality is
accepted. A span quota applies to the worst-case reservation, not the eventual
coalesced operation count. Input slices are borrowed and consume no workspace
allocation here; snapshots, encoding/staging, fuel and other job state remain
separately bounded future work.

The returned `ReferenceStorage` contains exact cell/span counts and their total
bytes. It is plain metadata, not a reservation or authority to allocate later
under different lengths/layout/limits. The independent Nat specification uses
multiplication and addition; the Rust code guards machine arithmetic first.
The `buffer_bytes` helper handles even zero-sized layouts without division by
zero. Native layouts below have positive sizes.

Error priority is cell count overflow, cell quota, span count overflow, span
quota, table byte overflow, table allocation bound, span byte overflow, span
allocation bound, combined byte overflow, then total byte quota. Keeping the
span count guard explicit makes arithmetic safety local, although a fitting
cell count already bounds the span count. A new `StorageError` leaves the
earlier two-case cell-admission error contract unchanged.

## Native boundary

Add `vdiff-host::ReferenceWorkspace`, outside the extracted core. Its constructor
uses `size_of::<usize>()`, `size_of::<Span>()` and `isize::MAX` for the layout,
calls the proved admission function before either allocation, then fallibly
reserves both buffers with `Vec::try_reserve_exact` and initializes their full
admitted lengths. A failed reservation returns a typed error and drops partial
storage. Private buffers and lengths prevent callers forging a constructed
workspace. Running the reference diff checks both input lengths, uses these
buffers without growing them, and strictly validates the resulting plan.

The quota counts requested element storage, including Rust struct padding.
It does not promise a bound on allocator metadata, allocator size-class excess,
process RSS, stack use or virtual-memory commitment. `try_reserve_exact` avoids
deliberate speculative growth but the allocator may supply more space; see
[Rust Vec documentation](https://doc.rust-lang.org/std/vec/struct.Vec.html#method.try_reserve_exact).
The pinned Rust 1.88 library source is also inspected for this boundary.
Allocator behavior, ABI size/alignment, native orchestration and destruction
are host assumptions exercised by native tests, not new Lean axioms or
custom extraction models. OS aborts and overcommit failures are not recoverable
allocation errors promised by this wrapper.

## Acceptance

- Prove byte-helper and complete storage refinement for every represented
  layout, limit and length, including deterministic errors and termination.
- Characterize successful admission independently by exact counts and all
  representation, per-allocation and policy bounds. Bind nonvacuous public
  success, soundness and rejection through Statements/Contract.
- Share arithmetic/priority/equality fixtures between Rust and Lean; use a
  wider native arithmetic oracle without huge allocations.
- Native tests cover both allocation failure points, no allocation on admission
  failure, layout accounting, both input-length mismatches, repeated buffer use
  and an admitted diff/check path. No allocation-failure test exhausts memory.
- Mutate byte multiplication, quota equality, an allocation bound and total
  accounting; require extraction, semantic proof failure and native failure.
  Exercise admission-before-allocation and both native reservation failures.
- Preserve every previous obligation. Full M1e mutation evidence and independent
  review, fuel/slicing, decoder latching, lifecycle and CLI/publication remain
  pending; this slice cannot close M1e.
