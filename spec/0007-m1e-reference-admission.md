# M1e reference-table cell admission

Status: implementation slice; M1e remains open.

## Decision

Add a pure `vdiff-kernel::admission::reference_cells(n, m, max_cells)` function.
It returns the exact `(n + 1) * (m + 1)` table count as `usize`, or a typed
`WorkspaceError`. It allocates nothing, reads no buffers, and runs in bounded
constant work. The new `no_std` kernel depends only on contracts, never on
engine code. Its table formula is independently related to the reference
engine's existing specification and extracted `cells` function in Lean.

Precedence is `SizeOverflow` if the mathematical count exceeds `usize::MAX`,
then `CellLimit` if it exceeds the caller's inclusive limit. Equality at either
bound is accepted. Empty inputs still need one table cell. This is a capacity
request, not a reservation, capability, or job token. No state is changed by
success or failure; returned counts cannot authorize publication.

The implementation guards both successor additions, then multiplication by a
division check, and only then compares the exact count with the policy limit.
The independent specification uses unbounded natural-number multiplication,
not the division-based implementation. Proofs must characterize successful
admission declaratively, establish exact error precedence and normal termination
on every represented input, and connect success to the existing engine count.

## Scope

This supplies section 7.1's configured cell-limit decision before any table
allocation. A future native driver must call it and use the returned count
before allocating; that integration is not present in this slice. The API does
not convert cells to bytes or enforce `max_workspace_bytes`, account for span
storage/input snapshots, guarantee allocator success, or implement fuel/slicing.
Do not remove those M1e obligations or describe this as complete job admission.
The existing unsliced engine remains a low-level caller-buffer API.

## Acceptance

- Rust and independent Nat specifications agree for all native input lengths
  and limits, including overflow and overlapping failures.
- Success is possible exactly when the count fits both native representation
  and the inclusive quota, and reports the exact engine table requirement.
- Statements/Contract bind public refinement, success, rejection, soundness,
  termination and engine-count correspondence claims.
- Shared cases cover empty inputs, nonempty requests, exact/below/above limits,
  successor and product overflow, native MAX and MAX-1, and error precedence.
  Native arithmetic is checked against an independent u128 oracle without
  allocating enormous buffers. Kernel-checked fixtures cover the specification
  and instantiate the extracted implementation on portable represented cases.
- Mutants change quota inclusivity, the quota error and the reported count;
  each must extract, fail a semantic proof obligation, and fail native tests.
  Configuration checks cover the new kernel and prohibit an engine dependency.
- The existing 110 obligations, native suites and fresh extraction remain valid.
