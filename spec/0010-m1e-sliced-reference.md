# M1e bounded reference diff session

Status: implemented and refined; focused mutation acceptance is required below. M1e remains open.

## Decision

Add a private `vdiff-engine::sliced::Session` which borrows both immutable byte
inputs and both mutable workspace slices for its whole lifetime. It cannot be
copied or cloned. A caller cannot change input identity, the DP table or the
output prefix between calls through safe Rust. Construction checks the distance
table before any mutation; an insufficient table returns `Workspace` unchanged.
The caller still admits/allocates physical storage separately (ADRs 0007–0008).

`advance(session, grant)` takes ownership and returns a report plus the updated
session. The report contains work actually used and `Yield`, `Complete(count)`
or `Failed(OutputCapacity)`. Every normal return reports at most the grant,
including the unit that discovers an output-capacity failure. Completion and
failure are terminal and latched; further calls report the same outcome with
zero work. Zero grant reports the current outcome without changing any state.
Every nonterminal session makes progress with a positive grant; its minimum
useful grant is one. The coordinator reserves and settles grants through ADR
0009 before interpreting outcomes. The session itself does not replenish or
authenticate a job budget.

The pinned Aeneas rejected `&mut Session`/`&Session` signatures containing mutable
slice references with "Can't copy a mutable borrow" and "Unreachable" errors.
Threading session ownership explicitly extracts successfully without custom
models or changed tool pins. Private scalar cursor helpers avoid nested mutable
borrows. `into_output(session)` consumes the session and exposes only a completed
immutable span prefix; consuming a yielded or failed session returns `None`.
This preserves the same input/storage binding while making borrow restoration
explicit in the generated model. Those generated backward functions are part
of the correspondence obligations.

Named units have a fixed bound on scalar operations and array accesses:

- **DistanceCell:** compute and write one suffix-distance cell, including a
  boundary cell. A row/phase change is part of the last cell in that row/phase.
- **TraceTransition:** choose one policy transition, attempt its canonical
  append/extension, and advance cursors on success. A capacity error consumes
  this unit. Detecting completion is part of the last successful transition.

Terminal inspection and dispatch accounting are constant overhead with no
scans. No unit is a row, an entire trace, or a data-dependent span comparison.
The policy is exactly `dp-delete-first-v1`, including deletion on equal costs.
The engine allocates nothing. Row offsets avoid native nonlinear arithmetic.
Work counts are not wall-clock deadlines or allocator/I/O bounds.

The independent specification counts the remaining cells and consumes the
semantic policy trace, collecting its processed prefix. It does not implement
the Rust distance table. Refinement must connect partially filled table rows
to suffix distances and the Rust trace cursors/output to the semantic prefix.
A generic bounded-driver theorem proves exact semantic state/work composition
for arbitrary finite partitions and completion from a decreasing natural rank.
The extracted Rust start, step, loop, advance, outcome and output functions are
connected by `SessionRel`, including error paths and generated backward borrow
functions. `runSliced` and `observeSliced` are proof-side compositions of actual
extracted public calls, not a separate runtime implementation. Equal sums of
representable grants give equal reported work, terminal/yielded outcome and
optional completed script; the aggregate Nat sum need not fit one usize. Zero
and terminal calls additionally preserve the entire concrete session exactly.
With a sum at least cells plus policy-trace length, output is exactly the
established policy script iff it fits; otherwise the result is OutputCapacity.
All conditions and the relation are pinned independently in Statements.

## Integration and acceptance

Bind construction, single-step preservation, bounded advance, zero/terminal
behavior, useful-grant progress, policy-correct success, precise capacity
failure and partition independence in Statements/Contract and the proof map.
Eighteen shared traces pin per-call work/outcomes and final visibility in native
tests and kernel-checked Lean; each instantiates an extracted Rust API theorem.
Exhaustive native tests compare all 65,025 binary pairs of length at most seven
with the established reference policy under three grant patterns and test
insufficient output capacity under two patterns. Mutations must extract and fail semantic proof goals and
native tests, including work charging and phase/cursor boundaries.

The current native constructor still eagerly initializes buffers with `resize`.
Replace that with reserved capacity and bounded safe initialization before
claiming a fully sliced host path. Checking, encoding, digest scans, snapshot
acquisition and charged cleanup also need their own bounded adapters. The
eventual unsliced convenience APIs must drive these same state machines under
one cumulative ledger. Decoder latching, coordinator/capability/cancellation/
publication/CLI work and full milestone evidence/review remain part of M1e.
