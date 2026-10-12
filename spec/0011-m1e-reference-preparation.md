# M1e bounded reference preparation and fuel integration

Status: implemented and refined; focused mutation acceptance is required below. M1e remains open.

## Decision

Replace eager physical initialization of admitted native reference buffers with
an explicit preparation service. Storage is admitted before either fallible
reservation, as in ADR 0008. Reservation produces private pending buffers with
zero lengths and capacities sufficient for their admitted requests. It does not
initialize all elements or expose a usable engine workspace.

The pure initializer lives in `vdiff-kernel` and depends only on contracts. Its
private state records remaining cell/span counts and a latched failure flag.
The contracts define a mutable `InitializationSink` with `push_cell` and
`push_span` operations. Each invocation performs at most one physical element
initialization and reports whether it succeeded. A failed operation must return
normally; provider behavior/termination are an explicit host contract, not a
new Lean axiom. The pure driver invokes the cell operation until cells are
finished, then the span operation, charging one unit per attempt. There is no
unbounded scan, row initialization or range callback within a unit.

`advance(state, sink, grant)` performs at most the grant, including an attempted
initialization that fails, and returns used work plus Yield, Complete or Failed.
Failure is terminal and latched. Zero and terminal calls preserve the entire
state and sink. Every nonterminal state progresses under a positive grant,
including the transition to failure. The decreasing rank is the number of
remaining actions (zero after failure), counted in Nat; the combined counts
need not fit one native grant. Successful work is exactly one unit per slot.

The independent specification is a list of initialization actions interpreted
against an abstract provider state. It does not implement native Vecs or mirror
the Rust pair of countdowns. Provider correspondence relates each actual method
call to the abstract action. The Rust loop must refine this interpreter,
including provider state, failure, exact used work, progress and arbitrary
finite partition equivalence. Provider assumptions must remain visible in
Statements and the axiom audit.

## Native boundary and budgets

The native provider owns no authority to grow allocations. Before every push it
checks both the admitted length and actual Vec capacity. It writes zero to a
cell or a zero-length KEEP span; rejection leaves both buffers unchanged.
Storage, requested limits and buffer fields remain private. Readiness consumes
preparation and requires both lengths to match the admitted requests; a failed
or incomplete preparation cannot expose a reference workspace. No unsafe code,
`set_len`, uninitialized references or hidden `resize` scan is permitted.

Allocation/deallocation and standard-library correctness remain native trust
boundaries. The unit contract bounds driver operations and element writes, not
allocator latency, OS scheduling or wall-clock time. Fault tests must cover each
reservation and provider failure position without forcing machine exhaustion.

Budgeted native preparation and engine adapters receive the existing ledger,
reject computation during cleanup, reserve before dispatch, settle the actual
returned work before interpreting the outcome, and retain unused fuel. They
must never create or refill a budget between calls or phases. Engine execution
holds the borrowed session and an exclusive borrow of that same ledger; it
cannot swap buffers/inputs or accept a caller-supplied work report. The Lean
bridge composes actual extracted initializer/engine reports with settlement.
The later job coordinator must establish job/request/generation correlation and
own the unique ledger across checking, encoding, I/O and cleanup too.

Keep workspace ownership outside the borrowed execution object. This avoids a
self-referential native owner and preserves the no-unsafe rule. Compatibility
helpers must use the same initialization/engine machines; no second eager
implementation may remain. Strict checking is still synchronous until its own
slice, so this checkpoint must not claim a completely budgeted host pipeline.

## Acceptance

Pin independent semantics and public statements before claiming refinement.
Register actual generated constructor, status, advance and helper coverage;
include provider-state correspondence and zero/terminal identity. Test shared
per-call traces, every small grant partition, provider failure latching and
native buffer readiness/capacity guards. Test one ledger through preparation
and DP, including zero requests, exact exhaustion, unused reservations, repeated
terminal calls and a protected cleanup allowance. Semantic mutations must
extract and fail proof goals, with native failures and restored controls.

Job-wide snapshot/staging admission, bounded checking/codec/digest/cleanup,
decoder latching, lifecycle/capabilities/cancellation/commit, publication and CLI
remain in the active M1e goal. Full milestone evidence and independent review
are required before closure.
