import VerifiedDiff.Generated.VdiffVerify
import VerifiedDiff.Spec.Patch
import VerifiedDiff.Spec.Normalization
import VerifiedDiff.Spec.Vdp1
import VerifiedDiff.Spec.Diff
import VerifiedDiff.Spec.SlicedDiff
import VerifiedDiff.Spec.Initialization
import VerifiedDiff.Spec.Plan
import VerifiedDiff.Spec.Admission
import VerifiedDiff.Spec.Workspace
import VerifiedDiff.Spec.Fuel
import VerifiedDiff.Spec.Encoding
import VerifiedDiff.Spec.Coordinator
import VerifiedDiff.Spec.Checking

open Aeneas Aeneas.Std
open VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust

namespace VerifiedDiff.Refinement

def absFuelError : vdiff_contracts.fuel.FuelError → Spec.Fuel.Error
  | .CleanupLimit => .cleanupLimit
  | .ActiveGrant => .activeGrant
  | .ZeroMinimum => .zeroMinimum
  | .Exhausted => .exhausted
  | .BelowMinimum => .belowMinimum
  | .NoGrant => .noGrant
  | .Overreported => .overreported

def absFuelResult {α β} (f : α → β) :
    core.result.Result α vdiff_contracts.fuel.FuelError → Except Spec.Fuel.Error β
  | .Ok x => .ok (f x)
  | .Err e => .error (absFuelError e)

def absLedger (s : vdiff_kernel.fuel.Ledger) : Spec.Fuel.Ledger :=
  ⟨s.computation.val, s.cleanup.val, s.grant.val, s.active, s.cleaning⟩

def absFuelSnapshot (s : vdiff_contracts.fuel.FuelSnapshot) : Spec.Fuel.Ledger :=
  ⟨s.computation.val, s.cleanup.val, s.grant.val, s.active, s.cleaning⟩

/-- The abstraction relation is part of the reviewed contract: public theorem
    statements read Rust values only through these functions. -/
def absOp : vdiff_contracts.patch.Op → Spec.Op
  | .Keep n => .keep n.val
  | .Delete n => .delete n.val
  | .Insert offset n => .insert offset.val n.val

def absError : vdiff_contracts.patch.ApplyError → Spec.Error
  | .ZeroLength => .zeroLength
  | .SourceRange => .sourceRange
  | .LiteralRange => .literalRange
  | .OutputCapacity => .outputCapacity
  | .IncompleteSource => .incompleteSource

def absResult {α β} (f : α → β) : core.result.Result α vdiff_contracts.patch.ApplyError → Except Spec.Error β
  | .Ok x => .ok (f x)
  | .Err e => .error (absError e)

def absKind : vdiff_contracts.span.Kind → Spec.Kind
  | .Keep => .keep
  | .Delete => .delete
  | .Insert => .insert

def absSpan (s : vdiff_contracts.span.Span) : Spec.Span := ⟨absKind s.kind, s.len.val⟩

def absNormalizeError : vdiff_contracts.span.NormalizeError → Spec.NormalizeError
  | .ZeroLength => .zeroLength
  | .LengthOverflow => .lengthOverflow

/-- A successful start index denotes the canonical suffix of the final slice. -/
def absNormalized (buffer : Slice vdiff_contracts.span.Span) :
    core.result.Result Usize vdiff_contracts.span.NormalizeError →
      Except Spec.NormalizeError (List Spec.Span)
  | .Ok start => .ok ((buffer.val.drop start.val).map absSpan)
  | .Err e => .error (absNormalizeError e)

/-! VDP1 decoder abstraction. -/

def absLimits (l : vdiff_contracts.vdp1.Limits) : Spec.Vdp1.Limits :=
  ⟨l.source.val, l.target.val, l.operations.val, l.payload.val⟩

def absDecodeError : vdiff_contracts.vdp1.DecodeError → Spec.Vdp1.Error
  | .BadMagic => .badMagic
  | .UnsupportedVersion => .unsupportedVersion
  | .UnsupportedFlags => .unsupportedFlags
  | .UnsupportedDigest => .unsupportedDigest
  | .ReservedNonzero => .reservedNonzero
  | .LimitExceeded => .limitExceeded
  | .PayloadOverrun => .payloadOverrun
  | .OperationCount => .operationCount
  | .UnknownOpcode => .unknownOpcode
  | .AdjacentKind => .adjacentKind
  | .ZeroLength => .zeroLength
  | .SourceOverrun => .sourceOverrun
  | .TargetOverrun => .targetOverrun
  | .Truncated => .truncated
  | .SourceLength => .sourceLength
  | .TargetLength => .targetLength

def absPhase : vdiff_contracts.vdp1.Phase → Spec.Vdp1.Phase
  | .Opcode => .opcode
  | .Length k bytes count => .length (absKind k) ((bytes.val.take count.val).map (·.val))
  | .Literal r => .literal r.val

/-- The specification state of a decoder. Before the header is complete the
    header is the initial one; afterwards it is decoded from the 144 bytes. -/
def absControl (d : vdp1.Decoder) : Spec.Vdp1.Control :=
  ⟨(d.header_bytes.val.take d.header_len.val).map (·.val),
    if d.header_len.val = 144 then Spec.Vdp1.Header.decode (d.header_bytes.val.map (·.val))
    else Spec.Vdp1.Control.initial.header,
    absPhase d.phase, d.previous.map absKind, d.operations.val, d.source.val, d.target.val,
    d.payload.val⟩

/-- Every decoder a caller can hold satisfies this: `decoder` establishes it and
    `next` preserves it, and the fields are private. -/
def Wf (d : vdp1.Decoder) : Prop :=
  d.header_len.val ≤ 144 ∧
  (d.header_len.val < 144 → d.phase = .Opcode ∧ d.operations.val = 0 ∧ d.source.val = 0 ∧
    d.target.val = 0 ∧ d.payload.val = 0) ∧
  (d.header_len.val = 144 →
    (absControl d).header.sourceLength = d.header.source_length.val ∧
    (absControl d).header.targetLength = d.header.target_length.val ∧
    (absControl d).header.operations = d.header.operations.val ∧
    (absControl d).header.payloadLength = d.header.payload_length.val ∧
    Spec.Vdp1.withinLimits (absLimits d.limits) (absControl d).header = true ∧
    d.operations.val ≤ d.header.operations.val ∧ d.source.val ≤ d.header.source_length.val ∧
    d.target.val ≤ d.header.target_length.val ∧ d.payload.val ≤ d.header.payload_length.val) ∧
  (∀ k bytes count, d.phase = .Length k bytes count → count.val < 8) ∧
  (∀ r, d.phase = .Literal r → 1 ≤ r.val)

/-- A reported header: the event's four length fields with the digests from
    the decoder's header bytes. -/
def headerOf (h : vdiff_contracts.vdp1.Header) (headerBytes : Array U8 144#usize) : Spec.Vdp1.Header :=
  ⟨h.source_length.val, h.target_length.val, h.operations.val, h.payload_length.val,
    ((headerBytes.val.map (·.val)).drop 48).take 32, ((headerBytes.val.map (·.val)).drop 80).take 32,
    ((headerBytes.val.map (·.val)).drop 112).take 32⟩

/-- Specification events reported by one Rust event; literal events are ranges
    of the chunk, and the header digests come from the decoder's header bytes. -/
def absEvent (chunk : List U8) (headerBytes : Array U8 144#usize) :
    vdiff_contracts.vdp1.Event → List Spec.Vdp1.Event
  | .Header h => [.header (headerOf h headerBytes)]
  | .Span s => [.span (absSpan s)]
  | .Literal start len => ((chunk.drop start.val).take len.val).map fun b => .literal b.val

/-- The specification events reported by one call to `next`. -/
def absEvents (chunk : List U8) (d' : vdp1.Decoder) :
    Option vdiff_contracts.vdp1.Event → List Spec.Vdp1.Event
  | none => []
  | some e => absEvent chunk d'.header_bytes e

/-- Where a reported event sits: a header event carries the decoder's admitted
    header, and a literal range lies in the consumed part of the chunk, ending
    at the returned index. -/
def EventShape (i k : Nat) (d' : vdp1.Decoder) : Option vdiff_contracts.vdp1.Event → Prop
  | some (.Header h) => d'.header_len.val = 144 ∧ headerOf h d'.header_bytes = (absControl d').header
  | some (.Literal start len) => i ≤ start.val ∧ start.val + len.val = k
  | _ => True

/-- The applier's staging position stays within the staging buffer it is used with. -/
def ApplierWf (a : vdp1.Applier) (out : Slice U8) : Prop := a.target.val ≤ out.length

def absApplyError : vdiff_contracts.vdp1.ApplyError → Spec.Vdp1.ApplyError
  | .SourceLength => .sourceLength
  | .OutputCapacity => .outputCapacity
  | .Range => .range

/-- The specification application state of an applier and its staging buffer. -/
def absApply (a : vdp1.Applier) (out : Slice U8) : Spec.Vdp1.ApplyState :=
  (a.source.val, a.target.val, out.val.map (·.val))

/-- Outcome of the in-memory driver, in specification terms. -/
def DriverPost (lim : Spec.Vdp1.Limits) (src O0 P : List Nat) :
    core.result.Result Usize vdiff_contracts.vdp1.PatchError → Slice U8 → Prop
  | .Ok n, out' => ∃ c evs, Spec.Vdp1.run lim .initial P = .ok (c, evs) ∧ Spec.Vdp1.finish c = .ok () ∧
      ∃ s, Spec.Vdp1.applyEvents src (0, 0, O0) evs = .ok (s, n.val, out'.val.map (·.val))
  | .Err (.Decode e), _ => Spec.Vdp1.decode lim P = .error (absDecodeError e)
  | .Err (.Apply e), _ => ∃ k c evs, Spec.Vdp1.run lim .initial (P.take k) = .ok (c, evs) ∧
      Spec.Vdp1.applyEvents src (0, 0, O0) evs = .error (absApplyError e)

/-! Reference diff abstraction. -/

def absDiffError : vdiff_contracts.diff.DiffError → Spec.DiffError
  | .Workspace => .workspace
  | .OutputCapacity => .outputCapacity

/-- A successful count denotes the spans before it in the final output slice. -/
def absDiff (out : Slice vdiff_contracts.span.Span) :
    core.result.Result Usize vdiff_contracts.diff.DiffError → Except Spec.DiffError (List Spec.Span)
  | .Ok k => .ok ((out.val.take k.val).map absSpan)
  | .Err e => .error (absDiffError e)

def absPlanError : vdiff_contracts.plan.PlanError → Spec.Plan.Error
  | .ZeroLength => .zeroLength
  | .AdjacentKind => .adjacentKind
  | .SourceOverrun => .sourceOverrun
  | .TargetOverrun => .targetOverrun
  | .UnequalKeep => .unequalKeep
  | .SourceRemainder => .sourceRemainder
  | .TargetRemainder => .targetRemainder

def absPlanResult {α β} (f : α → β) :
    core.result.Result α vdiff_contracts.plan.PlanError → Except Spec.Plan.Error β
  | .Ok x => .ok (f x)
  | .Err e => .error (absPlanError e)

/-- Private Rust fields bind validation to these immutable slices. -/
def PlanWf (p : plan.ValidatedPlan) : Prop :=
  Spec.Plan.Valid p.source.val p.target.val (p.spans.val.map absSpan)

def absEncodeError : vdiff_contracts.encoding.EncodeError → Spec.Encoding.Error
  | .SourceLimit => .sourceLimit
  | .TargetLimit => .targetLimit
  | .OperationLimit => .operationLimit
  | .SizeOverflow => .sizeOverflow
  | .PayloadLimit => .payloadLimit
  | .OutputCapacity => .outputCapacity

def absStorage (s : vdiff_contracts.encoding.Storage) : Spec.Encoding.Storage :=
  ⟨s.payload.val, s.total.val⟩

def absEncodeResult {α β} (f : α → β) :
    core.result.Result α vdiff_contracts.encoding.EncodeError → Except Spec.Encoding.Error β
  | .Ok x => .ok (f x)
  | .Err e => .error (absEncodeError e)

/-- Explicit provider assumption, including normal termination. The supplied
    mathematical function is not assumed to establish byte equality. -/
def DigestProviderSpec {D : Type} (inst : vdiff_contracts.encoding.DigestProvider D)
    (provider : D) (digest : List Nat → List Nat) : Prop :=
  ∀ bytes, inst.digest provider bytes ⦃ d => d.val.map (·.val) = digest (bytes.val.map (·.val)) ⦄

def absEncoded (r : vdiff_contracts.encoding.Encoded) : Spec.Encoding.Storage :=
  absStorage r.storage

def EncodedPolicy (policy : vdiff_contracts.plan.PolicyId) :
    core.result.Result vdiff_contracts.encoding.Encoded vdiff_contracts.encoding.EncodeError → Prop
  | .Ok r => r.policy = policy
  | .Err _ => True

def absWorkspaceError : vdiff_contracts.workspace.WorkspaceError → Spec.Admission.Error
  | .SizeOverflow => .sizeOverflow
  | .CellLimit => .cellLimit

def absWorkspaceResult {α β} (f : α → β) :
    core.result.Result α vdiff_contracts.workspace.WorkspaceError → Except Spec.Admission.Error β
  | .Ok x => .ok (f x)
  | .Err e => .error (absWorkspaceError e)

def absStorageError : vdiff_contracts.workspace.StorageError → Spec.Workspace.Error
  | .SizeOverflow => .sizeOverflow
  | .CellLimit => .cellLimit
  | .SpanLimit => .spanLimit
  | .AllocationLimit => .allocationLimit
  | .ByteLimit => .byteLimit

def absWorkspaceLayout (l : vdiff_contracts.workspace.WorkspaceLayout) : Spec.Workspace.Layout :=
  ⟨l.cell_bytes.val, l.span_bytes.val, l.allocation_max.val⟩

def absWorkspaceLimits (l : vdiff_contracts.workspace.WorkspaceLimits) : Spec.Workspace.Limits :=
  ⟨l.cells.val, l.spans.val, l.bytes.val⟩

def absReferenceStorage (s : vdiff_contracts.workspace.ReferenceStorage) : Spec.Workspace.Storage :=
  ⟨s.cells.val, s.spans.val, s.bytes.val⟩

def absStorageResult {α β} (f : α → β) :
    core.result.Result α vdiff_contracts.workspace.StorageError → Except Spec.Workspace.Error β
  | .Ok x => .ok (f x)
  | .Err e => .error (absStorageError e)

/-- Cell `(i, j)` holds the distance from `A[i..]` to `B[j..]`. -/
def CellOk (A B : List U8) (t : List Usize) (i j : Nat) : Prop :=
  ∃ d, t[i * (B.length + 1) + j]? = some d ∧ d.val = Spec.dist (A.drop i) (B.drop j)

/-- Rows `i..` are filled. -/
def RowsDone (A B : List U8) (t : List Usize) (i : Nat) : Prop :=
  ∀ i' j', i ≤ i' → i' ≤ A.length → j' ≤ B.length → CellOk A B t i' j'

/-- Row `i` is filled from column `j` on. -/
def RowDone (A B : List U8) (t : List Usize) (i j : Nat) : Prop :=
  ∀ j', j ≤ j' → j' ≤ B.length → CellOk A B t i j'

structure SessionRel (s : sliced.Session) (a : Spec.SlicedDiff.State) : Prop where
  cells : Spec.cells s.source.length s.target.length ≤ s.table.length
  i : s.cursor.i.val ≤ s.source.length
  j : s.cursor.j.val ≤ s.target.length
  row : s.cursor.row.val = s.cursor.i.val * (s.target.length + 1)
  spans : s.cursor.spans.val ≤ s.out.length
  processed : s.cursor.processed.val = a.past.length
  word : Spec.SlicedDiff.Word (Spec.trace s.source.val s.target.val) a
  failed : a.failed = s.cursor.failed
  phase : if s.cursor.filling then
      a.cellsLeft = s.cursor.row.val + s.cursor.j.val + 1 ∧ a.past = [] ∧ a.failed = false ∧
        RowsDone s.source.val s.target.val s.table.val (s.cursor.i.val + 1) ∧
        RowDone s.source.val s.target.val s.table.val s.cursor.i.val (s.cursor.j.val + 1)
    else
      a.cellsLeft = 0 ∧ RowsDone s.source.val s.target.val s.table.val 0 ∧
        a.todo = Spec.trace (s.source.val.drop s.cursor.i.val) (s.target.val.drop s.cursor.j.val)
  output : a.failed = false → (s.out.val.take s.cursor.spans.val).map absSpan = Spec.runs a.past

def SessionFrame (s t : sliced.Session) : Prop :=
  t.source = s.source ∧ t.target = s.target ∧ t.table.length = s.table.length ∧
    t.out.length = s.out.length

def SessionBack (s : sliced.Session) (back : sliced.Session → sliced.Session) : Prop :=
  ∀ t, back t = { s with table := t.table, out := t.out }

def SlicedStartPost (source target : Slice U8) (table : Slice Usize)
    (out : Slice vdiff_contracts.span.Span)
    (r : core.result.Result sliced.Session vdiff_contracts.diff.DiffError)
    (back : core.result.Result sliced.Session vdiff_contracts.diff.DiffError →
      Slice Usize × Slice vdiff_contracts.span.Span) : Prop :=
  match r with
  | .Ok s => s.source = source ∧ s.target = target ∧ s.table = table ∧ s.out = out ∧
      SessionRel s (Spec.SlicedDiff.initial source.val target.val) ∧
      ∀ t, back t = match t with | .Ok t => (t.table, t.out) | .Err _ => (table, out)
  | .Err e => e = .Workspace ∧ table.length < Spec.cells source.length target.length ∧
      ∀ t, back t = (table, out)

def absDiffOutcome : vdiff_contracts.slicing.DiffOutcome → Spec.SlicedDiff.Outcome
  | .Yield => .yielded
  | .Complete n => .complete n.val
  | .Failed e => .failed (absDiffError e)

/-- A proof-side composition of actual extracted public calls; no aggregate
    native counter or additional Rust execution path is assumed. -/
def runSliced : List Usize → sliced.Session → Aeneas.Std.Result (Nat × vdiff_contracts.slicing.DiffOutcome × sliced.Session)
  | [], s => do
    let ((r, t), _) ← sliced.advance s 0#usize
    pure (r.work_used.val, r.outcome, t)
  | grant :: rest, s => do
    let ((r, t), _) ← sliced.advance s grant
    let (used, status, u) ← runSliced rest t
    pure (r.work_used.val + used, status, u)

/-- The observations available after consuming a sequence of public calls. -/
def observeSliced (grants : List Usize) (s : sliced.Session) :
    Aeneas.Std.Result (Nat × Spec.SlicedDiff.Outcome × Option (List Spec.Span)) := do
  let (used, status, t) ← runSliced grants s
  let (out, _) ← sliced.into_output t
  pure (used, absDiffOutcome status, out.map (fun o => o.val.map absSpan))

def absInitialization (s : vdiff_kernel.initialization.Initialization) (storage : Storage) :
    Spec.Initialization.State Storage :=
  ⟨List.replicate s.cells.val .cell ++ List.replicate s.spans.val .span, storage, s.failed⟩

def absInitOutcome : vdiff_contracts.initialization.InitOutcome → Spec.Initialization.Outcome
  | .Yield => .yielded
  | .Complete => .complete
  | .Failed => .failed

/-- Explicit callback correspondence and normal-return assumption. Bounds on
    physical writes/allocation are a separate native provider obligation. -/
def InitializationSinkSpec {S Storage : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) (abstract : S → Storage)
    (perform : Spec.Initialization.Action → Storage → Bool × Storage) : Prop :=
  (∀ sink, inst.push_cell sink ⦃ accepted next => (accepted, abstract next) = perform .cell (abstract sink) ⦄) ∧
  (∀ sink, inst.push_span sink ⦃ accepted next => (accepted, abstract next) = perform .span (abstract sink) ⦄)

/-- Finite composition of actual extracted initialization calls. Nat totals do
    not introduce another native counter or another Rust execution path. -/
def runInitialization {S : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) :
    List Usize → vdiff_kernel.initialization.Initialization → S →
      Aeneas.Std.Result (Nat × vdiff_contracts.initialization.InitOutcome ×
        vdiff_kernel.initialization.Initialization × S)
  | [], s, sink => do
    let (r, t, next) ← vdiff_kernel.initialization.advance inst s sink 0#usize
    pure (r.work_used.val, r.outcome, t, next)
  | grant :: rest, s, sink => do
    let (r, t, next) ← vdiff_kernel.initialization.advance inst s sink grant
    let (used, status, u, final) ← runInitialization inst rest t next
    pure (r.work_used.val + used, status, u, final)

def observeInitialization {S Storage : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) (abstract : S → Storage)
    (grants : List Usize) (s : vdiff_kernel.initialization.Initialization) (sink : S) :
    Aeneas.Std.Result (Nat × Spec.Initialization.Outcome × Spec.Initialization.State Storage) := do
  let (used, status, t, next) ← runInitialization inst grants s sink
  pure (used, absInitOutcome status, absInitialization t (abstract next))

/-- Exact settlement of a matching active grant, including isolation of the
    unselected allowance. Report bounds are proved by the invoked service. -/
def SettledReport (before after : vdiff_kernel.fuel.Ledger) (used : Usize)
    (result : core.result.Result Unit vdiff_contracts.fuel.FuelError) : Prop :=
  result = .Ok () ∧ Spec.Fuel.Valid Usize.max (absLedger after) ∧
    Spec.Fuel.potential (absLedger after) + used.val = Spec.Fuel.potential (absLedger before) ∧
    after.active = false ∧ after.grant.val = 0 ∧ after.cleaning = before.cleaning ∧
    (before.cleaning = false → after.cleanup = before.cleanup) ∧
    (before.cleaning = true → after.computation = before.computation)

/-! Job coordinator abstraction. -/

def absJobRef (j : vdiff_contracts.coordinator.JobRef) : Spec.Coordinator.JobRef :=
  ⟨j.job.val, j.request.val, j.generation.val⟩

def absCoordinatorPhase : vdiff_contracts.coordinator.Phase → Spec.Coordinator.Phase
  | .Preparing => .preparing
  | .Diffing => .diffing
  | .Checking => .checking
  | .Encoding => .encoding
  | .Cleaning => .cleaning
  | .Done => .done
  | .Failed => .failed

def absCoordinatorError :
    vdiff_contracts.coordinator.CoordinatorError → Spec.Coordinator.Error
  | .CleanupLimit => .cleanupLimit
  | .Correlation => .correlation
  | .Terminal => .terminal
  | .Phase => .phase
  | .Fuel e => .fuel (absFuelError e)

def absCoordinatorResult {α β} (f : α → β) :
    core.result.Result α vdiff_contracts.coordinator.CoordinatorError →
      Except Spec.Coordinator.Error β
  | .Ok x => .ok (f x)
  | .Err e => .error (absCoordinatorError e)

def absCoordinator (c : vdiff_kernel.coordinator.Coordinator) :
    Spec.Coordinator.Coordinator :=
  ⟨absJobRef c.job, absLedger c.ledger, absCoordinatorPhase c.phase⟩

def absCoordinatorSnapshot (s : vdiff_contracts.coordinator.CoordinatorSnapshot) :
    Spec.Coordinator.Snapshot :=
  ⟨absJobRef s.job, absCoordinatorPhase s.phase, absFuelSnapshot s.fuel⟩

theorem absJobRef_inj {a b : vdiff_contracts.coordinator.JobRef}
    (h : absJobRef a = absJobRef b) : a = b := by
  cases a; cases b
  simp only [absJobRef, Spec.Coordinator.JobRef.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := UScalar.eq_of_val_eq h1
  have e2 := UScalar.eq_of_val_eq h2
  have e3 := UScalar.eq_of_val_eq h3
  subst e1; subst e2; subst e3
  rfl

theorem absLedger_inj {a b : vdiff_kernel.fuel.Ledger}
    (h : absLedger a = absLedger b) : a = b := by
  cases a; cases b
  simp only [absLedger, Spec.Fuel.Ledger.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e1 := UScalar.eq_of_val_eq h1
  have e2 := UScalar.eq_of_val_eq h2
  have e3 := UScalar.eq_of_val_eq h3
  subst e1; subst e2; subst e3; subst h4; subst h5
  rfl

theorem absCoordinatorPhase_inj {a b : vdiff_contracts.coordinator.Phase}
    (h : absCoordinatorPhase a = absCoordinatorPhase b) : a = b := by
  cases a <;> cases b <;> simp_all [absCoordinatorPhase]

theorem absCoordinator_inj {a b : vdiff_kernel.coordinator.Coordinator}
    (h : absCoordinator a = absCoordinator b) : a = b := by
  cases a; cases b
  simp only [absCoordinator, Spec.Coordinator.Coordinator.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := absJobRef_inj h1
  have e2 := absLedger_inj h2
  have e3 := absCoordinatorPhase_inj h3
  subst e1; subst e2; subst e3
  rfl

/-! Checking session abstraction (ADR 0013). -/

/-- Abstract state of a session over the immutable inputs: the remaining spans
    and input suffixes, with the cursor's flags and latched error. -/
def absCursor (source target : Slice U8) (spans : Slice vdiff_contracts.span.Span)
    (c : plan.Cursor) : Spec.Checking.State U8 :=
  { spans := (spans.val.drop c.index.val).map absSpan,
    a := source.val.drop c.s.val,
    b := target.val.drop c.t.val,
    previous := c.previous.map absKind,
    offset := c.offset.val,
    comparing := c.comparing,
    error := c.error.map absPlanError,
    done := c.complete }

def absSession (s : plan.CheckSession) : Spec.Checking.State U8 :=
  absCursor s.source s.target s.spans s.cursor

/-- A reachable cursor: indices and consumed lengths are in range, and its
    abstraction satisfies the specification invariant. Each unit preserves it. -/
def Good (source target : Slice U8) (spans : Slice vdiff_contracts.span.Span)
    (c : plan.Cursor) : Prop :=
  c.index.val ≤ spans.val.length ∧ c.s.val ≤ source.val.length ∧
    c.t.val ≤ target.val.length ∧ Spec.Checking.Inv (absCursor source target spans c)

/-- Outcome of one bounded call, in the specification's vocabulary. -/
def absOutcome : vdiff_contracts.plan.PlanOutcome → Option (Except Spec.Plan.Error Unit)
  | .Yield => none
  | .Complete => some (.ok ())
  | .Failed e => some (.error (absPlanError e))

/-! The bounded spool session (ADR 0017): the staged bytes and the invariant. -/

/-- The staged bytes of a plan, as the closed spool writes them. -/
def Stage (tg : List Nat) (L : List Spec.Span) : List Nat :=
  List.replicate 144 0 ++ Spec.Encoding.payloadFrom tg L

/-- The session invariant: the cursors are the records they have passed, and the
    buffer agrees with the staged bytes before the cursor. Before the header is
    cleared the cursor is at zero. -/
def SpoolInv (target : Slice U8) (spans : Slice vdiff_contracts.span.Span) (out : Slice U8)
    (cleared : Bool) (index t dest : Usize) : Prop :=
  index.val ≤ spans.length ∧
  (cleared = false → index.val = 0 ∧ t.val = 0 ∧ dest.val = 144) ∧
  (cleared = true →
    t.val = Spec.Vdp1.targetCount ((spans.val.map absSpan).take index.val) ∧
    dest.val = 144 + Spec.Plan.payloadSize ((spans.val.map absSpan).take index.val)) ∧
  (out.val.map (·.val)).take (if cleared then dest.val else 0) =
    (Stage (target.val.map (·.val)) (spans.val.map absSpan)).take (if cleared then dest.val else 0) ∧
  144 + Spec.Plan.payloadSize (spans.val.map absSpan) ≤ out.length ∧
  Spec.Vdp1.targetCount (spans.val.map absSpan) ≤ target.length

end VerifiedDiff.Refinement
