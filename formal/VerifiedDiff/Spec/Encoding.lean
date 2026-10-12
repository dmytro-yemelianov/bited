import VerifiedDiff.Spec.Plan

namespace VerifiedDiff.Spec.Encoding

inductive Error where
  | sourceLimit | targetLimit | operationLimit | sizeOverflow | payloadLimit | outputCapacity
  deriving DecidableEq, Repr

structure Storage where
  payload : Nat
  total : Nat
  deriving DecidableEq, Repr

/-- Exact storage requirements; quotas are independent of semantic validity.
    The platform bound includes the header, not just the payload. -/
def storage (max : Nat) (limits : Vdp1.Limits) (source target : Nat)
    (spans : List Span) : Except Error Storage :=
  if limits.source < source then .error .sourceLimit
  else if limits.target < target then .error .targetLimit
  else if limits.operations < spans.length then .error .operationLimit
  else if max < 144 + Plan.payloadSize spans then .error .sizeOverflow
  else if limits.payload < Plan.payloadSize spans then .error .payloadLimit
  else .ok ⟨Plan.payloadSize spans, 144 + Plan.payloadSize spans⟩

/-- Admission for an actual staging capacity, checked after all size/limit
    checks. It does not create a document or assert any digest property. -/
def preflight (max : Nat) (limits : Vdp1.Limits) (source target : Nat)
    (spans : List Span) (capacity : Nat) : Except Error Storage :=
  (storage max limits source target spans).bind fun sizes =>
    if capacity < sizes.total then .error .outputCapacity else .ok sizes

/-- Target consumption of one plan span. -/
def advance (s : Span) : Nat := if s.kind = .delete then 0 else s.count

/-- One wire record, with INSERT bytes read directly from the remaining target. -/
def chunk (target : List Nat) (s : Span) : List Nat :=
  Vdp1.opcode s.kind :: Vdp1.u64 s.count ++
    (if s.kind = .insert then target.take s.count else [])

def payloadFrom : List Nat → List Span → List Nat
  | _, [] => []
  | target, s :: rest => chunk target s ++ payloadFrom (target.drop (advance s)) rest

/-- Staging has invalid magic until header/digest finalization. -/
def staged (target : List Nat) (spans : List Span) : List Nat :=
  List.replicate 144 0 ++ Vdp1.payload (Plan.literals target spans) spans

def spool (max : Nat) (limits : Vdp1.Limits) (sourceLength : Nat)
    (target : List Nat) (spans : List Span) (out : List Nat) :
    Except Error Storage × List Nat :=
  match preflight max limits sourceLength target.length spans out.length with
  | .error e => (.error e, out)
  | .ok sizes => (.ok sizes, write out 0 (staged target spans))

/-- Complete byte encoding, conditional on the chosen host digest function.
    Policy identity is detached and does not affect any wire byte. -/
def encode (digest : List Nat → List Nat) (max : Nat) (limits : Vdp1.Limits)
    (source target : List Nat) (spans : List Span) (out : List Nat) :
    Except Error Storage × List Nat :=
  match preflight max limits source.length target.length spans out.length with
  | .error e => (.error e, out)
  | .ok sizes => (.ok sizes, write out 0 (Plan.lower digest source target spans).encode)

end VerifiedDiff.Spec.Encoding
