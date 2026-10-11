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

end VerifiedDiff.Spec.Encoding
