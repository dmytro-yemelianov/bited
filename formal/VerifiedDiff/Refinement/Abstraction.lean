import VerifiedDiff.Generated.VdiffCheck
import VerifiedDiff.Spec.Patch
import VerifiedDiff.Spec.Normalization
import VerifiedDiff.Spec.Vdp1

open Aeneas Aeneas.Std
open VerifiedDiffRust

namespace VerifiedDiff.Refinement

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

end VerifiedDiff.Refinement
