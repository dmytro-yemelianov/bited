import VerifiedDiff.Generated.VdiffCheck
import VerifiedDiff.Spec.Patch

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

end VerifiedDiff.Refinement
