import VerifiedDiff.Spec.Diff

namespace VerifiedDiff.Spec.Admission

inductive Error where
  | sizeOverflow | cellLimit
  deriving DecidableEq, Repr

/-- Declarative admission of the exact reference table, in cells, not bytes. -/
def Fits (max limit n m : Nat) : Prop :=
  cells n m ≤ max ∧ cells n m ≤ limit

def referenceCells (max limit n m : Nat) : Except Error Nat :=
  if max < cells n m then .error .sizeOverflow
  else if limit < cells n m then .error .cellLimit
  else .ok (cells n m)

end VerifiedDiff.Spec.Admission
