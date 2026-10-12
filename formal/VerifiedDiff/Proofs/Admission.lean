import VerifiedDiff.Spec.Admission
import Aeneas

namespace VerifiedDiff.Spec.Admission

/-- Admission does not silently restrict the inputs beyond the two bounds. -/
theorem referenceCells_ok_iff (max limit n m count : Nat) :
    referenceCells max limit n m = .ok count ↔
      Fits max limit n m ∧ count = cells n m := by
  simp only [referenceCells, Fits]
  split_ifs <;> simp_all <;> omega

/-- Failure categories include their exact priority when both limits fail. -/
theorem referenceCells_error_iff (max limit n m : Nat) (e : Error) :
    referenceCells max limit n m = .error e ↔
      (e = .sizeOverflow ∧ max < cells n m) ∨
      (e = .cellLimit ∧ cells n m ≤ max ∧ limit < cells n m) := by
  cases e <;> simp only [referenceCells] <;> split_ifs <;> simp_all <;> omega

theorem referenceCells_empty (max limit : Nat) (hm : 1 ≤ max) (hl : 1 ≤ limit) :
    referenceCells max limit 0 0 = .ok 1 := by
  simp [referenceCells, cells, show ¬max < 1 by omega, show ¬limit < 1 by omega]

end VerifiedDiff.Spec.Admission
