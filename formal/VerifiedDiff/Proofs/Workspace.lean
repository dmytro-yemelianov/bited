import VerifiedDiff.Spec.Workspace
import Aeneas

namespace VerifiedDiff.Spec.Workspace

theorem referenceStorage_ok_iff (max : Nat) (layout : Layout) (limits : Limits)
    (n m : Nat) (s : Storage) :
    referenceStorage max layout limits n m = .ok s ↔
      Fits max layout limits n m ∧ s = required layout n m := by
  simp only [referenceStorage, bufferBytes, Fits, required]
  split_ifs <;> simp_all [Bind.bind, Except.bind]
  all_goals split_ifs <;> simp_all [eq_comm]

end VerifiedDiff.Spec.Workspace
