import VerifiedDiff.Spec.Digest

/-! Specification theorems for the bounded digest scan (ADR 0018). -/

namespace VerifiedDiff.Spec.Digest

/-- Two consecutive takes from the same offset are one take of the sum. -/
theorem take_drop_add {α : Type} (l : List α) (o n m : Nat) :
    (l.drop o).take n ++ ((l.drop (o + n)).take m) = (l.drop o).take (n + m) := by
  rw [List.take_add, List.drop_drop]

/-- The bytes fed from `o` are the input's bytes from `o`, up to the grants' total
    and the end of the input. -/
theorem fedFrom_eq {α : Type} (input : List α) (total : Nat) (gs : List Nat) (o : Nat) :
    fedFrom input total o gs = (input.drop o).take (min (total - o) gs.sum) := by
  induction gs generalizing o with
  | nil => simp [fedFrom, scanFrom]
  | cons g gs ih =>
    have hstep : fedFrom input total o (g :: gs) =
        (input.drop o).take (chunkLen total o g) ++ fedFrom input total (o + chunkLen total o g) gs := by
      simp [fedFrom, scanFrom]
    rw [hstep, ih, take_drop_add, List.sum_cons]
    congr 1
    unfold chunkLen
    omega

/-- A scan from zero feeds exactly the input's prefix of the granted total. -/
theorem fed_eq {α : Type} (input : List α) (total : Nat) (gs : List Nat) :
    fed input total gs = input.take (min total gs.sum) := by
  unfold fed
  rw [fedFrom_eq]
  simp

/-- With grants that reach the end and an input of the total length, the scan
    feeds the whole input, in order, once. -/
theorem fed_complete {α : Type} (input : List α) (total : Nat) (gs : List Nat)
    (hlen : input.length = total) (hsum : total ≤ gs.sum) :
    fed input total gs = input := by
  rw [fed_eq, Nat.min_eq_left hsum, ← hlen, List.take_length]

end VerifiedDiff.Spec.Digest
