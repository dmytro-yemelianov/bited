import VerifiedDiff.Spec.Cleanup
import Aeneas

/-! Specification theorems for the bounded cleanup scan (ADR 0016). -/

namespace VerifiedDiff.Spec.Cleanup

theorem length_zeroRange (buf : List Nat) (a b : Nat) :
    (zeroRange buf a b).length = buf.length := by
  simp [zeroRange]

theorem zeroRange_self (buf : List Nat) (a : Nat) : zeroRange buf a a = buf := by
  unfold zeroRange
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp [List.getElem_mapIdx]

theorem loopEnd_gt (len grant i used : Nat) (hi : i < len) (hu : used < grant) :
    i < loopEnd len grant i used := by
  unfold loopEnd
  split_ifs <;> omega

theorem loopEnd_step (len grant i used : Nat) (hi : i < len) (hu : used < grant) :
    loopEnd len grant (i + 1) (used + 1) = loopEnd len grant i used := by
  unfold loopEnd
  split_ifs <;> omega

theorem loopEnd_done (len grant i used : Nat) (h : len ≤ i ∨ grant ≤ used) :
    loopEnd len grant i used = i := by
  unfold loopEnd
  split_ifs <;> omega

theorem stop_eq_loopEnd (len n g : Nat) : stop len n g = loopEnd len g n 0 := by
  unfold stop loopEnd
  simp

/-- Zeroing the cursor's byte first and then the rest equals zeroing the whole range. -/
theorem zeroRange_set (L : List Nat) (i E : Nat) (h : i < E) (hi : i < L.length) :
    zeroRange L i E = zeroRange (L.set i 0) (i + 1) E := by
  unfold zeroRange
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_mapIdx, List.getElem_set]
    split_ifs <;> first | rfl | omega | simp_all

theorem stop_ge (len n g : Nat) : n ≤ stop len n g := by
  unfold stop
  split <;> omega

theorem stop_le (len n g : Nat) (h : n ≤ len) : stop len n g ≤ len := by
  unfold stop
  split <;> omega

theorem stop_zero (len n : Nat) : stop len n 0 = n := by
  unfold stop
  split <;> omega

theorem stop_mono (len n g h : Nat) : stop len n g ≤ stop len n (g + h) := by
  unfold stop
  split <;> omega

theorem stop_stop (len n g h : Nat) :
    stop len (stop len n g) h = stop len n (g + h) := by
  unfold stop
  split_ifs <;> omega

theorem zeroRange_zeroRange (buf : List Nat) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    zeroRange (zeroRange buf a b) b c = zeroRange buf a c := by
  unfold zeroRange
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_mapIdx]
    split_ifs <;> first | rfl | omega | simp_all

/-- The closed form: any sequence of scans from `next` zeroes exactly the range
    the total grant reaches, with work equal to that range. -/
theorem drive_closed (buf : List Nat) (next : Nat) (gs : List Nat) :
    drive buf next gs =
      (zeroRange buf next (stop buf.length next gs.sum),
        stop buf.length next gs.sum, stop buf.length next gs.sum - next) := by
  induction gs generalizing buf next with
  | nil =>
    simp only [drive, List.sum_nil]
    rw [stop_zero, zeroRange_self]
    simp
  | cons g gs ih =>
    have h1 := stop_ge buf.length next g
    have h2 := stop_mono buf.length next g gs.sum
    dsimp only [drive, scrub]
    rw [ih, length_zeroRange, stop_stop, List.sum_cons,
      zeroRange_zeroRange buf next _ _ h1 h2]
    simp only [Prod.mk.injEq, true_and]
    omega

/-- One step never exceeds its grant or the bytes remaining after the cursor. -/
theorem scrub_bounded (buf : List Nat) (n g : Nat) :
    (scrub buf n g).2.1 ≤ g ∧ (scrub buf n g).2.1 ≤ buf.length - n := by
  unfold scrub
  dsimp only
  unfold stop
  constructor <;> split_ifs <;> omega

theorem zeroRange_getD (buf : List Nat) (a b j : Nat) (ha : a ≤ j) (hb : j < b)
    (hj : j < buf.length) : (zeroRange buf a b).getD j 0 = 0 := by
  unfold zeroRange
  rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  simp [hj, ha, hb]

/-- A complete scan: once the grants reach the end of the buffer, the cursor is
    at the end, the work is the bytes remaining, and every byte from the start
    is zero. -/
theorem drive_complete (buf : List Nat) (n : Nat) (gs : List Nat)
    (hn : n ≤ buf.length) (hs : buf.length ≤ n + gs.sum) :
    (drive buf n gs).2.1 = buf.length ∧ (drive buf n gs).2.2 = buf.length - n ∧
      ∀ j, n ≤ j → j < buf.length → (drive buf n gs).1.getD j 0 = 0 := by
  have hstop : stop buf.length n gs.sum = buf.length := by
    unfold stop
    split <;> omega
  rw [drive_closed, hstop]
  dsimp only
  refine ⟨rfl, rfl, fun j hj hlt => ?_⟩
  exact zeroRange_getD buf n buf.length j hj hlt hlt

/-- Partitions of the same total grant give the same result. -/
theorem drive_partitions (buf : List Nat) (n : Nat) (gs gs' : List Nat)
    (h : gs.sum = gs'.sum) : drive buf n gs = drive buf n gs' := by
  rw [drive_closed, drive_closed, h]

/-- Work never exceeds the grants given or the bytes remaining. -/
theorem drive_bounded (buf : List Nat) (n : Nat) (gs : List Nat) :
    (drive buf n gs).2.2 ≤ gs.sum ∧ (drive buf n gs).2.2 ≤ buf.length - n := by
  rw [drive_closed]
  dsimp only
  unfold stop
  constructor <;> split_ifs <;> omega

end VerifiedDiff.Spec.Cleanup
