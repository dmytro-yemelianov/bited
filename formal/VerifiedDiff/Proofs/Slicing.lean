import VerifiedDiff.Spec.Slicing
import Aeneas

namespace VerifiedDiff.Spec.Slicing

variable {S : Type}

theorem terminal (step : S → S) (done : S → Bool) (fuel : Nat) (s : S)
    (h : done s = true) : drive step done fuel s = (0, s) := by
  cases fuel <;> simp [drive, h]

theorem bounded (step : S → S) (done : S → Bool) (fuel : Nat) (s : S) :
    (drive step done fuel s).1 ≤ fuel := by
  induction fuel generalizing s with
  | zero => simp [drive]
  | succ fuel ih =>
    simp only [drive]
    split
    · simp
    · have := ih (step s); simp; omega

theorem progress (step : S → S) (done : S → Bool) (fuel : Nat) (s : S)
    (hf : fuel > 0) (h : done s = false) : (drive step done fuel s).1 > 0 := by
  cases fuel with
  | zero => omega
  | succ f => simp [drive, h]

theorem compose (step : S → S) (done : S → Bool) (first second : Nat) (s : S) :
    drive step done (first + second) s =
      let a := drive step done first s
      let b := drive step done second a.2
      (a.1 + b.1, b.2) := by
  induction first generalizing s with
  | zero => simp [drive]
  | succ first ih =>
    rw [Nat.succ_add]
    simp only [drive]
    split
    · rename_i h
      simp [terminal step done second s h]
    · rw [ih]
      simp [Nat.add_assoc, Nat.add_comm]

theorem completes (step : S → S) (done : S → Bool) (rank : S → Nat)
    (decreases : ∀ s, done s = false → rank (step s) < rank s)
    (fuel : Nat) (s : S) (enough : rank s ≤ fuel) :
    done (drive step done fuel s).2 = true := by
  induction fuel generalizing s with
  | zero =>
    simp only [drive]
    by_cases h : done s = true
    · exact h
    · have hd := decreases s (by simpa using h); omega
  | succ fuel ih =>
    simp only [drive]
    split
    · assumption
    · rename_i h
      exact ih (step s) (by have := decreases s (by simpa using h); omega)

theorem partition_eq (step : S → S) (done : S → Bool) (grants : List Nat) (s : S) :
    partition step done grants s = drive step done grants.sum s := by
  induction grants generalizing s with
  | nil => simp [partition, drive]
  | cons fuel rest ih =>
    simp only [partition, List.sum_cons, ih]
    exact (compose step done fuel rest.sum s).symm

theorem partition_complete (step : S → S) (done : S → Bool) (rank : S → Nat)
    (decreases : ∀ s, done s = false → rank (step s) < rank s)
    (grants : List Nat) (s : S) (enough : rank s ≤ grants.sum) :
    done (partition step done grants s).2 = true := by
  rw [partition_eq]
  exact completes step done rank decreases grants.sum s enough

end VerifiedDiff.Spec.Slicing
