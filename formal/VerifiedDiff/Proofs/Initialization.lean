import VerifiedDiff.Spec.Initialization
import VerifiedDiff.Proofs.Slicing

namespace VerifiedDiff.Spec.Initialization

variable {Storage : Type}

theorem rank_decreases (perform : Action → Storage → Bool × Storage) (s : State Storage)
    (h : done s = false) : rank (step perform s) < rank s := by
  obtain ⟨pending, storage, failed⟩ := s
  cases failed <;> simp_all [done]
  cases pending with
  | nil => simp_all
  | cons action rest =>
    simp only [step, rank, Bool.false_eq_true, ↓reduceIte]
    split <;> simp

theorem advance_bounded (perform : Action → Storage → Bool × Storage) (fuel : Nat) (s : State Storage) :
    (advance perform fuel s).1 ≤ fuel := Slicing.bounded _ _ _ _

theorem advance_zero (perform : Action → Storage → Bool × Storage) (s : State Storage) :
    advance perform 0 s = (0, s) := rfl

theorem advance_terminal (perform : Action → Storage → Bool × Storage) (fuel : Nat) (s : State Storage)
    (h : done s = true) : advance perform fuel s = (0, s) := Slicing.terminal _ _ _ _ h

theorem advance_progress (perform : Action → Storage → Bool × Storage) (fuel : Nat) (s : State Storage)
    (hf : 0 < fuel) (h : done s = false) : 0 < (advance perform fuel s).1 := Slicing.progress _ _ _ _ hf h

theorem partitions_eq (perform : Action → Storage → Bool × Storage) (grants : List Nat) (s : State Storage) :
    partitions perform grants s = advance perform grants.sum s := Slicing.partition_eq _ _ _ _

theorem advance_complete (perform : Action → Storage → Bool × Storage) (fuel : Nat) (s : State Storage)
    (hf : rank s ≤ fuel) : done (advance perform fuel s).2 = true :=
  Slicing.completes _ _ rank (rank_decreases perform) _ _ hf

theorem accepts_success (perform : Action → Storage → Bool × Storage)
    (pending : List Action) (storage : Storage) (fuel : Nat)
    (ha : Accepts perform pending storage) (hf : pending.length ≤ fuel) :
    advance perform fuel ⟨pending, storage, false⟩ =
      (pending.length, ⟨[], execute perform pending storage, false⟩) := by
  induction pending generalizing storage fuel with
  | nil =>
    rw [advance_terminal perform fuel _ (by simp [done])]
    rfl
  | cons action rest ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      obtain ⟨hs, ht⟩ := ha
      have hr := ih (perform action storage).2 fuel ht (by simp_all)
      simp only [advance, Slicing.drive, done, Bool.false_or, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, step, hs]
      change _ = (rest.length + 1, (⟨[], execute perform rest (perform action storage).2, false⟩ : State Storage))
      rw [show Slicing.drive (step perform) done fuel
        ⟨rest, (perform action storage).2, false⟩ = _ from hr]

end VerifiedDiff.Spec.Initialization
