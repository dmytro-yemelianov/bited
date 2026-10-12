import VerifiedDiff.Spec.SlicedDiff
import VerifiedDiff.Proofs.Slicing
import VerifiedDiff.Proofs.Diff

namespace VerifiedDiff.Spec.SlicedDiff

theorem step_word (capacity : Nat) (script : List Kind) (s : State)
    (h : Word script s) : Word script (step capacity s) := by
  unfold step
  split_ifs
  · exact h
  · exact h
  · cases ht : s.todo with
    | nil => exact h
    | cons kind rest =>
      dsimp only
      split
      · simpa [Word, ht] using h
      · simpa [Word, List.append_assoc, ht] using h

theorem step_good (capacity : Nat) (script : List Kind) (s : State)
    (h : Good capacity script s) : Good capacity script (step capacity s) := by
  obtain ⟨hw, hf, hc⟩ := h
  refine ⟨step_word capacity script s hw, ?_, hc⟩
  unfold step
  simp only [hf, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · cases ht : s.todo with
    | nil => exact hf
    | cons kind rest =>
      have he : (s.past ++ [kind]) ++ rest = script := by
        simpa [Word, List.append_assoc, ht] using hw
      have hp := runs_append_length (s.past ++ [kind]) rest
      rw [he] at hp
      have hb : ¬capacity < (runs (s.past ++ [kind])).length := by omega
      simp [hb, hf]

theorem step_prefix (capacity : Nat) (s : State)
    (h : (runs s.past).length ≤ capacity) :
    (runs (step capacity s).past).length ≤ capacity := by
  unfold step
  split_ifs
  · exact h
  · exact h
  · cases s.todo <;> simp_all
    split_ifs <;> simp_all

theorem rank_decreases (capacity : Nat) (s : State) (h : done s = false) :
    rank (step capacity s) < rank s := by
  obtain ⟨cells, past, todo, failed⟩ := s
  cases failed <;> simp_all [done]
  cases cells with
  | succ n => simp [step, rank]
  | zero =>
    cases todo with
    | nil => simp_all
    | cons kind rest =>
      simp only [step, rank, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl]
      split_ifs <;> simp_all [rank]

theorem advance_bounded (capacity fuel : Nat) (s : State) :
    (advance capacity fuel s).1 ≤ fuel := Slicing.bounded _ _ _ _

theorem advance_zero (capacity : Nat) (s : State) : advance capacity 0 s = (0, s) := rfl

theorem advance_terminal (capacity fuel : Nat) (s : State) (h : done s = true) :
    advance capacity fuel s = (0, s) := Slicing.terminal _ _ _ _ h

theorem advance_progress (capacity fuel : Nat) (s : State)
    (hf : fuel > 0) (h : done s = false) : (advance capacity fuel s).1 > 0 :=
  Slicing.progress _ _ _ _ hf h

theorem partitions_eq (capacity : Nat) (grants : List Nat) (s : State) :
    partitions capacity grants s = advance capacity grants.sum s :=
  Slicing.partition_eq _ _ _ _

theorem advance_complete (capacity fuel : Nat) (s : State) (h : rank s ≤ fuel) :
    done (advance capacity fuel s).2 = true :=
  Slicing.completes _ _ rank (rank_decreases capacity) _ _ h

theorem advance_word (capacity fuel : Nat) (script : List Kind) (s : State)
    (h : Word script s) : Word script (advance capacity fuel s).2 := by
  induction fuel generalizing s with
  | zero => exact h
  | succ fuel ih =>
    unfold advance Slicing.drive
    split
    · exact h
    · exact ih _ (step_word capacity script s h)

theorem advance_good (capacity fuel : Nat) (script : List Kind) (s : State)
    (h : Good capacity script s) : Good capacity script (advance capacity fuel s).2 := by
  induction fuel generalizing s with
  | zero => exact h
  | succ fuel ih =>
    unfold advance Slicing.drive
    split
    · exact h
    · exact ih _ (step_good capacity script s h)

theorem advance_prefix (capacity fuel : Nat) (s : State)
    (h : (runs s.past).length ≤ capacity) :
    (runs (advance capacity fuel s).2.past).length ≤ capacity := by
  induction fuel generalizing s with
  | zero => exact h
  | succ fuel ih =>
    unfold advance Slicing.drive
    split
    · exact h
    · exact ih _ (step_prefix capacity s h)

theorem terminal_script (script : List Kind) (s : State) (hw : Word script s)
    (hd : done s = true) (hf : s.failed = false) : runs s.past = runs script := by
  have hdone : s.cellsLeft = 0 ∧ s.todo = [] := by simpa [done, hf] using hd
  have ht := hdone.2
  simpa [Word, ht] using congrArg runs hw

theorem initial_complete {α : Type} [DecidableEq α] (a b : List α)
    (capacity fuel : Nat) (hf : cells a.length b.length + (trace a b).length ≤ fuel) :
    let result := (advance capacity fuel (initial a b)).2
    done result = true ∧
      (result.failed = false ↔ (diff a b).length ≤ capacity) ∧
      (result.failed = false → runs result.past = diff a b) := by
  let s := initial a b
  let t := (advance capacity fuel s).2
  have hw : Word (trace a b) s := rfl
  have ht : Word (trace a b) t := advance_word capacity fuel _ s hw
  have hd : done t = true := advance_complete capacity fuel s (by simpa [s, initial, rank] using hf)
  have hp : (runs t.past).length ≤ capacity := advance_prefix capacity fuel s (by simp [s, initial, runs])
  have hs : t.failed = false → runs t.past = diff a b := fun h => terminal_script _ t ht hd h
  refine ⟨hd, ⟨?_, ?_⟩, hs⟩
  · intro h; rw [hs h] at hp; exact hp
  · intro h
    exact (advance_good capacity fuel _ s ⟨hw, rfl, h⟩).2.1

end VerifiedDiff.Spec.SlicedDiff
