import VerifiedDiff.Spec.Diff
import VerifiedDiff.Spec.Slicing

namespace VerifiedDiff.Spec.SlicedDiff

/-- A semantic trace prefix, independent of the concrete DP table and cursors. -/
structure State where
  cellsLeft : Nat
  past : List Kind
  todo : List Kind
  failed : Bool
  deriving DecidableEq, Repr

def initial {α : Type} [DecidableEq α] (a b : List α) : State :=
  ⟨cells a.length b.length, [], trace a b, false⟩

def done (s : State) : Bool := s.failed || (s.cellsLeft == 0 && s.todo.isEmpty)

def step (capacity : Nat) (s : State) : State :=
  if s.failed then s
  else if s.cellsLeft > 0 then { s with cellsLeft := s.cellsLeft - 1 }
  else match s.todo with
    | [] => s
    | kind :: rest =>
      if capacity < (runs (s.past ++ [kind])).length then { s with failed := true }
      else { s with past := s.past ++ [kind], todo := rest }

def rank (s : State) : Nat := if s.failed then 0 else s.cellsLeft + s.todo.length

def advance (capacity fuel : Nat) (s : State) : Nat × State :=
  Slicing.drive (step capacity) done fuel s

def partitions (capacity : Nat) (grants : List Nat) (s : State) : Nat × State :=
  Slicing.partition (step capacity) done grants s

def Word (script : List Kind) (s : State) : Prop := s.past ++ s.todo = script

def Good (capacity : Nat) (script : List Kind) (s : State) : Prop :=
  Word script s ∧ s.failed = false ∧ (runs script).length ≤ capacity

inductive Outcome where
  | yielded | complete (spans : Nat) | failed (error : DiffError)
  deriving DecidableEq, Repr

def outcome (s : State) : Outcome :=
  if s.failed then .failed .outputCapacity
  else if done s then .complete (runs s.past).length
  else .yielded

end VerifiedDiff.Spec.SlicedDiff
