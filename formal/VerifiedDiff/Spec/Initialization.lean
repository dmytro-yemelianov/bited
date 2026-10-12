import VerifiedDiff.Spec.Slicing

namespace VerifiedDiff.Spec.Initialization

inductive Action where
  | cell | span
  deriving DecidableEq, Repr

structure State (Storage : Type) where
  pending : List Action
  storage : Storage
  failed : Bool
  deriving DecidableEq, Repr

def initial (cells spans : Nat) (storage : Storage) : State Storage :=
  ⟨List.replicate cells .cell ++ List.replicate spans .span, storage, false⟩

def done (s : State Storage) : Bool := s.failed || s.pending.isEmpty

def step (perform : Action → Storage → Bool × Storage) (s : State Storage) : State Storage :=
  if s.failed then s
  else match s.pending with
    | [] => s
    | action :: rest =>
      let (accepted, storage) := perform action s.storage
      if accepted then ⟨rest, storage, false⟩ else ⟨s.pending, storage, true⟩

def rank (s : State Storage) : Nat := if s.failed then 0 else s.pending.length

def advance (perform : Action → Storage → Bool × Storage) (fuel : Nat) (s : State Storage) :=
  Slicing.drive (step perform) done fuel s

def partitions (perform : Action → Storage → Bool × Storage) (grants : List Nat) (s : State Storage) :=
  Slicing.partition (step perform) done grants s

inductive Outcome where
  | yielded | complete | failed
  deriving DecidableEq, Repr

def outcome (s : State Storage) : Outcome :=
  if s.failed then .failed else if s.pending.isEmpty then .complete else .yielded

/-- A provider that accepts every action in the current recipe. -/
def Accepts (perform : Action → Storage → Bool × Storage) : List Action → Storage → Prop
  | [], _ => True
  | action :: rest, storage =>
    (perform action storage).1 = true ∧ Accepts perform rest (perform action storage).2

def execute (perform : Action → Storage → Bool × Storage) : List Action → Storage → Storage
  | [], storage => storage
  | action :: rest, storage => execute perform rest (perform action storage).2

end VerifiedDiff.Spec.Initialization
