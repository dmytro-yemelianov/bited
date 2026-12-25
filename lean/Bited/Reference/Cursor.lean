import Bited.Reference.Decode

namespace Bited.Reference.Cursor

/-- Independent cursor state; validity is established by construction and preserved
    by transitions. Returned byte lists model borrowed contents, not allocation. -/
structure State where
  input : List Spec.Byte
  position : Nat
  deriving DecidableEq

def valid (state : State) : Prop := state.position ≤ state.input.length

def initial (input : List Spec.Byte) : State := ⟨input, 0⟩
def remaining (state : State) : Nat := state.input.length - state.position
def suffix (state : State) : List Spec.Byte := state.input.drop state.position

inductive ErrorKind where
  | insufficient (requested remaining : Nat)
  | decode (error : Reference.DecodeError)
  deriving DecidableEq

structure Error where
  offset : Nat
  kind : ErrorKind
  deriving DecidableEq

def take (state : State) (count : Nat) : Except Error (List Spec.Byte) × State :=
  if count ≤ remaining state then
    (.ok ((suffix state).take count), { state with position := state.position + count })
  else
    (.error ⟨state.position, .insufficient count (remaining state)⟩, state)

def readByte (state : State) : Except Error Spec.Byte × State :=
  match suffix state with
  | [] => (.error ⟨state.position, .insufficient 1 (remaining state)⟩, state)
  | byte :: _ => (.ok byte, { state with position := state.position + 1 })

def readInteger (width : Nat) (policy : Policy) (state : State) :
    Except Error Decoded × State :=
  match Reference.decode width policy (suffix state) with
  | .ok decoded => (.ok decoded, { state with position := state.position + decoded.consumed })
  | .error error => (.error ⟨state.position, .decode error⟩, state)

theorem initial_valid (input : List Spec.Byte) : valid (initial input) := by
  simp [valid, initial]

theorem take_valid (state : State) (count : Nat) (h : valid state) :
    valid (take state count).2 := by
  unfold take
  split <;> simp_all [valid, remaining] <;> omega

theorem take_error_atomic (state : State) (count : Nat) (error : Error)
    (h : (take state count).1 = .error error) : (take state count).2 = state := by
  by_cases hc : count ≤ remaining state
  · simp [take, hc] at h
  · simp [take, hc]

theorem readByte_error_atomic (state : State) (error : Error)
    (h : (readByte state).1 = .error error) : (readByte state).2 = state := by
  cases hs : suffix state with
  | nil => simp [readByte, hs]
  | cons byte rest => simp [readByte, hs] at h

theorem readInteger_error_atomic (width : Nat) (policy : Policy) (state : State) (error : Error)
    (h : (readInteger width policy state).1 = .error error) :
    (readInteger width policy state).2 = state := by
  cases hd : Reference.decode width policy (suffix state) with
  | error e => simp [readInteger, hd]
  | ok decoded => simp [readInteger, hd] at h

end Bited.Reference.Cursor
