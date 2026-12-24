import Bited.Reference.Cursor
import Bited.Proofs.DecodeCost

namespace Bited.Parsers.Reference
open Bited.Reference

structure Frame where
  payload : List Spec.Byte
  headerLength : Nat
  canonicalLength : Bool
  deriving DecidableEq

inductive FrameErrorKind where
  | length (error : DecodeError)
  | limitExceeded (length limit : Nat)
  | lengthNotRepresentable (length : Nat)
  | truncatedPayload (declared available : Nat)
  deriving DecidableEq

structure FrameError where
  offset : Nat
  kind : FrameErrorKind
  deriving DecidableEq

def lengthStep (state : Cursor.State) (policy : Policy) : Outcome × Cursor.State :=
  match decode 64 policy (Cursor.suffix state) with
  | .error error => (.error error, state)
  | .ok header => (.ok header, { state with position := state.position + header.consumed })

/-- The direct list/Nat relation fixes error order without source cursor calls. -/
def finishFrame (state : Cursor.State) (limit wordMax : Nat) (header : Decoded) :
    Except FrameError Frame × Cursor.State :=
  if limit < header.value then (.error ⟨state.position, .limitExceeded header.value limit⟩, state)
  else if wordMax < header.value then (.error ⟨state.position, .lengthNotRepresentable header.value⟩, state)
  else
    let start := state.position + header.consumed
    let available := state.input.length - start
    if available < header.value then
      (.error ⟨state.position, .truncatedPayload header.value available⟩, state)
    else
      (.ok ⟨(state.input.drop start).take header.value, header.consumed, header.canonical⟩,
        { state with position := start + header.value })

def readFrame (state : Cursor.State) (limit wordMax : Nat) (policy : Policy) :
    Except FrameError Frame × Cursor.State :=
  match decode 64 policy (Cursor.suffix state) with
  | .error error => (.error ⟨state.position, .length error⟩, state)
  | .ok header => finishFrame state limit wordMax header

structure Record where
  tag : Spec.Byte
  frame : Frame
  deriving DecidableEq

inductive RecordErrorKind where
  | tag (error : Cursor.Error)
  | frame (error : FrameError)
  deriving DecidableEq

structure RecordError where
  offset : Nat
  kind : RecordErrorKind
  deriving DecidableEq

def readRecord (state : Cursor.State) (limit wordMax : Nat) (policy : Policy) :
    Except RecordError Record × Cursor.State :=
  match Cursor.readByte state with
  | (.error error, _) => (.error ⟨state.position, .tag error⟩, state)
  | (.ok tag, trial) =>
    match readFrame trial limit wordMax policy with
    | (.error error, _) => (.error ⟨state.position, .frame error⟩, state)
    | (.ok frame, next) => (.ok ⟨tag, frame⟩, next)

theorem frame_error_atomic (state : Cursor.State) (limit wordMax : Nat) (policy : Policy)
    (error : FrameError) (he : (readFrame state limit wordMax policy).1 = .error error) :
    (readFrame state limit wordMax policy).2 = state := by
  unfold readFrame finishFrame at *
  repeat' first | split at * | split_ifs at *
  all_goals simp_all
  all_goals split_ifs at * <;> simp_all

theorem record_error_atomic (state : Cursor.State) (limit wordMax : Nat) (policy : Policy)
    (error : RecordError) (he : (readRecord state limit wordMax policy).1 = .error error) :
    (readRecord state limit wordMax policy).2 = state := by
  unfold readRecord at *
  repeat' first | split at * | split_ifs at *
  all_goals simp_all


theorem frame_success_extent (state : Cursor.State) (limit wordMax : Nat) (policy : Policy)
    (frame : Frame) (next : Cursor.State) (hv : Cursor.valid state)
    (he : readFrame state limit wordMax policy = (.ok frame, next)) :
    frame.payload.length ≤ limit ∧ frame.payload.length ≤ wordMax ∧
    next.position = state.position + frame.headerLength + frame.payload.length ∧
    next.input = state.input ∧ Cursor.valid next := by
  cases hd : decode 64 policy (Cursor.suffix state) with
  | error error => simp [readFrame, hd] at he
  | ok header =>
    by_cases hl : limit < header.value
    · simp [readFrame, hd, finishFrame, hl] at he
    by_cases hw : wordMax < header.value
    · simp [readFrame, hd, finishFrame, hl, hw] at he
    by_cases ht : state.input.length - (state.position + header.consumed) < header.value
    · simp [readFrame, hd, finishFrame, hl, hw, ht] at he
    simp only [readFrame, hd, finishFrame, hl, hw, ht, if_false,
      Prod.mk.injEq, Except.ok.injEq] at he
    rcases he with ⟨rfl, rfl⟩
    have hc := (Bited.Reference.decode_consumption_bounds 64 policy (Cursor.suffix state)).2
    rw [hd] at hc
    simp only [Bited.Reference.consumed, Cursor.suffix, List.length_drop] at hc
    have hp : ((state.input.drop (state.position + header.consumed)).take header.value).length = header.value := by
      simp only [List.length_take, List.length_drop]
      exact Nat.min_eq_left (by omega)
    simp only [hp]
    simp only [Cursor.valid] at *
    exact ⟨by omega, by omega, True.intro, True.intro, by omega⟩

theorem record_success_extent (state : Cursor.State) (limit wordMax : Nat) (policy : Policy)
    (record : Record) (next : Cursor.State) (hv : Cursor.valid state)
    (he : readRecord state limit wordMax policy = (.ok record, next)) :
    record.frame.payload.length ≤ limit ∧
    next.position = state.position + 1 + record.frame.headerLength + record.frame.payload.length ∧
    next.input = state.input ∧ Cursor.valid next := by
  cases hs : Cursor.suffix state with
  | nil => simp [readRecord, Cursor.readByte, hs] at he
  | cons tag rest =>
    have hlen := congrArg List.length hs
    simp only [Cursor.suffix, List.length_drop, List.length_cons] at hlen
    have ht : Cursor.valid { state with position := state.position + 1 } := by
      simp only [Cursor.valid]; omega
    cases hf : readFrame { state with position := state.position + 1 } limit wordMax policy with
    | mk outcome final =>
      cases outcome with
      | error error => simp [readRecord, Cursor.readByte, hs, hf] at he
      | ok frame =>
        simp only [readRecord, Cursor.readByte, hs, hf, Prod.mk.injEq, Except.ok.injEq] at he
        rcases he with ⟨rfl, rfl⟩
        have hp := frame_success_extent _ _ _ _ _ _ ht hf
        exact ⟨hp.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩

end Bited.Parsers.Reference
