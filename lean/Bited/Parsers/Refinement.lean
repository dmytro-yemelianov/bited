import Bited.Parsers.Generated.Funs
import Bited.Parsers.Reference
import Bited.Refinement.CursorLifecycle

namespace Bited.Parsers.Refinement
open Aeneas Aeneas.Std Aeneas.Std.Result Bited.Refinement

abbrev Core := Bited.Generated.cursor.Cursor

def frameView (frame : Generated.Frame) : Reference.Frame :=
  ⟨frame.payload.val.map specByte, frame.header_len.val, frame.canonical_length⟩

def frameErrorView (error : Generated.FrameError) : Reference.FrameError :=
  ⟨error.offset.val, match error.kind with
  | .Length error => .length ⟨referenceError error.kind, error.consumed.val⟩
  | .LimitExceeded length limit => .limitExceeded length.val limit.val
  | .LengthNotRepresentable length => .lengthNotRepresentable length.val
  | .TruncatedPayload declared available => .truncatedPayload declared.val available.val⟩

def frameOutcome : core.result.Result Generated.Frame Generated.FrameError → Except Reference.FrameError Reference.Frame
  | .Ok frame => .ok (frameView frame)
  | .Err error => .error (frameErrorView error)

def recordErrorView (error : Generated.RecordError) : Reference.RecordError :=
  ⟨error.offset.val, match error.kind with
  | .Tag error => .tag (cursorErrorView error)
  | .Frame error => .frame (frameErrorView error)⟩

def recordOutcome : core.result.Result Generated.Record Generated.RecordError → Except Reference.RecordError Reference.Record
  | .Ok record => .ok ⟨specByte record.tag, frameView record.frame⟩
  | .Err error => .error (recordErrorView error)

theorem read_length_refines (self : Core) (policy : Bited.Generated.decode.DecodePolicy)
    (hi : cursorInvariant self) :
    Generated.read_length self policy ⦃ result =>
      (referenceOutcome result.1, cursorView result.2) =
        Reference.lengthStep (cursorView self) (referencePolicy policy) ∧
      cursorInvariant result.2 ∧ result.2.input = self.input ⦄ := by
  unfold Generated.read_length
  apply WP.spec_bind (cursor_read_u64_refines self policy hi)
  rintro ⟨result, next⟩ ⟨hr, hn⟩
  cases result with
  | Ok decoded =>
    cases hd : Bited.Reference.decode 64 (referencePolicy policy) (Bited.Reference.Cursor.suffix (cursorView self)) <;>
      simp_all [Bited.Reference.Cursor.readInteger, cursorIntegerOutcome, Reference.lengthStep, referenceOutcome]
  | Err error =>
    rcases error with ⟨offset, kind⟩
    cases kind with
    | Insufficient requested remaining =>
      cases hd : Bited.Reference.decode 64 (referencePolicy policy) (Bited.Reference.Cursor.suffix (cursorView self)) <;>
        simp_all [Bited.Reference.Cursor.readInteger, cursorIntegerOutcome, cursorErrorView]
    | Decode error =>
      cases hd : Bited.Reference.decode 64 (referencePolicy policy) (Bited.Reference.Cursor.suffix (cursorView self)) <;>
        simp_all [Bited.Reference.Cursor.readInteger, cursorIntegerOutcome, cursorErrorView,
          Reference.lengthStep, referenceOutcome]


theorem read_length_contract (self : Core) (policy : Bited.Generated.decode.DecodePolicy)
    (hi : cursorInvariant self) :
    Generated.read_length self policy ⦃ result =>
      Bited.Reference.decode 64 (referencePolicy policy) (Bited.Reference.Cursor.suffix (cursorView self)) =
        referenceOutcome result.1 ∧
      (match result.1 with
      | .Err _ => cursorView result.2 = cursorView self
      | .Ok header => cursorView result.2 =
          { cursorView self with position := self.position.val + header.consumed.val }) ∧
      cursorInvariant result.2 ∧ result.2.input = self.input ⦄ := by
  apply WP.spec_mono (read_length_refines self policy hi)
  rintro ⟨result, next⟩ ⟨hr, hn⟩
  cases result <;>
    cases hd : Bited.Reference.decode 64 (referencePolicy policy) (Bited.Reference.Cursor.suffix (cursorView self)) <;>
      simp_all [Reference.lengthStep, referenceOutcome, cursorView]
  all_goals exact (congrArg Bited.Reference.Decoded.consumed hr.1).symm

set_option maxHeartbeats 2000000 in
theorem read_frame_refines (self : Core) (limit : U64) (policy : Bited.Generated.decode.DecodePolicy)
    (hi : cursorInvariant self) :
    Generated.read_frame self limit policy ⦃ result =>
      (frameOutcome result.1, cursorView result.2) =
        Reference.readFrame (cursorView self) limit.val Usize.max (referencePolicy policy) ∧
      cursorInvariant result.2 ∧ result.2.input = self.input ⦄ := by
  unfold Generated.read_frame
  apply WP.spec_bind (cursor_position_refines self)
  intro offset ho
  apply WP.spec_bind (read_length_contract self policy hi)
  rintro ⟨result, trial⟩ ⟨hdecode, hstate, hv, hinput⟩
  simp only [Aeneas.Std.uncurry]
  dsimp only [] at *
  cases result with
  | Err error =>
    rw [Reference.readFrame, hdecode]
    simp [referenceOutcome, frameOutcome, frameErrorView, ho, cursorView, hi]
  | Ok header =>
    dsimp only [] at *
    rw [Reference.readFrame, hdecode]
    have hpos : trial.position.val = self.position.val + header.consumed.val :=
      congrArg Bited.Reference.Cursor.State.position hstate
    by_cases hl : header.value > limit
    · have hln : limit.val < header.value.val := by scalar_tac
      simp [hl, referenceOutcome, Reference.finishFrame,
        hln, frameOutcome, frameErrorView, ho, cursorView, hi]
    simp only [hl, if_false]
    have hln : ¬limit.val < header.value.val := by scalar_tac
    step
    have himax : i.val = Usize.max := by
      simp [i_post, core.num.Usize.MAX]
    by_cases hw : header.value > i
    · have hwn : Usize.max < header.value.val := by scalar_tac
      simp [hw, referenceOutcome, Reference.finishFrame,
        hln, hwn, frameOutcome, frameErrorView, ho, cursorView, hi]
    simp only [hw, if_false]
    have hwn : ¬Usize.max < header.value.val := by scalar_tac
    step
    have hlength : length.val = header.value.val := by
      rw [length_post, UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      scalar_tac
    apply WP.spec_bind (cursor_remaining_refines trial hv)
    intro available ha
    have han : available.val = self.input.length - (self.position.val + header.consumed.val) := by
      simpa only [hinput, hpos] using ha
    by_cases ht : length > available
    · have htn : self.input.length - (self.position.val + header.consumed.val) < header.value.val := by scalar_tac
      simp [ht, referenceOutcome, Reference.finishFrame,
        hln, hwn, htn, frameOutcome, frameErrorView, ho, cursorView, han, hi]
    simp only [ht, if_false]
    have htn : ¬self.input.length - (self.position.val + header.consumed.val) < header.value.val := by scalar_tac
    apply WP.spec_bind (cursor_take_refines trial length hv)
    rintro ⟨taken, next⟩ ⟨htake, hn, hnextInput⟩
    have hcap : length.val ≤ Bited.Reference.Cursor.remaining (cursorView trial) := by
      simp only [Bited.Reference.Cursor.remaining, cursorView, List.length_map, ← ha]
      scalar_tac
    rw [Bited.Reference.Cursor.take, if_pos hcap] at htake
    cases taken with
    | Err error => simp [cursorBytesOutcome] at htake
    | Ok payload =>
      have hpayload := congrArg Prod.fst htake
      have hnext := congrArg Prod.snd htake
      simp only [cursorBytesOutcome, Except.ok.injEq] at hpayload
      rw [hstate] at hpayload hnext
      simp [referenceOutcome, Reference.finishFrame,
        hln, hwn, htn, frameOutcome, frameView, hpayload, hnext, Bited.Reference.Cursor.suffix,
        hlength, cursorView, hn, hnextInput.trans hinput] at *
      exact ⟨hnext.1, hnext.2, hnextInput.trans hinput⟩


theorem read_record_refines (self : Core) (limit : U64) (policy : Bited.Generated.decode.DecodePolicy)
    (hi : cursorInvariant self) :
    Generated.read_record self limit policy ⦃ result =>
      (recordOutcome result.1, cursorView result.2) =
        Reference.readRecord (cursorView self) limit.val Usize.max (referencePolicy policy) ∧
      cursorInvariant result.2 ∧ result.2.input = self.input ⦄ := by
  unfold Generated.read_record
  apply WP.spec_bind (cursor_position_refines self)
  intro offset ho
  apply WP.spec_bind (cursor_read_u8_refines self hi)
  rintro ⟨tagResult, trial⟩ ⟨htag, hv, hinput⟩
  simp only [Aeneas.Std.uncurry]
  rw [Reference.readRecord, ← htag]
  cases tagResult with
  | Err error =>
    simp [cursorByteOutcome, recordOutcome, recordErrorView, ho, hi]
  | Ok tag =>
    simp only [cursorByteOutcome]
    apply WP.spec_bind (read_frame_refines trial limit policy hv)
    rintro ⟨frameResult, next⟩ ⟨hframe, hn, hnextInput⟩
    simp only [Aeneas.Std.uncurry]
    rw [← hframe]
    cases frameResult <;>
      simp [frameOutcome, recordOutcome, recordErrorView, ho, hi, hn, hnextInput.trans hinput]
    all_goals exact hnextInput.trans hinput

theorem read_frame_error_atomic (self : Core) (limit : U64) (policy : Bited.Generated.decode.DecodePolicy)
    (hi : cursorInvariant self) :
    Generated.read_frame self limit policy ⦃ result =>
      ∀ error, result.1 = .Err error → result.2 = self ⦄ := by
  apply WP.spec_mono (read_frame_refines self limit policy hi)
  intro result hr error he
  apply cursor_eq_of_view result.2 self hr.2.2
  have herror : (Reference.readFrame (cursorView self) limit.val Usize.max (referencePolicy policy)).1 =
      .error (frameErrorView error) := by
    simpa [he, frameOutcome] using (congrArg Prod.fst hr.1).symm
  exact (congrArg Prod.snd hr.1).trans (Reference.frame_error_atomic _ _ _ _ _ herror)

theorem read_record_error_atomic (self : Core) (limit : U64) (policy : Bited.Generated.decode.DecodePolicy)
    (hi : cursorInvariant self) :
    Generated.read_record self limit policy ⦃ result =>
      ∀ error, result.1 = .Err error → result.2 = self ⦄ := by
  apply WP.spec_mono (read_record_refines self limit policy hi)
  intro result hr error he
  apply cursor_eq_of_view result.2 self hr.2.2
  have herror : (Reference.readRecord (cursorView self) limit.val Usize.max (referencePolicy policy)).1 =
      .error (recordErrorView error) := by
    simpa [he, recordOutcome] using (congrArg Prod.fst hr.1).symm
  exact (congrArg Prod.snd hr.1).trans (Reference.record_error_atomic _ _ _ _ _ herror)


theorem read_frame_success_extent (self : Core) (limit : U64) (policy : Bited.Generated.decode.DecodePolicy)
    (hi : cursorInvariant self) :
    Generated.read_frame self limit policy ⦃ result =>
      match result.1 with
      | .Err _ => True
      | .Ok frame => frame.payload.length ≤ limit.val ∧ frame.payload.length ≤ Usize.max ∧
          result.2.position.val = self.position.val + frame.header_len.val + frame.payload.length ∧
          result.2.input = self.input ⦄ := by
  apply WP.spec_mono (read_frame_refines self limit policy hi)
  rintro ⟨result, next⟩ ⟨hr, _, hinput⟩
  cases result with
  | Err error => trivial
  | Ok frame =>
    have hv : Bited.Reference.Cursor.valid (cursorView self) := by
      simpa [Bited.Reference.Cursor.valid, cursorView, cursorInvariant] using hi
    have hp := Reference.frame_success_extent (cursorView self) limit.val Usize.max (referencePolicy policy)
      (frameView frame) (cursorView next) hv (by simpa [frameOutcome] using hr.symm)
    have h1 : frame.payload.length ≤ limit.val := by simpa [frameView] using hp.1
    have h2 : frame.payload.length ≤ Usize.max := by simpa [frameView] using hp.2.1
    have h3 : next.position.val = self.position.val + frame.header_len.val + frame.payload.length := by
      simpa [frameView, cursorView] using hp.2.2.1
    exact ⟨h1, h2, h3, hinput⟩

theorem read_record_success_extent (self : Core) (limit : U64) (policy : Bited.Generated.decode.DecodePolicy)
    (hi : cursorInvariant self) :
    Generated.read_record self limit policy ⦃ result =>
      match result.1 with
      | .Err _ => True
      | .Ok record => record.frame.payload.length ≤ limit.val ∧
          result.2.position.val = self.position.val + 1 + record.frame.header_len.val + record.frame.payload.length ∧
          result.2.input = self.input ⦄ := by
  apply WP.spec_mono (read_record_refines self limit policy hi)
  rintro ⟨result, next⟩ ⟨hr, _, hinput⟩
  cases result with
  | Err error => trivial
  | Ok record =>
    have hv : Bited.Reference.Cursor.valid (cursorView self) := by
      simpa [Bited.Reference.Cursor.valid, cursorView, cursorInvariant] using hi
    have hp := Reference.record_success_extent (cursorView self) limit.val Usize.max (referencePolicy policy)
      ⟨specByte record.tag, frameView record.frame⟩ (cursorView next) hv (by simpa [recordOutcome] using hr.symm)
    have h1 : record.frame.payload.length ≤ limit.val := by simpa [frameView] using hp.1
    have h2 : next.position.val = self.position.val + 1 + record.frame.header_len.val + record.frame.payload.length := by
      simpa [frameView, cursorView] using hp.2.1
    exact ⟨h1, h2, hinput⟩

end Bited.Parsers.Refinement
