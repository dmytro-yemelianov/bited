import Bited.Reference.Cursor
import Bited.Refinement.DecodeClosure
import Bited.Proofs.Resources

namespace Bited.Refinement
open Aeneas Aeneas.Std Aeneas.Std.Result

def cursorView (self : Generated.cursor.Cursor) : Reference.Cursor.State :=
  ⟨self.input.val.map specByte, self.position.val⟩

def cursorInvariant (self : Generated.cursor.Cursor) : Prop :=
  self.position.val ≤ self.input.length

def cursorErrorView (error : Generated.cursor.CursorError) : Reference.Cursor.Error :=
  ⟨error.offset.val, match error.kind with
    | .Insufficient requested remaining => .insufficient requested.val remaining.val
    | .Decode error => .decode ⟨referenceError error.kind, error.consumed.val⟩⟩

def cursorBytesOutcome : core.result.Result (Slice U8) Generated.cursor.CursorError →
    Except Reference.Cursor.Error (List Spec.Byte)
  | .Ok bytes => .ok (bytes.val.map specByte)
  | .Err error => .error (cursorErrorView error)

def cursorByteOutcome : core.result.Result U8 Generated.cursor.CursorError →
    Except Reference.Cursor.Error Spec.Byte
  | .Ok byte => .ok (specByte byte)
  | .Err error => .error (cursorErrorView error)

def cursorIntegerOutcome {T : Type} (value : T → Nat) :
    core.result.Result (Generated.decode.Decoded T) Generated.cursor.CursorError →
    Except Reference.Cursor.Error Reference.Decoded
  | .Ok decoded => .ok ⟨value decoded.value, decoded.consumed.val, decoded.canonical⟩
  | .Err error => .error (cursorErrorView error)

def cursorCodecOutcome {T : Type} (value : T → Nat) :
    core.result.Result (Generated.decode.Decoded T) Generated.decode.DecodeError → Reference.Outcome
  | .Ok decoded => .ok ⟨value decoded.value, decoded.consumed.val, decoded.canonical⟩
  | .Err error => .error ⟨referenceError error.kind, error.consumed.val⟩

/-- Common composition of suffix borrowing, an integer decoder and a checked
    position update. Each extracted integer method is proved equal to this model. -/
def cursorReadModel {T : Type}
    (decoder : Slice U8 → Generated.decode.DecodePolicy →
      Result (core.result.Result (Generated.decode.Decoded T) Generated.decode.DecodeError))
    (self : Generated.cursor.Cursor) (policy : Generated.decode.DecodePolicy) :
    Result (core.result.Result (Generated.decode.Decoded T) Generated.cursor.CursorError × Generated.cursor.Cursor) := do
  let s ← Generated.cursor.Cursor.remaining_bytes self
  let r ← decoder s policy
  match r with
  | .Ok decoded =>
    let i ← self.position + decoded.consumed
    ok (.Ok decoded, { self with position := i })
  | .Err error =>
    ok (.Err ⟨self.position, .Decode error⟩, self)

theorem cursor_read_u64_model (self : Generated.cursor.Cursor) (policy : Generated.decode.DecodePolicy) :
    Generated.cursor.Cursor.read_u64 self policy = cursorReadModel Generated.decode.decode_u64 self policy := by
  unfold Generated.cursor.Cursor.read_u64 cursorReadModel
  congr 1
  funext s
  congr 1
  funext result
  cases result <;> rfl

theorem cursor_read_u32_model (self : Generated.cursor.Cursor) (policy : Generated.decode.DecodePolicy) :
    Generated.cursor.Cursor.read_u32 self policy = cursorReadModel Generated.decode.decode_u32 self policy := by
  unfold Generated.cursor.Cursor.read_u32 cursorReadModel
  congr 1
  funext s
  congr 1
  funext result
  cases result <;> rfl

theorem cursor_new_refines (input : Slice U8) :
    Generated.cursor.Cursor.new input ⦃ self =>
      cursorView self = Reference.Cursor.initial (input.val.map specByte) ∧
      cursorInvariant self ∧ self.input = input ⦄ := by
  simp [Generated.cursor.Cursor.new, cursorView, Reference.Cursor.initial, cursorInvariant]

theorem cursor_position_refines (self : Generated.cursor.Cursor) :
    Generated.cursor.Cursor.impl.position self ⦃ position => position.val = (cursorView self).position ⦄ := by
  simp [Generated.cursor.Cursor.impl.position, cursorView]

theorem cursor_remaining_refines (self : Generated.cursor.Cursor) (hi : cursorInvariant self) :
    Generated.cursor.Cursor.remaining self ⦃ remaining =>
      remaining.val = self.input.length - self.position.val ⦄ := by
  unfold Generated.cursor.Cursor.remaining
  unfold cursorInvariant at hi
  step*

theorem cursor_remaining_bytes_refines (self : Generated.cursor.Cursor) (hi : cursorInvariant self) :
    Generated.cursor.Cursor.remaining_bytes self ⦃ bytes =>
      bytes.val = self.input.val.drop self.position.val ∧
      bytes.length = self.input.length - self.position.val ⦄ := by
  unfold Generated.cursor.Cursor.remaining_bytes
  simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst]
  exact core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨self.position⟩ self.input hi

theorem cursor_take_refines (self : Generated.cursor.Cursor) (count : Usize)
    (hi : cursorInvariant self) :
    Generated.cursor.Cursor.take self count ⦃ result =>
      (cursorBytesOutcome result.1, cursorView result.2) =
        Reference.Cursor.take (cursorView self) count.val ∧
      cursorInvariant result.2 ∧ result.2.input = self.input ⦄ := by
  have hpos : self.position.val ≤ self.input.length := hi
  have hbound := Slice.length_ineq self.input
  unfold Generated.cursor.Cursor.take Generated.cursor.Cursor.remaining
  simp only [Slice.index_SliceIndexRangeUsizeSliceInst]
  step*
  all_goals simp_all [cursorBytesOutcome, cursorErrorView, cursorView, cursorInvariant,
    Reference.Cursor.take, Reference.Cursor.remaining, Reference.Cursor.suffix]
  all_goals constructor
  all_goals first | omega | simp_all [List.slice, List.map_take, List.map_drop]

theorem cursor_read_u8_refines (self : Generated.cursor.Cursor) (hi : cursorInvariant self) :
    Generated.cursor.Cursor.read_u8 self ⦃ result =>
      (cursorByteOutcome result.1, cursorView result.2) =
        Reference.Cursor.readByte (cursorView self) ∧
      cursorInvariant result.2 ∧ result.2.input = self.input ⦄ := by
  have hpos : self.position.val ≤ self.input.length := hi
  have hbound := Slice.length_ineq self.input
  by_cases heof : self.position.val = self.input.length
  · have hdrop : (self.input.val.map specByte).drop self.position.val = [] :=
      List.drop_eq_nil_of_le (by simpa using heof.ge)
    have href : Reference.Cursor.readByte (cursorView self) =
        (.error ⟨self.position.val, .insufficient 1 0⟩, cursorView self) := by
      unfold Reference.Cursor.readByte Reference.Cursor.suffix
      change (match (self.input.val.map specByte).drop self.position.val with
        | [] => _ | _ :: _ => _) = _
      rw [hdrop]
      simp [Reference.Cursor.remaining, cursorView, heof]
    unfold Generated.cursor.Cursor.read_u8 Generated.cursor.Cursor.remaining
    step*
    all_goals simp_all [cursorByteOutcome, cursorErrorView, cursorInvariant]
  · have hlt : self.position.val < self.input.length := by omega
    have href : Reference.Cursor.readByte (cursorView self) =
        (.ok (specByte self.input.val[self.position.val]),
          { cursorView self with position := self.position.val + 1 }) := by
      unfold Reference.Cursor.readByte Reference.Cursor.suffix
      change (match (self.input.val.map specByte).drop self.position.val with
        | [] => _ | _ :: _ => _) = _
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]
      simp [cursorView]
    unfold Generated.cursor.Cursor.read_u8 Generated.cursor.Cursor.remaining
    step*
    all_goals simp_all [cursorByteOutcome, cursorView, cursorInvariant]

theorem cursor_integer_refines {T : Type} (value : T → Nat) (width : Nat)
    (decoder : Slice U8 → Generated.decode.DecodePolicy →
      Result (core.result.Result (Generated.decode.Decoded T) Generated.decode.DecodeError))
    (self : Generated.cursor.Cursor) (policy : Generated.decode.DecodePolicy)
    (hi : cursorInvariant self)
    (hdecoder : ∀ bytes, decoder bytes policy ⦃ result =>
      cursorCodecOutcome value result = Reference.decode width (referencePolicy policy) (bytes.val.map specByte) ∧
      Reference.consumed (cursorCodecOutcome value result) ≤ bytes.length ⦄) :
    cursorReadModel decoder self policy ⦃ result =>
      (cursorIntegerOutcome value result.1, cursorView result.2) =
        Reference.Cursor.readInteger width (referencePolicy policy) (cursorView self) ∧
      cursorInvariant result.2 ∧ result.2.input = self.input ⦄ := by
  unfold cursorReadModel
  apply WP.spec_bind (cursor_remaining_bytes_refines self hi)
  intro bytes hb
  apply WP.spec_bind (hdecoder bytes)
  intro decoded hd
  have hs : Reference.Cursor.suffix (cursorView self) = bytes.val.map specByte := by
    simp [Reference.Cursor.suffix, cursorView, hb.1, List.map_drop]
  have href : Reference.decode width (referencePolicy policy)
      (Reference.Cursor.suffix (cursorView self)) = cursorCodecOutcome value decoded := by
    rw [hs]
    exact hd.1.symm
  cases decoded with
  | Err error =>
    rw [Reference.Cursor.readInteger, href]
    simp [cursorCodecOutcome, cursorIntegerOutcome, cursorErrorView, cursorView, hi]
  | Ok decoded =>
    have hc : decoded.consumed.val ≤ bytes.length := hd.2
    have hpos : self.position.val ≤ self.input.length := hi
    have hbound := Slice.length_ineq self.input
    have hnext : self.position.val + decoded.consumed.val ≤ self.input.length := by omega
    step*
    all_goals rw [Reference.Cursor.readInteger, href]
    all_goals simp [cursorCodecOutcome, cursorIntegerOutcome, cursorView, cursorInvariant, i_post]
    all_goals omega

theorem cursor_read_u64_refines (self : Generated.cursor.Cursor)
    (policy : Generated.decode.DecodePolicy) (hi : cursorInvariant self) :
    Generated.cursor.Cursor.read_u64 self policy ⦃ result =>
      (cursorIntegerOutcome (fun value : U64 => value.val) result.1, cursorView result.2) =
        Reference.Cursor.readInteger 64 (referencePolicy policy) (cursorView self) ∧
      cursorInvariant result.2 ∧ result.2.input = self.input ⦄ := by
  have hd : ∀ bytes, Generated.decode.decode_u64 bytes policy ⦃ result =>
      cursorCodecOutcome (fun value : U64 => value.val) result =
        Reference.decode 64 (referencePolicy policy) (bytes.val.map specByte) ∧
      Reference.consumed (cursorCodecOutcome (fun value : U64 => value.val) result) ≤ bytes.length ⦄ := by
    intro bytes
    apply WP.spec_mono (WP.spec_and (decode_u64_refines bytes policy) (decode_u64_consumption_bounded bytes policy))
    intro result hr
    have hresult := And.intro hr.1 hr.2.2
    cases result <;> simpa [cursorCodecOutcome, referenceOutcome] using hresult
  rw [cursor_read_u64_model]
  exact cursor_integer_refines (fun value : U64 => value.val) 64 Generated.decode.decode_u64 self policy hi hd

theorem cursor_read_u32_refines (self : Generated.cursor.Cursor)
    (policy : Generated.decode.DecodePolicy) (hi : cursorInvariant self) :
    Generated.cursor.Cursor.read_u32 self policy ⦃ result =>
      (cursorIntegerOutcome (fun value : U32 => value.val) result.1, cursorView result.2) =
        Reference.Cursor.readInteger 32 (referencePolicy policy) (cursorView self) ∧
      cursorInvariant result.2 ∧ result.2.input = self.input ⦄ := by
  have hd : ∀ bytes, Generated.decode.decode_u32 bytes policy ⦃ result =>
      cursorCodecOutcome (fun value : U32 => value.val) result =
        Reference.decode 32 (referencePolicy policy) (bytes.val.map specByte) ∧
      Reference.consumed (cursorCodecOutcome (fun value : U32 => value.val) result) ≤ bytes.length ⦄ := by
    intro bytes
    apply WP.spec_mono (WP.spec_and (decode_u32_refines bytes policy) (decode_u32_consumption_bounded bytes policy))
    intro result hr
    have hresult := And.intro hr.1 hr.2.2
    cases result <;> simpa [cursorCodecOutcome, referenceOutcome32] using hresult
  rw [cursor_read_u32_model]
  exact cursor_integer_refines (fun value : U32 => value.val) 32 Generated.decode.decode_u32 self policy hi hd

end Bited.Refinement
