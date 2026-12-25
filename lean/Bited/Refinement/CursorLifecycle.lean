import Bited.Refinement.Cursor

namespace Bited.Refinement
open Aeneas Aeneas.Std Aeneas.Std.Result

theorem cursor_eq_of_view (left right : Generated.cursor.Cursor)
    (hinput : left.input = right.input) (hview : cursorView left = cursorView right) :
    left = right := by
  cases left with
  | mk input position =>
    cases right with
    | mk input' position' =>
      dsimp at hinput
      subst input'
      have hp : position.val = position'.val := congrArg Reference.Cursor.State.position hview
      have he : position = position' := by
        rw [UScalar.eq_equiv]
        exact hp
      subst position'
      rfl

/-- An injective state view and an input frame transport abstract rollback to
    equality of the complete extracted Rust cursor. -/
theorem cursor_error_atomic_of_refines {T U : Type}
    (outcome : core.result.Result T Generated.cursor.CursorError → Except Reference.Cursor.Error U)
    (self next : Generated.cursor.Cursor) (actual : core.result.Result T Generated.cursor.CursorError)
    (reference : Except Reference.Cursor.Error U × Reference.Cursor.State)
    (href : (outcome actual, cursorView next) = reference)
    (hinput : next.input = self.input)
    (herror : ∀ error, outcome (.Err error) = .error (cursorErrorView error))
    (hatomic : ∀ error, reference.1 = .error error → reference.2 = cursorView self)
    (error : Generated.cursor.CursorError) (he : actual = .Err error) : next = self := by
  have ho : reference.1 = .error (cursorErrorView error) := by
    have h := congrArg Prod.fst href
    simpa [he, herror] using h.symm
  apply cursor_eq_of_view next self hinput
  exact (congrArg Prod.snd href).trans (hatomic _ ho)

theorem cursor_take_error_atomic (self : Generated.cursor.Cursor) (count : Usize)
    (hi : cursorInvariant self) :
    Generated.cursor.Cursor.take self count ⦃ result =>
      ∀ error, result.1 = .Err error → result.2 = self ⦄ := by
  apply WP.spec_mono (cursor_take_refines self count hi)
  intro result hr
  exact cursor_error_atomic_of_refines cursorBytesOutcome self result.2 result.1
    (Reference.Cursor.take (cursorView self) count.val) hr.1 hr.2.2 (fun _ => rfl)
    (Reference.Cursor.take_error_atomic (cursorView self) count.val)

theorem cursor_read_u8_error_atomic (self : Generated.cursor.Cursor) (hi : cursorInvariant self) :
    Generated.cursor.Cursor.read_u8 self ⦃ result =>
      ∀ error, result.1 = .Err error → result.2 = self ⦄ := by
  apply WP.spec_mono (cursor_read_u8_refines self hi)
  intro result hr
  exact cursor_error_atomic_of_refines cursorByteOutcome self result.2 result.1
    (Reference.Cursor.readByte (cursorView self)) hr.1 hr.2.2 (fun _ => rfl)
    (Reference.Cursor.readByte_error_atomic (cursorView self))

theorem cursor_read_u32_error_atomic (self : Generated.cursor.Cursor)
    (policy : Generated.decode.DecodePolicy) (hi : cursorInvariant self) :
    Generated.cursor.Cursor.read_u32 self policy ⦃ result =>
      ∀ error, result.1 = .Err error → result.2 = self ⦄ := by
  apply WP.spec_mono (cursor_read_u32_refines self policy hi)
  intro result hr
  exact cursor_error_atomic_of_refines (cursorIntegerOutcome (fun value : U32 => value.val))
    self result.2 result.1 (Reference.Cursor.readInteger 32 (referencePolicy policy) (cursorView self))
    hr.1 hr.2.2 (fun _ => rfl)
    (Reference.Cursor.readInteger_error_atomic 32 (referencePolicy policy) (cursorView self))

theorem cursor_read_u64_error_atomic (self : Generated.cursor.Cursor)
    (policy : Generated.decode.DecodePolicy) (hi : cursorInvariant self) :
    Generated.cursor.Cursor.read_u64 self policy ⦃ result =>
      ∀ error, result.1 = .Err error → result.2 = self ⦄ := by
  apply WP.spec_mono (cursor_read_u64_refines self policy hi)
  intro result hr
  exact cursor_error_atomic_of_refines (cursorIntegerOutcome (fun value : U64 => value.val))
    self result.2 result.1 (Reference.Cursor.readInteger 64 (referencePolicy policy) (cursorView self))
    hr.1 hr.2.2 (fun _ => rfl)
    (Reference.Cursor.readInteger_error_atomic 64 (referencePolicy policy) (cursorView self))

/-- Public calls with their results discarded, retaining the actual next cursor. -/
inductive CursorAction where
  | position
  | remaining
  | remainingBytes
  | take (count : Usize)
  | readByte
  | readU32 (policy : Generated.decode.DecodePolicy)
  | readU64 (policy : Generated.decode.DecodePolicy)

def cursorStep (self : Generated.cursor.Cursor) (action : CursorAction) : Result Generated.cursor.Cursor := do
  match action with
  | .position => let _ ← Generated.cursor.Cursor.impl.position self; ok self
  | .remaining => let _ ← Generated.cursor.Cursor.remaining self; ok self
  | .remainingBytes => let _ ← Generated.cursor.Cursor.remaining_bytes self; ok self
  | .take count => let result ← Generated.cursor.Cursor.take self count; ok result.2
  | .readByte => let result ← Generated.cursor.Cursor.read_u8 self; ok result.2
  | .readU32 policy => let result ← Generated.cursor.Cursor.read_u32 self policy; ok result.2
  | .readU64 policy => let result ← Generated.cursor.Cursor.read_u64 self policy; ok result.2

theorem cursor_step_preserves (self : Generated.cursor.Cursor) (action : CursorAction)
    (hi : cursorInvariant self) :
    cursorStep self action ⦃ next => cursorInvariant next ∧ next.input = self.input ⦄ := by
  cases action with
  | position =>
    unfold cursorStep
    apply WP.spec_bind (cursor_position_refines self)
    intro result _
    simpa using And.intro hi (rfl : self.input = self.input)
  | remaining =>
    unfold cursorStep
    apply WP.spec_bind (cursor_remaining_refines self hi)
    intro result _
    simpa using And.intro hi (rfl : self.input = self.input)
  | remainingBytes =>
    unfold cursorStep
    apply WP.spec_bind (cursor_remaining_bytes_refines self hi)
    intro result _
    simpa using And.intro hi (rfl : self.input = self.input)
  | take count =>
    unfold cursorStep
    apply WP.spec_bind (cursor_take_refines self count hi)
    intro result hr
    simpa using hr.2
  | readByte =>
    unfold cursorStep
    apply WP.spec_bind (cursor_read_u8_refines self hi)
    intro result hr
    simpa using hr.2
  | readU32 policy =>
    unfold cursorStep
    apply WP.spec_bind (cursor_read_u32_refines self policy hi)
    intro result hr
    simpa using hr.2
  | readU64 policy =>
    unfold cursorStep
    apply WP.spec_bind (cursor_read_u64_refines self policy hi)
    intro result hr
    simpa using hr.2

def cursorRun (self : Generated.cursor.Cursor) : List CursorAction → Result Generated.cursor.Cursor
  | [] => ok self
  | action :: rest => do
    let next ← cursorStep self action
    cursorRun next rest

theorem cursor_run_preserves (self : Generated.cursor.Cursor) (actions : List CursorAction)
    (hi : cursorInvariant self) :
    cursorRun self actions ⦃ next => cursorInvariant next ∧ next.input = self.input ⦄ := by
  induction actions generalizing self with
  | nil => simp [cursorRun, hi]
  | cons action rest ih =>
    unfold cursorRun
    apply WP.spec_bind (cursor_step_preserves self action hi)
    intro next hn
    apply WP.spec_mono (ih next hn.1)
    intro final hf
    exact ⟨hf.1, hf.2.trans hn.2⟩

/-- Every finite public lifecycle is total and retains the input and position
    invariant. Callers do not supply a validity assumption after construction. -/
theorem cursor_lifecycle_total (input : Slice U8) (actions : List CursorAction) :
    (do
      let self ← Generated.cursor.Cursor.new input
      cursorRun self actions) ⦃ next => cursorInvariant next ∧ next.input = input ⦄ := by
  apply WP.spec_bind (cursor_new_refines input)
  intro self hs
  apply WP.spec_mono (cursor_run_preserves self actions hs.2.1)
  intro next hn
  exact ⟨hn.1, hn.2.trans hs.2.2⟩

end Bited.Refinement
