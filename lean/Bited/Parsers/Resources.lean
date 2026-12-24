import Bited.Parsers.Accounting
import Bited.Parsers.GeneratedAccess
import Bited.Parsers.Refinement

namespace Bited.Parsers.Resources
open Aeneas Aeneas.Std Aeneas.Std.Result Bited.SourceAccess Accounting

theorem length_erases (self : Bited.Generated.cursor.Cursor) (policy : Bited.Generated.decode.DecodePolicy) :
    Erases (SourceAccess.read_length self policy) (Generated.read_length self policy) := by
  unfold SourceAccess.read_length Generated.read_length
  apply erases_bind (fun before => cursor64_erases self policy before)
  rintro ⟨result, next⟩
  simp only [Aeneas.Std.uncurry]
  cases result with
  | Ok decoded => exact erases_pure _
  | Err error =>
    rcases error with ⟨offset, kind⟩
    cases kind <;> first | exact erases_pure _ | exact erases_liftR _

theorem frame_erases (self : Bited.Generated.cursor.Cursor) (limit : U64)
    (policy : Bited.Generated.decode.DecodePolicy) :
    Erases (SourceAccess.read_frame self limit policy) (Generated.read_frame self limit policy) := by
  unfold SourceAccess.read_frame Generated.read_frame
  apply erases_bind (erases_liftR _)
  intro offset
  apply erases_bind (length_erases self policy)
  rintro ⟨result, trial⟩
  simp only [Aeneas.Std.uncurry]
  cases result with
  | Err error => exact erases_pure _
  | Ok header =>
    by_cases hl : header.value > limit
    · simpa only [hl, if_true] using erases_pure _
    simp only [hl, if_false]
    apply erases_bind (erases_liftR _)
    intro maximum
    by_cases hw : header.value > maximum
    · simpa only [hw, if_true] using erases_pure _
    simp only [hw, if_false]
    apply erases_bind (erases_liftR _)
    intro length
    apply erases_bind (erases_liftR _)
    intro available
    by_cases ht : length > available
    · simpa only [ht, if_true] using erases_pure _
    simp only [ht, if_false]
    apply erases_bind (erases_liftR _)
    rintro ⟨result, next⟩
    simp only [Aeneas.Std.uncurry]
    cases result <;> first | exact erases_pure _ | exact erases_liftR _

theorem record_erases (self : Bited.Generated.cursor.Cursor) (limit : U64)
    (policy : Bited.Generated.decode.DecodePolicy) :
    Erases (SourceAccess.read_record self limit policy) (Generated.read_record self limit policy) := by
  unfold SourceAccess.read_record Generated.read_record
  apply erases_bind (erases_liftR _)
  intro offset
  apply erases_bind (fun before => cursorByte_erases self before)
  rintro ⟨result, trial⟩
  simp only [Aeneas.Std.uncurry]
  cases result with
  | Err error => exact erases_pure _
  | Ok tag =>
    apply erases_bind (frame_erases trial limit policy)
    rintro ⟨result, next⟩
    simp only [Aeneas.Std.uncurry]
    cases result <;> exact erases_pure _

theorem cursor64_bound (self : Bited.Generated.cursor.Cursor) (policy : Bited.Generated.decode.DecodePolicy) :
    ReadBound (Bited.SourceAccess.cursor64 decoder64 self policy) 12 := by
  unfold Bited.SourceAccess.cursor64
  apply bound_mono (bound_bind (right := 12) (bound_liftR _) ?_) (by decide)
  intro bytes
  apply bound_mono (bound_bind (right := 0) (bound_of_spec (prefix64_reads bytes policy)) ?_) (by decide)
  intro result
  cases result with
  | Err error => exact bound_pure _
  | Ok decoded =>
    apply bound_bind_zero (bound_liftR _)
    intro position
    exact bound_pure _

theorem cursorByte_bound (self : Bited.Generated.cursor.Cursor) : ReadBound (cursorByte self) 1 := by
  unfold cursorByte
  apply bound_mono (bound_bind (right := 1) (bound_liftR _) ?_) (by decide)
  intro remaining
  by_cases he : remaining = 0#usize
  · simpa only [he, if_true] using bound_mono (bound_pure _) (show 0 ≤ 1 by decide)
  simp only [he, if_false]
  apply bound_mono (bound_bind (left := 1) (right := 0) ?_ ?_) (by decide)
  · intro before value after h
    cases hr : self.input.index_usize self.position <;> simp_all [readByte]
  · intro byte
    apply bound_bind_zero (bound_liftR _)
    intro position
    exact bound_pure _

theorem length_bound (self : Bited.Generated.cursor.Cursor) (policy : Bited.Generated.decode.DecodePolicy) :
    ReadBound (SourceAccess.read_length self policy) 12 := by
  unfold SourceAccess.read_length
  apply bound_mono (bound_bind (right := 0) (cursor64_bound self policy) ?_) (by decide)
  rintro ⟨result, next⟩
  simp only [Aeneas.Std.uncurry]
  cases result with
  | Ok decoded => exact bound_pure _
  | Err error =>
    rcases error with ⟨offset, kind⟩
    cases kind <;> first | exact bound_pure _ | exact bound_liftR _

theorem frame_bound (self : Bited.Generated.cursor.Cursor) (limit : U64)
    (policy : Bited.Generated.decode.DecodePolicy) : ReadBound (SourceAccess.read_frame self limit policy) 12 := by
  unfold SourceAccess.read_frame
  apply bound_mono (bound_bind (right := 12) (bound_liftR _) ?_) (by decide)
  intro offset
  apply bound_mono (bound_bind (right := 0) (length_bound self policy) ?_) (by decide)
  rintro ⟨result, trial⟩
  simp only [Aeneas.Std.uncurry]
  cases result with
  | Err error => exact bound_pure _
  | Ok header =>
    by_cases hl : header.value > limit
    · simpa only [hl, if_true] using bound_pure _
    simp only [hl, if_false]
    apply bound_bind_zero (bound_liftR _)
    intro maximum
    by_cases hw : header.value > maximum
    · simpa only [hw, if_true] using bound_pure _
    simp only [hw, if_false]
    apply bound_bind_zero (bound_liftR _)
    intro length
    apply bound_bind_zero (bound_liftR _)
    intro available
    by_cases ht : length > available
    · simpa only [ht, if_true] using bound_pure _
    simp only [ht, if_false]
    apply bound_bind_zero (bound_liftR _)
    rintro ⟨result, next⟩
    simp only [Aeneas.Std.uncurry]
    cases result <;> first | exact bound_pure _ | exact bound_liftR _

theorem record_bound (self : Bited.Generated.cursor.Cursor) (limit : U64)
    (policy : Bited.Generated.decode.DecodePolicy) : ReadBound (SourceAccess.read_record self limit policy) 13 := by
  unfold SourceAccess.read_record
  apply bound_mono (bound_bind (right := 13) (bound_liftR _) ?_) (by decide)
  intro offset
  apply bound_mono (bound_bind (right := 12) (cursorByte_bound self) ?_) (by decide)
  rintro ⟨result, trial⟩
  simp only [Aeneas.Std.uncurry]
  cases result with
  | Err error => exact bound_mono (bound_pure _) (by decide)
  | Ok tag =>
    apply bound_mono (bound_bind (right := 0) (frame_bound trial limit policy) ?_) (by decide)
    rintro ⟨result, next⟩
    simp only [Aeneas.Std.uncurry]
    cases result <;> exact bound_pure _

theorem read_frame_resource_contract (self : Bited.Generated.cursor.Cursor) (limit : U64)
    (policy : Bited.Generated.decode.DecodePolicy) (hi : Bited.Refinement.cursorInvariant self) (before : Nat) :
    (SourceAccess.read_frame self limit policy).run before ⦃ result => result.2 ≤ before + 12 ⦄ := by
  apply WP.spec_mono (total_bound (frame_erases self limit policy) (frame_bound self limit policy)
    (Refinement.read_frame_refines self limit policy hi) before)
  intro result hr
  exact hr.2

theorem read_record_resource_contract (self : Bited.Generated.cursor.Cursor) (limit : U64)
    (policy : Bited.Generated.decode.DecodePolicy) (hi : Bited.Refinement.cursorInvariant self) (before : Nat) :
    (SourceAccess.read_record self limit policy).run before ⦃ result => result.2 ≤ before + 13 ⦄ := by
  apply WP.spec_mono (total_bound (record_erases self limit policy) (record_bound self limit policy)
    (Refinement.read_record_refines self limit policy hi) before)
  intro result hr
  exact hr.2

end Bited.Parsers.Resources
