import VerifiedDiff.Refinement.Apply
import VerifiedDiff.Refinement.Normalization
import VerifiedDiff.Spec.Cost

open Aeneas Aeneas.Std Result WP VerifiedDiffRust
open VerifiedDiff.Refinement

namespace VerifiedDiff

/-- Every represented program terminates with either success or a typed Rust
    error. There is no model-level panic, failed check, or divergence. -/
theorem apply_terminates (source : Slice U8)
    (program : vdiff_contracts.patch.PatchProgram) (out : Slice U8) :
    apply.apply source program out ⦃ _ _ => True ⦄ := by
  apply spec_mono (apply_refines source program out)
  simp

/-- Nonvacuous success: semantic validity and enough capacity imply success,
    the exact target bytes, and preservation of the unused output region. -/
theorem apply_success (source : Slice U8)
    (program : vdiff_contracts.patch.PatchProgram) (out : Slice U8) (target : List U8)
    (valid : Spec.ProgramValid source.val program.literals.val
      (program.operations.val.map absOp) target)
    (capacity : target.length ≤ out.length) :
    apply.apply source program out
      ⦃ result buffer => absResult (fun n => n.val) result = .ok target.length ∧
        buffer.val = target ++ out.val.drop target.length ⦄ := by
  apply spec_mono (apply_refines source program out)
  rintro ⟨result, buffer⟩ h
  have hs := Spec.run_success source.val program.literals.val
    (program.operations.val.map absOp) 0 0 out.val target (by omega)
    (by simpa using valid) (by simpa using capacity)
  simp only [Spec.apply] at h
  rw [hs] at h
  simpa [Spec.write] using h

/-- Success is sound even without a validity assumption. The returned prefix
    has the unbounded edit meaning, which requires complete source consumption. -/
theorem apply_sound (source : Slice U8)
    (program : vdiff_contracts.patch.PatchProgram) (out : Slice U8) :
    apply.apply source program out
      ⦃ result buffer => ∀ n, result = .Ok n →
        Spec.ProgramValid source.val program.literals.val (program.operations.val.map absOp)
          (buffer.val.take n.val) ∧
        n.val ≤ out.length ∧ buffer.length = out.length ∧
        buffer.val.drop n.val = out.val.drop n.val ⦄ := by
  apply spec_mono (apply_refines source program out)
  rintro ⟨result, buffer⟩ h n he
  have hs := Spec.run_sound source.val program.literals.val
    (program.operations.val.map absOp) 0 0 out.val buffer.val n.val (by omega) (by omega)
    (by simpa [Spec.apply, he, absResult] using h.symm)
  obtain ⟨target, valid, hlen, hout, hcap⟩ := hs
  simp only [Nat.zero_add, List.drop_zero] at valid hlen
  have hwrite := Spec.write_length out.val target 0 (by omega)
  simp only [Slice.length]
  rw [hout]
  simp only [Spec.write, List.take_zero, List.nil_append, Nat.zero_add] at *
  simpa [← hlen, Slice.length] using And.intro valid (And.intro hcap hwrite)

/-- Normalization terminates with a result or a typed error for every
    represented span slice. -/
theorem normalize_terminates (spans : Slice vdiff_contracts.span.Span) :
    normalize.normalize spans ⦃ _ _ => True ⦄ := by
  apply spec_mono (normalize_refines spans)
  simp

/-- Nonvacuous success: if the input has no empty span and every canonical span
    fits in `usize`, the Rust normalizer returns exactly that canonical program
    as the suffix after `start`, and leaves the entries before `start` unchanged. -/
theorem normalize_success (spans : Slice vdiff_contracts.span.Span) (canonical : List Spec.Span)
    (normalizes : Spec.normalize (spans.val.map absSpan) = some canonical)
    (fits : ∀ s ∈ canonical, s.count ≤ Usize.max) :
    normalize.normalize spans
      ⦃ result buffer => ∃ start : Usize, result = .Ok start ∧
        start.val + canonical.length = spans.length ∧
        (buffer.val.drop start.val).map absSpan = canonical ∧
        buffer.val.take start.val = spans.val.take start.val ⦄ := by
  apply spec_mono (normalize_refines spans)
  rintro ⟨result, buffer⟩ ⟨h, hlen, hframe⟩
  rw [Spec.normalizeBounded_success normalizes fits] at h
  cases result with
  | Err e => simp [absNormalized] at h
  | Ok start =>
    simp only [absNormalized, Except.ok.injEq] at h
    obtain ⟨hstart, htake⟩ := hframe start rfl
    refine ⟨start, rfl, ?_, h, htake⟩
    have := congrArg List.length h
    simp only [List.length_map, List.length_drop] at this
    simp only [Slice.length] at hlen hstart ⊢
    omega

/-- Success is sound without a precondition: the returned suffix is the
    canonical form of the input, and the entries before it are unchanged. -/
theorem normalize_sound (spans : Slice vdiff_contracts.span.Span) :
    normalize.normalize spans
      ⦃ result buffer => ∀ start, result = .Ok start →
        Spec.normalize (spans.val.map absSpan) = some ((buffer.val.drop start.val).map absSpan) ∧
        start.val ≤ spans.length ∧ buffer.length = spans.length ∧
        buffer.val.take start.val = spans.val.take start.val ⦄ := by
  apply spec_mono (normalize_refines spans)
  rintro ⟨result, buffer⟩ ⟨h, hlen, hframe⟩ start hs
  subst hs
  simp only [absNormalized] at h
  exact ⟨Spec.normalizeBounded_sound h.symm, (hframe start rfl).1, hlen, (hframe start rfl).2⟩

/-- The M1a evidence for the Rust normalizer: every successful output is
    canonical, keeps the per-symbol operation sequence, has the byte meaning
    and edit cost of its input, and is a fixed point of normalization. -/
theorem normalize_preserves (spans : Slice vdiff_contracts.span.Span) :
    normalize.normalize spans
      ⦃ result buffer => ∀ start, result = .Ok start →
        Spec.Canonical ((buffer.val.drop start.val).map absSpan) ∧
        Spec.normalize ((buffer.val.drop start.val).map absSpan) =
          some ((buffer.val.drop start.val).map absSpan) ∧
        Spec.expand ((buffer.val.drop start.val).map absSpan) = Spec.expand (spans.val.map absSpan) ∧
        (∀ source literals : List U8,
          Spec.insertLength (spans.val.map absSpan) ≤ literals.length →
          Spec.meaning source (Spec.edits literals ((buffer.val.drop start.val).map absSpan)) =
            Spec.meaning source (Spec.edits literals (spans.val.map absSpan))) ∧
        (∀ literals : List U8,
          Spec.cost (Spec.edits literals ((buffer.val.drop start.val).map absSpan)) =
            Spec.cost (Spec.edits literals (spans.val.map absSpan))) ⦄ := by
  apply spec_mono (normalize_sound spans)
  rintro ⟨result, buffer⟩ h start hs
  have hn := (h start hs).1
  exact ⟨Spec.normalize_canonical hn, Spec.normalize_idempotent hn, Spec.normalize_expand hn,
    fun source literals hl => Spec.normalize_meaning hn source literals hl,
    fun literals => Spec.normalize_cost hn literals⟩

/-- Rust idempotence: a canonical span slice is returned unchanged with start 0. -/
theorem normalize_fixed (spans : Slice vdiff_contracts.span.Span)
    (canonical : Spec.Canonical (spans.val.map absSpan)) :
    normalize.normalize spans ⦃ result buffer => result = .Ok 0#usize ∧ buffer = spans ⦄ := by
  have fits : ∀ s ∈ spans.val.map absSpan, s.count ≤ Usize.max := by
    intro s hs
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hs
    simp only [absSpan]
    scalar_tac
  have hb := Spec.normalizeBounded_success (Spec.normalize_of_canonical canonical) fits
  apply spec_mono (normalize_refines spans)
  rintro ⟨result, buffer⟩ ⟨h, hlen, hframe⟩
  rw [hb] at h
  cases result with
  | Err e => simp [absNormalized] at h
  | Ok start =>
    simp only [absNormalized, Except.ok.injEq] at h
    have hl := congrArg List.length h
    simp only [List.length_map, List.length_drop] at hl
    have hs := (hframe start rfl).1
    have h0 : start.val = 0 := by simp only [Slice.length] at hlen hs; omega
    refine ⟨by simp only [core.result.Result.Ok.injEq]; exact UScalar.eq_of_val_eq (by simp [h0]), ?_⟩
    rw [h0, List.drop_zero] at h
    exact Slice.ext buffer spans (List.map_injective_iff.mpr absSpan_injective h)

/-- Declarative rejection: an empty span always yields a typed error, and
    without empty spans a canonical span longer than `usize::MAX` yields
    `LengthOverflow`. With `normalize_success`, the Rust normalizer succeeds
    exactly when neither defect is present. -/
theorem normalize_rejects (spans : Slice vdiff_contracts.span.Span) :
    normalize.normalize spans
      ⦃ result _ =>
        ((∃ s ∈ spans.val.map absSpan, s.count = 0) → ∃ e, result = .Err e) ∧
        (∀ canonical, Spec.normalize (spans.val.map absSpan) = some canonical →
          (∃ t ∈ canonical, Usize.max < t.count) → result = .Err .LengthOverflow) ⦄ := by
  apply spec_mono (normalize_refines spans)
  rintro ⟨result, buffer⟩ ⟨h, -, -⟩
  refine ⟨fun hz => ?_, fun canonical hn big => ?_⟩
  · cases result with
    | Err e => exact ⟨e, rfl⟩
    | Ok start =>
      simp only [absNormalized] at h
      have := Spec.normalizeBounded_sound h.symm
      rw [(Spec.normalize_eq_none _).mpr hz] at this
      cases this
  · have fits : ∀ s ∈ spans.val.map absSpan, s.count ≤ Usize.max := by
      intro s hs
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hs
      simp only [absSpan]
      scalar_tac
    rw [Spec.normalizeBounded_overflow fits hn big] at h
    cases result with
    | Ok start => simp [absNormalized] at h
    | Err e => cases e <;> simp_all [absNormalized, absNormalizeError]

end VerifiedDiff
