import VerifiedDiff.Generated.VdiffVerify
import VerifiedDiff.Proofs.Normalization
import VerifiedDiff.Refinement.Abstraction

open Aeneas Aeneas.Std Result WP
open VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust

namespace VerifiedDiff.Refinement

@[step] theorem same_kind_spec (a b : vdiff_contracts.span.Kind) :
    vdiff_contracts.span.same_kind a b ⦃ r => r = decide (absKind a = absKind b) ⦄ := by
  unfold vdiff_contracts.span.same_kind
  cases a <;> cases b <;> simp [absKind]

theorem map_drop_set (spans : List vdiff_contracts.span.Span) (i : Nat)
    (x : vdiff_contracts.span.Span) (hi : i < spans.length) :
    ((spans.set i x).drop i).map absSpan = absSpan x :: (spans.drop (i+1)).map absSpan := by
  rw [List.drop_eq_getElem_cons (by simpa using hi)]
  simp [List.drop_set]

@[step] theorem prepend_spec (spans : Slice vdiff_contracts.span.Span) (head : Usize)
    (span : vdiff_contracts.span.Span) (h0 : 0 < head.val) (hh : head.val ≤ spans.length) :
    normalize.prepend spans head span ⦃ result buffer =>
      absNormalized buffer result =
        Spec.prepend Usize.max (absSpan span) ((spans.val.drop head.val).map absSpan) ∧
      buffer.length = spans.length ∧
      ∀ next, result = .Ok next → next.val ≤ head.val ∧ head.val ≤ next.val + 1 ∧
        buffer.val.take next.val = spans.val.take next.val ⦄ := by
  unfold normalize.prepend
  step*
  · have hz : span.len.val = 0 := by scalar_tac
    simp [absNormalized, absNormalizeError, Spec.prepend, absSpan, hz]
  · have hlt : head.val < spans.val.length := by scalar_tac
    have hz : span.len.val ≠ 0 := by scalar_tac
    have hk : absKind span.kind = absKind s.kind := by simp_all
    rw [List.drop_eq_getElem_cons hlt, ← s_post]
    simp only [absNormalized, absNormalizeError, Spec.prepend, absSpan, List.map_cons, hz, hk,
      if_false, if_true]
    rw [if_pos (by scalar_tac)]
    simp
  · have hlt : head.val < spans.val.length := by scalar_tac
    have hz : span.len.val ≠ 0 := by scalar_tac
    have hk : absKind span.kind = absKind s.kind := by simp_all
    subst spans1_post
    refine ⟨?_, by simp [Slice.length], ?_⟩
    · simp only [absNormalized, Slice.set_val_eq]
      rw [map_drop_set _ _ _ hlt, List.drop_eq_getElem_cons hlt, ← s_post]
      simp only [Spec.prepend, absSpan, List.map_cons, hz, hk, if_false, if_true]
      rw [if_neg (by scalar_tac)]
      simp [i2_post]
    · intro next hn
      simp only [core.result.Result.Ok.injEq] at hn
      subst hn
      simp [List.take_set, List.set_eq_of_length_le]
  · have hlt : head.val < spans.val.length := by scalar_tac
    have hz : span.len.val ≠ 0 := by scalar_tac
    have hk : absKind span.kind ≠ absKind s.kind := by simp_all
    have hi1 : i1.val + 1 = head.val := by scalar_tac
    subst spans1_post
    refine ⟨?_, by simp [Slice.length], ?_⟩
    · simp only [absNormalized, Slice.set_val_eq]
      rw [map_drop_set _ _ _ (by scalar_tac), hi1, List.drop_eq_getElem_cons hlt, ← s_post]
      simp [Spec.prepend, absSpan, hz, hk]
    · intro next hn
      simp only [core.result.Result.Ok.injEq] at hn
      subst hn
      refine ⟨by scalar_tac, by scalar_tac, ?_⟩
      simp [List.take_set, List.set_eq_of_length_le]
  · have hz : span.len.val ≠ 0 := by scalar_tac
    have hi1 : i1.val + 1 = head.val := by scalar_tac
    have hnil : spans.val.drop head.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    subst spans1_post
    refine ⟨?_, by simp [Slice.length], ?_⟩
    · simp only [absNormalized, Slice.set_val_eq]
      rw [map_drop_set _ _ _ (by scalar_tac), hi1, hnil]
      simp [Spec.prepend, absSpan, hz]
    · intro next hn
      simp only [core.result.Result.Ok.injEq] at hn
      subst hn
      refine ⟨by scalar_tac, by scalar_tac, ?_⟩
      simp [List.take_set, List.set_eq_of_length_le]

@[step] theorem normalize_loop_spec (spans : Slice vdiff_contracts.span.Span) (head i : Usize)
    (hi : i.val ≤ head.val) (hh : head.val ≤ spans.length) :
    normalize.normalize_loop spans head i ⦃ result buffer =>
      absNormalized buffer result =
        Spec.normalizeFrom Usize.max ((spans.val.take i.val).map absSpan)
          (.ok ((spans.val.drop head.val).map absSpan)) ∧
      buffer.length = spans.length ∧
      ∀ start, result = .Ok start → start.val ≤ head.val ∧
        buffer.val.take start.val = spans.val.take start.val ⦄ := by
  unfold normalize.normalize_loop
  split
  · have hi1 : 0 < i.val := by scalar_tac
    step*
    all_goals
      have h1 : i.val = i1.val + 1 := by omega
      have h2 : i1.val < spans.val.length := by simp only [Slice.length] at hh; omega
      have hsplit : (spans.val.take i.val).map absSpan =
          (spans.val.take i1.val).map absSpan ++ [absSpan s] := by
        rw [h1, ← List.take_append_getElem h2, List.map_append, s_post]
        rfl
    · rename_i next hnext
      obtain ⟨hn1, hn2, hframe⟩ := r_post2 next hnext
      refine ⟨?_, by rw [result_post1, r_post1], ?_⟩
      · have htake : spans1.val.take i1.val = spans.val.take i1.val := by
          have := congrArg (List.take i1.val) hframe
          simpa [List.take_take, Nat.min_eq_left (show i1.val ≤ next.val by omega)] using this
        rw [result_post, htake, hsplit, Spec.normalizeFrom_concat]
        rw [hnext] at r_post
        simp only [absNormalized] at r_post
        rw [← r_post]
      · intro start hs
        obtain ⟨hs1, hs2⟩ := result_post2 start hs
        refine ⟨by omega, ?_⟩
        rw [hs2]
        have := congrArg (List.take start.val) hframe
        simpa [List.take_take, Nat.min_eq_left hs1] using this
    · rename_i e he
      rw [he] at r_post
      refine ⟨?_, r_post1, by simp⟩
      rw [hsplit, Spec.normalizeFrom_concat, ← r_post]
      simp [absNormalized, Spec.normalizeFrom_error]
  · have : i.val = 0 := by scalar_tac
    simp_all [absNormalized, Spec.normalizeFrom_nil]
termination_by i.val
decreasing_by all_goals scalar_decr_tac

theorem absSpan_injective : Function.Injective absSpan := by
  rintro ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ h
  simp only [absSpan, Spec.Span.mk.injEq] at h
  obtain ⟨hk, hl⟩ := h
  have : l₁ = l₂ := UScalar.eq_of_val_eq hl
  subst this
  cases k₁ <;> cases k₂ <;> simp_all [absKind]

/-- Total correspondence: every represented slice terminates normally with the
    bounded specification's outcome, including typed errors. Success leaves the
    entries before the returned start unchanged. No admission precondition. -/
@[step] theorem normalize_refines (spans : Slice vdiff_contracts.span.Span) :
    normalize.normalize spans ⦃ result buffer =>
      absNormalized buffer result = Spec.normalizeBounded Usize.max (spans.val.map absSpan) ∧
      buffer.length = spans.length ∧
      ∀ start, result = .Ok start → start.val ≤ spans.length ∧
        buffer.val.take start.val = spans.val.take start.val ⦄ := by
  unfold normalize.normalize
  step*
  have hlen : spans.len.val = spans.val.length := by simp [Slice.len]
  refine ⟨?_, result_post1, result_post2⟩
  rw [result_post, hlen, List.take_length, List.drop_length, List.map_nil,
    Spec.normalizeFrom_eq]

end VerifiedDiff.Refinement
