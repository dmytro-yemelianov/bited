import VerifiedDiff.Refinement.Abstraction
import VerifiedDiff.Proofs.Encoding

open Aeneas Aeneas.Std Result WP
open VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust

namespace VerifiedDiff.Refinement

@[step] theorem framed_size_loop_spec (spans : Slice vdiff_contracts.span.Span)
    (size i : Usize) (hi : i.val ≤ spans.length) :
    encoding.framed_size_loop spans size i ⦃ r =>
      absEncodeResult (·.val) r =
        if Usize.max < size.val + Spec.Plan.payloadSize ((spans.val.drop i.val).map absSpan)
        then .error .sizeOverflow
        else .ok (size.val + Spec.Plan.payloadSize ((spans.val.drop i.val).map absSpan)) ⦄ := by
  unfold encoding.framed_size_loop
  dsimp only
  split
  · have hindex : i.val < spans.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hindex, List.map_cons, Spec.Encoding.payloadSize_cons]
    step*
    all_goals try simp_all [absEncodeResult, absEncodeError, absSpan, absKind]
    all_goals try split_ifs
    all_goals try simp_all
    all_goals scalar_tac
  · have he : (spans.val.drop i.val).map absSpan = [] := by
      simp [List.drop_eq_nil_of_le (show spans.val.length ≤ i.val by scalar_tac)]
    step*
    simp_all [Spec.Plan.payloadSize, Spec.insertLength, absEncodeResult]
    scalar_tac
termination_by spans.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem framed_size_eq (spans : Slice vdiff_contracts.span.Span) :
    encoding.framed_size spans ⦃ r =>
      absEncodeResult (·.val) r =
        if Usize.max < 144 + Spec.Plan.payloadSize (spans.val.map absSpan)
        then .error .sizeOverflow
        else .ok (144 + Spec.Plan.payloadSize (spans.val.map absSpan)) ⦄ := by
  unfold encoding.framed_size
  step*
  simp only [List.drop_zero] at r_post
  rw [r_post]
  all_goals try split_ifs
  all_goals try simp_all
  all_goals scalar_tac

@[step] theorem framed_size_spec (spans : Slice vdiff_contracts.span.Span) :
    encoding.framed_size spans ⦃ r =>
      absEncodeResult (·.val) r =
        (if Usize.max < 144 + Spec.Plan.payloadSize (spans.val.map absSpan)
        then .error .sizeOverflow
        else .ok (144 + Spec.Plan.payloadSize (spans.val.map absSpan))) ∧
      ∀ n, r = .Ok n → 144 ≤ n.val ⦄ := by
  apply spec_mono (framed_size_eq spans)
  intro r h
  refine ⟨h, ?_⟩
  intro n he
  rw [he] at h
  split_ifs at h <;> simp_all [absEncodeResult]

@[step] theorem storage_refines (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits) :
    encoding.storage p limits ⦃ r => absEncodeResult absStorage r =
      Spec.Encoding.storage Usize.max (absLimits limits) p.source.length p.target.length
        (p.spans.val.map absSpan) ⦄ := by
  unfold encoding.storage plan.ValidatedPlan.impl.source plan.ValidatedPlan.impl.target
    plan.ValidatedPlan.impl.spans
  step*
  all_goals simp_all [Spec.Encoding.storage, absEncodeResult, absEncodeError, absStorage,
    absLimits, Slice.len, Slice.length]
  all_goals try (split at cf_post <;> simp_all)
  all_goals try split_ifs at *
  all_goals try simp_all
  all_goals scalar_tac

@[step] theorem preflight_refines (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits)
    (capacity : Usize) :
    encoding.preflight p limits capacity ⦃ r => absEncodeResult absStorage r =
      Spec.Encoding.preflight Usize.max (absLimits limits) p.source.length p.target.length
        (p.spans.val.map absSpan) capacity.val ⦄ := by
  unfold encoding.preflight
  step*
  all_goals simp_all [Spec.Encoding.preflight, absEncodeResult, absEncodeError, absStorage]
  all_goals try (split at cf_post <;> simp_all)
  all_goals rw [← r_post]
  all_goals try simp_all [Except.bind]
  all_goals scalar_tac

end VerifiedDiff.Refinement
