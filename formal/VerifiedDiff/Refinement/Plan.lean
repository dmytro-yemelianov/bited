import VerifiedDiff.Refinement.Normalization
import VerifiedDiff.Proofs.Plan

open Aeneas Aeneas.Std Result WP
open VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust

namespace VerifiedDiff.Refinement

@[step] theorem equal_range_loop_spec (source target : Slice U8) (s t n i : Usize)
    (hs : s.val + n.val ≤ source.length) (ht : t.val + n.val ≤ target.length)
    (hi : i.val ≤ n.val) :
    plan.equal_range_loop source target s t n i ⦃ r =>
      r = decide ((source.val.drop (s.val + i.val)).take (n.val - i.val) =
        (target.val.drop (t.val + i.val)).take (n.val - i.val)) ⦄ := by
  unfold plan.equal_range_loop
  split
  · have hsource : s.val + i.val < source.val.length := by scalar_tac
    have htarget : t.val + i.val < target.val.length := by scalar_tac
    have hn : n.val - i.val = (n.val - (i.val + 1)) + 1 := by scalar_tac
    rw [List.drop_eq_getElem_cons hsource, List.drop_eq_getElem_cons htarget, hn,
      List.take_succ_cons, List.take_succ_cons]
    step*
    all_goals simp_all [List.cons.injEq, Nat.add_assoc]
    all_goals
      try intro _
      scalar_tac
  · have hn : n.val - i.val = 0 := by scalar_tac
    simp [hn]
termination_by n.val - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem equal_range_spec (source target : Slice U8) (s t n : Usize)
    (hs : s.val + n.val ≤ source.length) (ht : t.val + n.val ≤ target.length) :
    plan.equal_range source target s t n ⦃ r =>
      r = decide ((source.val.drop s.val).take n.val = (target.val.drop t.val).take n.val) ⦄ := by
  unfold plan.equal_range
  step*

/-- One specification span returns relative cursor advances. This helper is
    related back to the independent recursive checker by `checkFrom_step`. -/
def checkedSpan {α : Type} [DecidableEq α] (previous : Option Spec.Kind)
    (a b : List α) (span : Spec.Span) : Except Spec.Plan.Error (Nat × Nat) :=
  if span.count = 0 then .error .zeroLength
  else if previous = some span.kind then .error .adjacentKind
  else match span.kind with
  | .keep =>
      if a.length < span.count then .error .sourceOverrun
      else if b.length < span.count then .error .targetOverrun
      else if a.take span.count ≠ b.take span.count then .error .unequalKeep
      else .ok (span.count, span.count)
  | .delete =>
      if a.length < span.count then .error .sourceOverrun
      else .ok (span.count, 0)
  | .insert =>
      if b.length < span.count then .error .targetOverrun
      else .ok (0, span.count)

theorem checkFrom_step {α : Type} [DecidableEq α] (previous : Option Spec.Kind)
    (a b : List α) (span : Spec.Span) (rest : List Spec.Span) :
    Spec.Plan.checkFrom previous a b (span :: rest) =
      (checkedSpan previous a b span).bind (fun (s, t) =>
        Spec.Plan.checkFrom (some span.kind) (a.drop s) (b.drop t) rest) := by
  obtain ⟨k, n⟩ := span
  cases k <;> simp only [Spec.Plan.checkFrom, checkedSpan]
  all_goals split_ifs <;> simp [Except.bind]

theorem check_span_eq (source target : Slice U8) (span : vdiff_contracts.span.Span)
    (previous : Option vdiff_contracts.span.Kind) (s t : Usize)
    (hs : s.val ≤ source.length) (ht : t.val ≤ target.length) :
    plan.check_span source target span previous s t ⦃ r =>
      absPlanResult (fun (s', t') => (s'.val, t'.val)) r =
        (checkedSpan (previous.map absKind) (source.val.drop s.val) (target.val.drop t.val)
          (absSpan span)).map (fun (ds, dt) => (s.val + ds, t.val + dt)) ⦄ := by
  unfold plan.check_span
  rcases span with ⟨k, n⟩
  cases k <;> cases previous <;> step* <;>
    simp_all [checkedSpan, absPlanResult, absPlanError, absSpan, absKind, Slice.len,
      List.length_drop, Except.map]
  all_goals first | rfl | (split_ifs <;> first | rfl | omega)

theorem checkedSpan_bounds {α : Type} [DecidableEq α] {previous : Option Spec.Kind}
    {a b : List α} {span : Spec.Span} {ds dt : Nat}
    (h : checkedSpan previous a b span = .ok (ds, dt)) : ds ≤ a.length ∧ dt ≤ b.length := by
  obtain ⟨k, n⟩ := span
  cases k <;> simp only [checkedSpan] at h
  all_goals
    split_ifs at h
    all_goals simp_all <;> omega

@[step] theorem check_span_spec (source target : Slice U8) (span : vdiff_contracts.span.Span)
    (previous : Option vdiff_contracts.span.Kind) (s t : Usize)
    (hs : s.val ≤ source.length) (ht : t.val ≤ target.length) :
    plan.check_span source target span previous s t ⦃ r =>
      absPlanResult (fun (s', t') => (s'.val, t'.val)) r =
        (checkedSpan (previous.map absKind) (source.val.drop s.val) (target.val.drop t.val)
          (absSpan span)).map (fun (ds, dt) => (s.val + ds, t.val + dt)) ∧
      ∀ s' t', r = .Ok (s', t') → s'.val ≤ source.length ∧ t'.val ≤ target.length ⦄ := by
  apply spec_mono (check_span_eq source target span previous s t hs ht)
  intro r hr
  refine ⟨hr, ?_⟩
  intro s' t' he
  rw [he] at hr
  cases hc : checkedSpan (previous.map absKind) (source.val.drop s.val)
      (target.val.drop t.val) (absSpan span) with
  | error e => simp [hc, absPlanResult, Except.map] at hr
  | ok p =>
    obtain ⟨ds, dt⟩ := p
    have hb := checkedSpan_bounds hc
    simp only [hc, absPlanResult, Except.map, Except.ok.injEq, Prod.mk.injEq] at hr
    simp only [List.length_drop] at hb
    constructor <;> scalar_tac

@[step] theorem plan_check_loop_spec (source target : Slice U8)
    (spans : Slice vdiff_contracts.span.Span) (s t i : Usize)
    (previous : Option vdiff_contracts.span.Kind)
    (hs : s.val ≤ source.length) (ht : t.val ≤ target.length) (hi : i.val ≤ spans.length) :
    plan.check_loop source target spans s t i previous ⦃ r =>
      absPlanResult id r = Spec.Plan.checkFrom (previous.map absKind)
        (source.val.drop s.val) (target.val.drop t.val) ((spans.val.drop i.val).map absSpan) ⦄ := by
  unfold plan.check_loop
  dsimp only
  split
  · have hindex : i.val < spans.val.length := by scalar_tac
    step*
    · rename_i p hp
      obtain ⟨ns, nt⟩ := p
      have hb := r_post1 ns nt hp
      have hspan := r_post
      step*
      rw [List.drop_eq_getElem_cons hindex, List.map_cons, ← span_post, checkFrom_step]
      rw [hp] at hspan
      cases hc : checkedSpan (previous.map absKind) (source.val.drop s.val)
          (target.val.drop t.val) (absSpan span) with
      | error e => simp [hc, absPlanResult, Except.map] at hspan
      | ok p =>
        obtain ⟨ds, dt⟩ := p
        simp only [hc, absPlanResult, Except.map, Except.ok.injEq, Prod.mk.injEq] at hspan
        simp only [Except.bind, List.drop_drop]
        simpa [hspan.1, hspan.2, i2_post, absSpan, Nat.add_comm] using r_post
    · rename_i e he
      rw [List.drop_eq_getElem_cons hindex, List.map_cons, ← span_post, checkFrom_step]
      rw [he] at r_post
      cases hc : checkedSpan (previous.map absKind) (source.val.drop s.val)
          (target.val.drop t.val) (absSpan span) with
      | error err =>
        simp only [hc, absPlanResult, Except.map, Except.error.injEq] at r_post
        simp [Except.bind, absPlanResult, r_post]
      | ok p => simp [hc, absPlanResult, Except.map] at r_post
  · have hempty : (spans.val.drop i.val).map absSpan = [] := by
      simp [List.drop_eq_nil_of_le (show spans.val.length ≤ i.val by scalar_tac)]
    step* <;> simp_all [Spec.Plan.checkFrom, absPlanResult, absPlanError, Slice.len,
      List.drop_eq_nil_iff]
    all_goals omega
termination_by spans.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem plan_check_refines (source target : Slice U8) (spans : Slice vdiff_contracts.span.Span) :
    plan.check source target spans ⦃ r =>
      absPlanResult id r = Spec.Plan.check source.val target.val (spans.val.map absSpan) ⦄ := by
  unfold plan.check
  step*
  simpa [Spec.Plan.check] using r_post

/-- Total correspondence, including typed errors and the exact input-bound
    handle. There is no admission or validity precondition. -/
@[step] theorem validate_refines (source target : Slice U8)
    (spans : Slice vdiff_contracts.span.Span) (policy : vdiff_contracts.plan.PolicyId) :
    plan.validate source target spans policy ⦃ r =>
      absPlanResult id r = (Spec.Plan.check source.val target.val (spans.val.map absSpan)).map
        (fun _ => ({ source, target, spans, policy } : plan.ValidatedPlan)) ⦄ := by
  unfold plan.validate
  step* <;> simp_all [absPlanResult, Except.map]
  all_goals split at cf_post <;> simp_all
  all_goals rw [← r_post]

/-- The read-only public accessors expose exactly the validated fields. -/
theorem validated_plan_accessors (p : plan.ValidatedPlan) :
    (plan.ValidatedPlan.impl.source p ⦃ r => r = p.source ⦄) ∧
    (plan.ValidatedPlan.impl.target p ⦃ r => r = p.target ⦄) ∧
    (plan.ValidatedPlan.impl.spans p ⦃ r => r = p.spans ⦄) ∧
    (plan.ValidatedPlan.impl.policy p ⦃ r => r = p.policy ⦄) := by
  simp [plan.ValidatedPlan.impl.source, plan.ValidatedPlan.impl.target,
    plan.ValidatedPlan.impl.spans, plan.ValidatedPlan.impl.policy]

end VerifiedDiff.Refinement
