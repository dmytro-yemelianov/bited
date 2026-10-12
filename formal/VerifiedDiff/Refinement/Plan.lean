import VerifiedDiff.Refinement.Normalization
import VerifiedDiff.Proofs.Plan

open Aeneas Aeneas.Std Result WP
open VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust

namespace VerifiedDiff.Refinement

/-- The read-only public accessors expose exactly the validated fields. -/
theorem validated_plan_accessors (p : plan.ValidatedPlan) :
    (plan.ValidatedPlan.impl.source p ⦃ r => r = p.source ⦄) ∧
    (plan.ValidatedPlan.impl.target p ⦃ r => r = p.target ⦄) ∧
    (plan.ValidatedPlan.impl.spans p ⦃ r => r = p.spans ⦄) ∧
    (plan.ValidatedPlan.impl.policy p ⦃ r => r = p.policy ⦄) := by
  simp [plan.ValidatedPlan.impl.source, plan.ValidatedPlan.impl.target,
    plan.ValidatedPlan.impl.spans, plan.ValidatedPlan.impl.policy]

end VerifiedDiff.Refinement
