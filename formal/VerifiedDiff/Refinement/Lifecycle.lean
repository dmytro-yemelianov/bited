import VerifiedDiff.Refinement.LifecycleAbs
import VerifiedDiff.Proofs.Lifecycle

/-! Refinement of the commit lifecycle kernel and its issuer (ADR 0021): each extracted
    transition agrees with `Spec.Lifecycle` through the abstraction functions in
    `LifecycleAbs`. -/

open Aeneas Aeneas.Std Result WP
open VerifiedDiffRust

namespace VerifiedDiff.Refinement

open VerifiedDiff.Spec

@[step] theorem lifecycle_admit_refines (identity expected : Usize) :
    vdiff_kernel.lifecycle.admit identity expected ⦃ s =>
      absLifecycleState s = Lifecycle.admit identity.val expected.val ⦄ := by
  unfold vdiff_kernel.lifecycle.admit
  simp [absLifecycleState, Lifecycle.admit, absLifecyclePhase]

@[step] theorem lifecycle_issue_refines (i : vdiff_kernel.lifecycle.Issuer) :
    vdiff_kernel.lifecycle.issue i ⦃ r =>
      absIssueResult r = Lifecycle.issue (absIssuer i) ⦄ := by
  unfold vdiff_kernel.lifecycle.issue
  obtain ⟨next, last⟩ := i
  simp only [UScalar.lt_equiv]
  split
  · rename_i hlt
    step as ⟨j, hj⟩
    simp [absIssueResult, absIssuer, Lifecycle.issue, hlt, hj]
  · rename_i hlt
    simp [absIssueResult, absIssuer, absLifecycleError, Lifecycle.issue, hlt]

@[step] theorem lifecycle_seal_refines (s : vdiff_kernel.lifecycle.State) (len : Usize) :
    vdiff_kernel.lifecycle.seal s len ⦃ r =>
      absLifecycleResult r = Lifecycle.step (absLifecycleState s) (.seal len.val) ⦄ := by
  unfold vdiff_kernel.lifecycle.seal
  obtain ⟨p, e, n, d⟩ := s
  cases p <;> simp [absLifecycleState, absLifecyclePhase, absLifecycleResult,
    absLifecycleError, Lifecycle.step, UScalar.eq_equiv, bne_iff_ne]
  split
  · simp [absLifecycleState, absLifecyclePhase, absLifecycleResult, Lifecycle.step,
      vdiff_kernel.lifecycle.moved, *]
  · simp [absLifecycleState, absLifecyclePhase, absLifecycleResult, absLifecycleError,
      Lifecycle.step, *]

@[step] theorem lifecycle_validate_refines (s : vdiff_kernel.lifecycle.State) (ok : Bool) :
    vdiff_kernel.lifecycle.validate s ok ⦃ r =>
      absLifecycleResult r = Lifecycle.step (absLifecycleState s) (.validate ok) ⦄ := by
  unfold vdiff_kernel.lifecycle.validate
  obtain ⟨p, e, n, d⟩ := s
  cases p <;> simp [absLifecycleState, absLifecyclePhase, absLifecycleResult,
    absLifecycleError, Lifecycle.step, vdiff_kernel.lifecycle.moved]
  all_goals split <;> simp_all [absLifecycleState, absLifecyclePhase, absLifecycleResult,
    absLifecycleError, Lifecycle.step, vdiff_kernel.lifecycle.moved]

@[step] theorem lifecycle_authorize_refines (s : vdiff_kernel.lifecycle.State)
    (destination : Usize) :
    vdiff_kernel.lifecycle.authorize s destination ⦃ r =>
      absLifecycleResult r = Lifecycle.step (absLifecycleState s) (.authorize destination.val) ⦄ := by
  unfold vdiff_kernel.lifecycle.authorize
  obtain ⟨p, e, n, d⟩ := s
  cases p <;> simp [absLifecycleState, absLifecyclePhase, absLifecycleResult,
    absLifecycleError, Lifecycle.step]

@[step] theorem lifecycle_cancel_refines (s : vdiff_kernel.lifecycle.State) :
    vdiff_kernel.lifecycle.cancel s ⦃ r =>
      absLifecycleResult r = Lifecycle.step (absLifecycleState s) .cancel ⦄ := by
  unfold vdiff_kernel.lifecycle.cancel
  obtain ⟨p, e, n, d⟩ := s
  cases p <;> simp [absLifecycleState, absLifecyclePhase, absLifecycleResult,
    absLifecycleError, Lifecycle.step, vdiff_kernel.lifecycle.moved]

@[step] theorem lifecycle_commit_refines (s : vdiff_kernel.lifecycle.State)
    (artifact destination : Usize) :
    vdiff_kernel.lifecycle.commit s artifact destination ⦃ r =>
      absLifecycleResult r =
        Lifecycle.step (absLifecycleState s) (.commit artifact.val destination.val) ⦄ := by
  unfold vdiff_kernel.lifecycle.commit
  obtain ⟨p, e, n, d⟩ := s
  cases p <;> simp [absLifecycleState, absLifecyclePhase, absLifecycleResult,
    absLifecycleError, Lifecycle.step, vdiff_kernel.lifecycle.moved, UScalar.eq_equiv, bne_iff_ne]
  all_goals repeat' split
  all_goals simp_all [absLifecycleState, absLifecyclePhase, absLifecycleResult,
    absLifecycleError, Lifecycle.step, vdiff_kernel.lifecycle.moved, UScalar.eq_equiv, bne_iff_ne]

@[step] theorem lifecycle_step_refines (s : vdiff_kernel.lifecycle.State)
    (e : vdiff_kernel.lifecycle.Event) :
    vdiff_kernel.lifecycle.step s e ⦃ r =>
      absLifecycleResult r = Lifecycle.step (absLifecycleState s) (absLifecycleEvent e) ⦄ := by
  unfold vdiff_kernel.lifecycle.step
  cases e
  · exact spec_mono (lifecycle_seal_refines s _) (fun _ h => h)
  · exact spec_mono (lifecycle_validate_refines s _) (fun _ h => h)
  · exact spec_mono (lifecycle_authorize_refines s _) (fun _ h => h)
  · exact spec_mono (lifecycle_cancel_refines s) (fun _ h => h)
  · exact spec_mono (lifecycle_commit_refines s _ _) (fun _ h => h)

end VerifiedDiff.Refinement
