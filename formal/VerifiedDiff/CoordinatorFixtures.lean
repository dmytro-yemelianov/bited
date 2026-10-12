-- Generated from conformance/coordinator.tsv by tools/fixtures.py.
import VerifiedDiff.Refinement.Coordinator

open Aeneas Aeneas.Std Result WP VerifiedDiffRust
open VerifiedDiff VerifiedDiff.Refinement

namespace VerifiedDiff.CoordinatorFixtures

def jobRef : Spec.Coordinator.JobRef := ⟨7, 3, 1⟩
def stranger : Spec.Coordinator.JobRef := ⟨7, 3, 2⟩
def rustJob : vdiff_contracts.coordinator.JobRef :=
  { job := Usize.ofNat 7 (by decide), request := Usize.ofNat 3 (by decide),
    generation := Usize.ofNat 1 (by decide) }
def rustStranger : vdiff_contracts.coordinator.JobRef :=
  { job := Usize.ofNat 7 (by decide), request := Usize.ofNat 3 (by decide),
    generation := Usize.ofNat 2 (by decide) }

def rustPhase : Spec.Coordinator.Phase → vdiff_contracts.coordinator.Phase
  | .preparing => .Preparing
  | .diffing => .Diffing
  | .checking => .Checking
  | .encoding => .Encoding
  | .cleaning => .Cleaning
  | .done => .Done
  | .failed => .Failed

private theorem valid_small (c : vdiff_kernel.coordinator.Coordinator)
    (h : Spec.Coordinator.Valid 65535 (absCoordinator c)) :
    Spec.Coordinator.Valid Usize.max (absCoordinator c) :=
  ⟨h.1.trans (by scalar_tac), h.2⟩

def empty_c0 : Spec.Coordinator.Coordinator :=
  ⟨jobRef, ⟨0, 0, 0, false, false⟩, Spec.Coordinator.Phase.preparing⟩
theorem empty_spec_admit : Spec.Coordinator.admit jobRef 0 0 = .ok empty_c0 := by decide
theorem empty_rust_admit : vdiff_kernel.coordinator.admit rustJob 0#usize 0#usize
    ⦃ r => absCoordinatorResult absCoordinator r = .ok empty_c0 ⦄ := by
  apply spec_mono (coordinator_admit_refines rustJob 0#usize 0#usize)
  intro r h
  exact h.trans (by decide)

theorem empty_final : empty_c0 =
  ⟨jobRef, ⟨0, 0, 0, false, false⟩, Spec.Coordinator.Phase.preparing⟩ := by decide

theorem bad_cleanup_spec_admit : Spec.Coordinator.admit jobRef 2 3 = .error .cleanupLimit := by decide
theorem bad_cleanup_rust_admit : vdiff_kernel.coordinator.admit rustJob 2#usize 3#usize
    ⦃ r => absCoordinatorResult absCoordinator r = .error .cleanupLimit ⦄ := by
  apply spec_mono (coordinator_admit_refines rustJob 2#usize 3#usize)
  intro r h
  exact h.trans (by decide)

def phase_order_c0 : Spec.Coordinator.Coordinator :=
  ⟨jobRef, ⟨6, 2, 0, false, false⟩, Spec.Coordinator.Phase.preparing⟩
theorem phase_order_spec_admit : Spec.Coordinator.admit jobRef 8 2 = .ok phase_order_c0 := by decide
theorem phase_order_rust_admit : vdiff_kernel.coordinator.admit rustJob 8#usize 2#usize
    ⦃ r => absCoordinatorResult absCoordinator r = .ok phase_order_c0 ⦄ := by
  apply spec_mono (coordinator_admit_refines rustJob 8#usize 2#usize)
  intro r h
  exact h.trans (by decide)

def phase_order_r0 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat phase_order_c0.ledger.computation (by decide),
    Usize.ofNat phase_order_c0.ledger.cleanup (by decide),
    Usize.ofNat phase_order_c0.ledger.grant (by decide),
    phase_order_c0.ledger.active, phase_order_c0.ledger.cleaning⟩, rustPhase phase_order_c0.phase⟩
def phase_order_c1 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.enterDiffing phase_order_c0 jobRef).2
theorem phase_order_step0 : (Spec.Coordinator.enterDiffing phase_order_c0 jobRef).1 = .ok () := by decide
theorem phase_order_rust0 : vdiff_kernel.coordinator.enter_diffing phase_order_r0 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), phase_order_c1) ⦄ := by
  apply spec_mono (coordinator_enter_diffing_refines phase_order_r0 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.enterDiffing (absCoordinator phase_order_r0) (absJobRef rustJob)
      = (.ok (), phase_order_c1) := by decide
  exact h.trans hs

def phase_order_r1 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat phase_order_c1.ledger.computation (by decide),
    Usize.ofNat phase_order_c1.ledger.cleanup (by decide),
    Usize.ofNat phase_order_c1.ledger.grant (by decide),
    phase_order_c1.ledger.active, phase_order_c1.ledger.cleaning⟩, rustPhase phase_order_c1.phase⟩
def phase_order_c2 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.enterChecking phase_order_c1 jobRef).2
theorem phase_order_step1 : (Spec.Coordinator.enterChecking phase_order_c1 jobRef).1 = .ok () := by decide
theorem phase_order_rust1 : vdiff_kernel.coordinator.enter_checking phase_order_r1 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), phase_order_c2) ⦄ := by
  apply spec_mono (coordinator_enter_checking_refines phase_order_r1 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.enterChecking (absCoordinator phase_order_r1) (absJobRef rustJob)
      = (.ok (), phase_order_c2) := by decide
  exact h.trans hs

def phase_order_r2 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat phase_order_c2.ledger.computation (by decide),
    Usize.ofNat phase_order_c2.ledger.cleanup (by decide),
    Usize.ofNat phase_order_c2.ledger.grant (by decide),
    phase_order_c2.ledger.active, phase_order_c2.ledger.cleaning⟩, rustPhase phase_order_c2.phase⟩
def phase_order_c3 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.enterEncoding phase_order_c2 jobRef).2
theorem phase_order_step2 : (Spec.Coordinator.enterEncoding phase_order_c2 jobRef).1 = .ok () := by decide
theorem phase_order_rust2 : vdiff_kernel.coordinator.enter_encoding phase_order_r2 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), phase_order_c3) ⦄ := by
  apply spec_mono (coordinator_enter_encoding_refines phase_order_r2 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.enterEncoding (absCoordinator phase_order_r2) (absJobRef rustJob)
      = (.ok (), phase_order_c3) := by decide
  exact h.trans hs

def phase_order_r3 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat phase_order_c3.ledger.computation (by decide),
    Usize.ofNat phase_order_c3.ledger.cleanup (by decide),
    Usize.ofNat phase_order_c3.ledger.grant (by decide),
    phase_order_c3.ledger.active, phase_order_c3.ledger.cleaning⟩, rustPhase phase_order_c3.phase⟩
def phase_order_c4 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.startCleanup phase_order_c3 jobRef).2
theorem phase_order_step3 : (Spec.Coordinator.startCleanup phase_order_c3 jobRef).1 = .ok () := by decide
theorem phase_order_rust3 : vdiff_kernel.coordinator.start_cleanup phase_order_r3 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), phase_order_c4) ⦄ := by
  apply spec_mono (coordinator_start_cleanup_refines phase_order_r3 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.startCleanup (absCoordinator phase_order_r3) (absJobRef rustJob)
      = (.ok (), phase_order_c4) := by decide
  exact h.trans hs

def phase_order_r4 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat phase_order_c4.ledger.computation (by decide),
    Usize.ofNat phase_order_c4.ledger.cleanup (by decide),
    Usize.ofNat phase_order_c4.ledger.grant (by decide),
    phase_order_c4.ledger.active, phase_order_c4.ledger.cleaning⟩, rustPhase phase_order_c4.phase⟩
def phase_order_c5 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.finish phase_order_c4 jobRef).2
theorem phase_order_step4 : (Spec.Coordinator.finish phase_order_c4 jobRef).1 = .ok () := by decide
theorem phase_order_rust4 : vdiff_kernel.coordinator.finish phase_order_r4 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), phase_order_c5) ⦄ := by
  apply spec_mono (coordinator_finish_refines phase_order_r4 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.finish (absCoordinator phase_order_r4) (absJobRef rustJob)
      = (.ok (), phase_order_c5) := by decide
  exact h.trans hs

theorem phase_order_final : phase_order_c5 =
  ⟨jobRef, ⟨6, 2, 0, false, true⟩, Spec.Coordinator.Phase.done⟩ := by decide

def phase_skip_c0 : Spec.Coordinator.Coordinator :=
  ⟨jobRef, ⟨6, 2, 0, false, false⟩, Spec.Coordinator.Phase.preparing⟩
theorem phase_skip_spec_admit : Spec.Coordinator.admit jobRef 8 2 = .ok phase_skip_c0 := by decide
theorem phase_skip_rust_admit : vdiff_kernel.coordinator.admit rustJob 8#usize 2#usize
    ⦃ r => absCoordinatorResult absCoordinator r = .ok phase_skip_c0 ⦄ := by
  apply spec_mono (coordinator_admit_refines rustJob 8#usize 2#usize)
  intro r h
  exact h.trans (by decide)

def phase_skip_r0 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat phase_skip_c0.ledger.computation (by decide),
    Usize.ofNat phase_skip_c0.ledger.cleanup (by decide),
    Usize.ofNat phase_skip_c0.ledger.grant (by decide),
    phase_skip_c0.ledger.active, phase_skip_c0.ledger.cleaning⟩, rustPhase phase_skip_c0.phase⟩
def phase_skip_c1 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.enterChecking phase_skip_c0 jobRef).2
theorem phase_skip_step0 : (Spec.Coordinator.enterChecking phase_skip_c0 jobRef).1 = .error .phase := by decide
theorem phase_skip_rust0 : vdiff_kernel.coordinator.enter_checking phase_skip_r0 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.error .phase, phase_skip_c1) ⦄ := by
  apply spec_mono (coordinator_enter_checking_refines phase_skip_r0 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.enterChecking (absCoordinator phase_skip_r0) (absJobRef rustJob)
      = (.error .phase, phase_skip_c1) := by decide
  exact h.trans hs

def phase_skip_r1 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat phase_skip_c1.ledger.computation (by decide),
    Usize.ofNat phase_skip_c1.ledger.cleanup (by decide),
    Usize.ofNat phase_skip_c1.ledger.grant (by decide),
    phase_skip_c1.ledger.active, phase_skip_c1.ledger.cleaning⟩, rustPhase phase_skip_c1.phase⟩
def phase_skip_c2 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.enterDiffing phase_skip_c1 jobRef).2
theorem phase_skip_step1 : (Spec.Coordinator.enterDiffing phase_skip_c1 jobRef).1 = .ok () := by decide
theorem phase_skip_rust1 : vdiff_kernel.coordinator.enter_diffing phase_skip_r1 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), phase_skip_c2) ⦄ := by
  apply spec_mono (coordinator_enter_diffing_refines phase_skip_r1 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.enterDiffing (absCoordinator phase_skip_r1) (absJobRef rustJob)
      = (.ok (), phase_skip_c2) := by decide
  exact h.trans hs

theorem phase_skip_final : phase_skip_c2 =
  ⟨jobRef, ⟨6, 2, 0, false, false⟩, Spec.Coordinator.Phase.diffing⟩ := by decide

def cleanup_from_diffing_c0 : Spec.Coordinator.Coordinator :=
  ⟨jobRef, ⟨6, 2, 0, false, false⟩, Spec.Coordinator.Phase.preparing⟩
theorem cleanup_from_diffing_spec_admit : Spec.Coordinator.admit jobRef 8 2 = .ok cleanup_from_diffing_c0 := by decide
theorem cleanup_from_diffing_rust_admit : vdiff_kernel.coordinator.admit rustJob 8#usize 2#usize
    ⦃ r => absCoordinatorResult absCoordinator r = .ok cleanup_from_diffing_c0 ⦄ := by
  apply spec_mono (coordinator_admit_refines rustJob 8#usize 2#usize)
  intro r h
  exact h.trans (by decide)

def cleanup_from_diffing_r0 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat cleanup_from_diffing_c0.ledger.computation (by decide),
    Usize.ofNat cleanup_from_diffing_c0.ledger.cleanup (by decide),
    Usize.ofNat cleanup_from_diffing_c0.ledger.grant (by decide),
    cleanup_from_diffing_c0.ledger.active, cleanup_from_diffing_c0.ledger.cleaning⟩, rustPhase cleanup_from_diffing_c0.phase⟩
def cleanup_from_diffing_c1 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.enterDiffing cleanup_from_diffing_c0 jobRef).2
theorem cleanup_from_diffing_step0 : (Spec.Coordinator.enterDiffing cleanup_from_diffing_c0 jobRef).1 = .ok () := by decide
theorem cleanup_from_diffing_rust0 : vdiff_kernel.coordinator.enter_diffing cleanup_from_diffing_r0 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), cleanup_from_diffing_c1) ⦄ := by
  apply spec_mono (coordinator_enter_diffing_refines cleanup_from_diffing_r0 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.enterDiffing (absCoordinator cleanup_from_diffing_r0) (absJobRef rustJob)
      = (.ok (), cleanup_from_diffing_c1) := by decide
  exact h.trans hs

def cleanup_from_diffing_r1 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat cleanup_from_diffing_c1.ledger.computation (by decide),
    Usize.ofNat cleanup_from_diffing_c1.ledger.cleanup (by decide),
    Usize.ofNat cleanup_from_diffing_c1.ledger.grant (by decide),
    cleanup_from_diffing_c1.ledger.active, cleanup_from_diffing_c1.ledger.cleaning⟩, rustPhase cleanup_from_diffing_c1.phase⟩
def cleanup_from_diffing_c2 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.startCleanup cleanup_from_diffing_c1 jobRef).2
theorem cleanup_from_diffing_step1 : (Spec.Coordinator.startCleanup cleanup_from_diffing_c1 jobRef).1 = .ok () := by decide
theorem cleanup_from_diffing_rust1 : vdiff_kernel.coordinator.start_cleanup cleanup_from_diffing_r1 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), cleanup_from_diffing_c2) ⦄ := by
  apply spec_mono (coordinator_start_cleanup_refines cleanup_from_diffing_r1 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.startCleanup (absCoordinator cleanup_from_diffing_r1) (absJobRef rustJob)
      = (.ok (), cleanup_from_diffing_c2) := by decide
  exact h.trans hs

def cleanup_from_diffing_r2 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat cleanup_from_diffing_c2.ledger.computation (by decide),
    Usize.ofNat cleanup_from_diffing_c2.ledger.cleanup (by decide),
    Usize.ofNat cleanup_from_diffing_c2.ledger.grant (by decide),
    cleanup_from_diffing_c2.ledger.active, cleanup_from_diffing_c2.ledger.cleaning⟩, rustPhase cleanup_from_diffing_c2.phase⟩
def cleanup_from_diffing_c3 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.finish cleanup_from_diffing_c2 jobRef).2
theorem cleanup_from_diffing_step2 : (Spec.Coordinator.finish cleanup_from_diffing_c2 jobRef).1 = .ok () := by decide
theorem cleanup_from_diffing_rust2 : vdiff_kernel.coordinator.finish cleanup_from_diffing_r2 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), cleanup_from_diffing_c3) ⦄ := by
  apply spec_mono (coordinator_finish_refines cleanup_from_diffing_r2 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.finish (absCoordinator cleanup_from_diffing_r2) (absJobRef rustJob)
      = (.ok (), cleanup_from_diffing_c3) := by decide
  exact h.trans hs

theorem cleanup_from_diffing_final : cleanup_from_diffing_c3 =
  ⟨jobRef, ⟨6, 2, 0, false, true⟩, Spec.Coordinator.Phase.done⟩ := by decide

def cleanup_from_failure_c0 : Spec.Coordinator.Coordinator :=
  ⟨jobRef, ⟨6, 2, 0, false, false⟩, Spec.Coordinator.Phase.preparing⟩
theorem cleanup_from_failure_spec_admit : Spec.Coordinator.admit jobRef 8 2 = .ok cleanup_from_failure_c0 := by decide
theorem cleanup_from_failure_rust_admit : vdiff_kernel.coordinator.admit rustJob 8#usize 2#usize
    ⦃ r => absCoordinatorResult absCoordinator r = .ok cleanup_from_failure_c0 ⦄ := by
  apply spec_mono (coordinator_admit_refines rustJob 8#usize 2#usize)
  intro r h
  exact h.trans (by decide)

def cleanup_from_failure_r0 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat cleanup_from_failure_c0.ledger.computation (by decide),
    Usize.ofNat cleanup_from_failure_c0.ledger.cleanup (by decide),
    Usize.ofNat cleanup_from_failure_c0.ledger.grant (by decide),
    cleanup_from_failure_c0.ledger.active, cleanup_from_failure_c0.ledger.cleaning⟩, rustPhase cleanup_from_failure_c0.phase⟩
def cleanup_from_failure_c1 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.fail cleanup_from_failure_c0 jobRef).2
theorem cleanup_from_failure_step0 : (Spec.Coordinator.fail cleanup_from_failure_c0 jobRef).1 = .ok () := by decide
theorem cleanup_from_failure_rust0 : vdiff_kernel.coordinator.fail cleanup_from_failure_r0 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), cleanup_from_failure_c1) ⦄ := by
  apply spec_mono (coordinator_fail_refines cleanup_from_failure_r0 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.fail (absCoordinator cleanup_from_failure_r0) (absJobRef rustJob)
      = (.ok (), cleanup_from_failure_c1) := by decide
  exact h.trans hs

def cleanup_from_failure_r1 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat cleanup_from_failure_c1.ledger.computation (by decide),
    Usize.ofNat cleanup_from_failure_c1.ledger.cleanup (by decide),
    Usize.ofNat cleanup_from_failure_c1.ledger.grant (by decide),
    cleanup_from_failure_c1.ledger.active, cleanup_from_failure_c1.ledger.cleaning⟩, rustPhase cleanup_from_failure_c1.phase⟩
def cleanup_from_failure_c2 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.startCleanup cleanup_from_failure_c1 jobRef).2
theorem cleanup_from_failure_step1 : (Spec.Coordinator.startCleanup cleanup_from_failure_c1 jobRef).1 = .ok () := by decide
theorem cleanup_from_failure_rust1 : vdiff_kernel.coordinator.start_cleanup cleanup_from_failure_r1 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), cleanup_from_failure_c2) ⦄ := by
  apply spec_mono (coordinator_start_cleanup_refines cleanup_from_failure_r1 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.startCleanup (absCoordinator cleanup_from_failure_r1) (absJobRef rustJob)
      = (.ok (), cleanup_from_failure_c2) := by decide
  exact h.trans hs

def cleanup_from_failure_r2 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat cleanup_from_failure_c2.ledger.computation (by decide),
    Usize.ofNat cleanup_from_failure_c2.ledger.cleanup (by decide),
    Usize.ofNat cleanup_from_failure_c2.ledger.grant (by decide),
    cleanup_from_failure_c2.ledger.active, cleanup_from_failure_c2.ledger.cleaning⟩, rustPhase cleanup_from_failure_c2.phase⟩
def cleanup_from_failure_c3 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.finish cleanup_from_failure_c2 jobRef).2
theorem cleanup_from_failure_step2 : (Spec.Coordinator.finish cleanup_from_failure_c2 jobRef).1 = .ok () := by decide
theorem cleanup_from_failure_rust2 : vdiff_kernel.coordinator.finish cleanup_from_failure_r2 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), cleanup_from_failure_c3) ⦄ := by
  apply spec_mono (coordinator_finish_refines cleanup_from_failure_r2 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.finish (absCoordinator cleanup_from_failure_r2) (absJobRef rustJob)
      = (.ok (), cleanup_from_failure_c3) := by decide
  exact h.trans hs

theorem cleanup_from_failure_final : cleanup_from_failure_c3 =
  ⟨jobRef, ⟨6, 2, 0, false, true⟩, Spec.Coordinator.Phase.done⟩ := by decide

def correlation_mismatch_c0 : Spec.Coordinator.Coordinator :=
  ⟨jobRef, ⟨6, 2, 0, false, false⟩, Spec.Coordinator.Phase.preparing⟩
theorem correlation_mismatch_spec_admit : Spec.Coordinator.admit jobRef 8 2 = .ok correlation_mismatch_c0 := by decide
theorem correlation_mismatch_rust_admit : vdiff_kernel.coordinator.admit rustJob 8#usize 2#usize
    ⦃ r => absCoordinatorResult absCoordinator r = .ok correlation_mismatch_c0 ⦄ := by
  apply spec_mono (coordinator_admit_refines rustJob 8#usize 2#usize)
  intro r h
  exact h.trans (by decide)

def correlation_mismatch_r0 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat correlation_mismatch_c0.ledger.computation (by decide),
    Usize.ofNat correlation_mismatch_c0.ledger.cleanup (by decide),
    Usize.ofNat correlation_mismatch_c0.ledger.grant (by decide),
    correlation_mismatch_c0.ledger.active, correlation_mismatch_c0.ledger.cleaning⟩, rustPhase correlation_mismatch_c0.phase⟩
def correlation_mismatch_c1 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.reserve correlation_mismatch_c0 stranger 1 1).2
theorem correlation_mismatch_step0 : (Spec.Coordinator.reserve correlation_mismatch_c0 stranger 1 1).1 = .error .correlation := by decide
theorem correlation_mismatch_rust0 : vdiff_kernel.coordinator.reserve correlation_mismatch_r0 rustStranger 1#usize 1#usize
    ⦃ r t => (absCoordinatorResult (·.val) r, absCoordinator t) = (.error .correlation, correlation_mismatch_c1) ⦄ := by
  apply spec_mono (coordinator_reserve_refines correlation_mismatch_r0 rustStranger 1#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.reserve (absCoordinator correlation_mismatch_r0) (absJobRef rustStranger) 1 1
      = (.error .correlation, correlation_mismatch_c1) := by decide
  exact h.trans hs

def correlation_mismatch_r1 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat correlation_mismatch_c1.ledger.computation (by decide),
    Usize.ofNat correlation_mismatch_c1.ledger.cleanup (by decide),
    Usize.ofNat correlation_mismatch_c1.ledger.grant (by decide),
    correlation_mismatch_c1.ledger.active, correlation_mismatch_c1.ledger.cleaning⟩, rustPhase correlation_mismatch_c1.phase⟩
def correlation_mismatch_c2 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.reserve correlation_mismatch_c1 jobRef 1 1).2
theorem correlation_mismatch_step1 : (Spec.Coordinator.reserve correlation_mismatch_c1 jobRef 1 1).1 = .ok 1 := by decide
theorem correlation_mismatch_rust1 : vdiff_kernel.coordinator.reserve correlation_mismatch_r1 rustJob 1#usize 1#usize
    ⦃ r t => (absCoordinatorResult (·.val) r, absCoordinator t) = (.ok 1, correlation_mismatch_c2) ⦄ := by
  apply spec_mono (coordinator_reserve_refines correlation_mismatch_r1 rustJob 1#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.reserve (absCoordinator correlation_mismatch_r1) (absJobRef rustJob) 1 1
      = (.ok 1, correlation_mismatch_c2) := by decide
  exact h.trans hs

def correlation_mismatch_r2 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat correlation_mismatch_c2.ledger.computation (by decide),
    Usize.ofNat correlation_mismatch_c2.ledger.cleanup (by decide),
    Usize.ofNat correlation_mismatch_c2.ledger.grant (by decide),
    correlation_mismatch_c2.ledger.active, correlation_mismatch_c2.ledger.cleaning⟩, rustPhase correlation_mismatch_c2.phase⟩
def correlation_mismatch_c3 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.settle correlation_mismatch_c2 stranger 0).2
theorem correlation_mismatch_step2 : (Spec.Coordinator.settle correlation_mismatch_c2 stranger 0).1 = .error .correlation := by decide
theorem correlation_mismatch_rust2 : vdiff_kernel.coordinator.settle correlation_mismatch_r2 rustStranger 0#usize
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.error .correlation, correlation_mismatch_c3) ⦄ := by
  apply spec_mono (coordinator_settle_refines correlation_mismatch_r2 rustStranger 0#usize (valid_small correlation_mismatch_r2 (by unfold Spec.Coordinator.Valid Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance absCoordinator absLedger; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.settle (absCoordinator correlation_mismatch_r2) (absJobRef rustStranger) 0
      = (.error .correlation, correlation_mismatch_c3) := by decide
  exact h.trans hs

def correlation_mismatch_r3 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat correlation_mismatch_c3.ledger.computation (by decide),
    Usize.ofNat correlation_mismatch_c3.ledger.cleanup (by decide),
    Usize.ofNat correlation_mismatch_c3.ledger.grant (by decide),
    correlation_mismatch_c3.ledger.active, correlation_mismatch_c3.ledger.cleaning⟩, rustPhase correlation_mismatch_c3.phase⟩
def correlation_mismatch_c4 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.settle correlation_mismatch_c3 jobRef 0).2
theorem correlation_mismatch_step3 : (Spec.Coordinator.settle correlation_mismatch_c3 jobRef 0).1 = .ok () := by decide
theorem correlation_mismatch_rust3 : vdiff_kernel.coordinator.settle correlation_mismatch_r3 rustJob 0#usize
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), correlation_mismatch_c4) ⦄ := by
  apply spec_mono (coordinator_settle_refines correlation_mismatch_r3 rustJob 0#usize (valid_small correlation_mismatch_r3 (by unfold Spec.Coordinator.Valid Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance absCoordinator absLedger; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.settle (absCoordinator correlation_mismatch_r3) (absJobRef rustJob) 0
      = (.ok (), correlation_mismatch_c4) := by decide
  exact h.trans hs

def correlation_mismatch_r4 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat correlation_mismatch_c4.ledger.computation (by decide),
    Usize.ofNat correlation_mismatch_c4.ledger.cleanup (by decide),
    Usize.ofNat correlation_mismatch_c4.ledger.grant (by decide),
    correlation_mismatch_c4.ledger.active, correlation_mismatch_c4.ledger.cleaning⟩, rustPhase correlation_mismatch_c4.phase⟩
def correlation_mismatch_c5 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.startCleanup correlation_mismatch_c4 stranger).2
theorem correlation_mismatch_step4 : (Spec.Coordinator.startCleanup correlation_mismatch_c4 stranger).1 = .error .correlation := by decide
theorem correlation_mismatch_rust4 : vdiff_kernel.coordinator.start_cleanup correlation_mismatch_r4 rustStranger
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.error .correlation, correlation_mismatch_c5) ⦄ := by
  apply spec_mono (coordinator_start_cleanup_refines correlation_mismatch_r4 rustStranger)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.startCleanup (absCoordinator correlation_mismatch_r4) (absJobRef rustStranger)
      = (.error .correlation, correlation_mismatch_c5) := by decide
  exact h.trans hs

def correlation_mismatch_r5 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat correlation_mismatch_c5.ledger.computation (by decide),
    Usize.ofNat correlation_mismatch_c5.ledger.cleanup (by decide),
    Usize.ofNat correlation_mismatch_c5.ledger.grant (by decide),
    correlation_mismatch_c5.ledger.active, correlation_mismatch_c5.ledger.cleaning⟩, rustPhase correlation_mismatch_c5.phase⟩
def correlation_mismatch_c6 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.enterDiffing correlation_mismatch_c5 stranger).2
theorem correlation_mismatch_step5 : (Spec.Coordinator.enterDiffing correlation_mismatch_c5 stranger).1 = .error .correlation := by decide
theorem correlation_mismatch_rust5 : vdiff_kernel.coordinator.enter_diffing correlation_mismatch_r5 rustStranger
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.error .correlation, correlation_mismatch_c6) ⦄ := by
  apply spec_mono (coordinator_enter_diffing_refines correlation_mismatch_r5 rustStranger)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.enterDiffing (absCoordinator correlation_mismatch_r5) (absJobRef rustStranger)
      = (.error .correlation, correlation_mismatch_c6) := by decide
  exact h.trans hs

def correlation_mismatch_r6 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat correlation_mismatch_c6.ledger.computation (by decide),
    Usize.ofNat correlation_mismatch_c6.ledger.cleanup (by decide),
    Usize.ofNat correlation_mismatch_c6.ledger.grant (by decide),
    correlation_mismatch_c6.ledger.active, correlation_mismatch_c6.ledger.cleaning⟩, rustPhase correlation_mismatch_c6.phase⟩
def correlation_mismatch_c7 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.enterDiffing correlation_mismatch_c6 jobRef).2
theorem correlation_mismatch_step6 : (Spec.Coordinator.enterDiffing correlation_mismatch_c6 jobRef).1 = .ok () := by decide
theorem correlation_mismatch_rust6 : vdiff_kernel.coordinator.enter_diffing correlation_mismatch_r6 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), correlation_mismatch_c7) ⦄ := by
  apply spec_mono (coordinator_enter_diffing_refines correlation_mismatch_r6 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.enterDiffing (absCoordinator correlation_mismatch_r6) (absJobRef rustJob)
      = (.ok (), correlation_mismatch_c7) := by decide
  exact h.trans hs

theorem correlation_mismatch_final : correlation_mismatch_c7 =
  ⟨jobRef, ⟨6, 2, 0, false, false⟩, Spec.Coordinator.Phase.diffing⟩ := by decide

def reservation_blocks_phase_c0 : Spec.Coordinator.Coordinator :=
  ⟨jobRef, ⟨6, 2, 0, false, false⟩, Spec.Coordinator.Phase.preparing⟩
theorem reservation_blocks_phase_spec_admit : Spec.Coordinator.admit jobRef 8 2 = .ok reservation_blocks_phase_c0 := by decide
theorem reservation_blocks_phase_rust_admit : vdiff_kernel.coordinator.admit rustJob 8#usize 2#usize
    ⦃ r => absCoordinatorResult absCoordinator r = .ok reservation_blocks_phase_c0 ⦄ := by
  apply spec_mono (coordinator_admit_refines rustJob 8#usize 2#usize)
  intro r h
  exact h.trans (by decide)

def reservation_blocks_phase_r0 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat reservation_blocks_phase_c0.ledger.computation (by decide),
    Usize.ofNat reservation_blocks_phase_c0.ledger.cleanup (by decide),
    Usize.ofNat reservation_blocks_phase_c0.ledger.grant (by decide),
    reservation_blocks_phase_c0.ledger.active, reservation_blocks_phase_c0.ledger.cleaning⟩, rustPhase reservation_blocks_phase_c0.phase⟩
def reservation_blocks_phase_c1 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.reserve reservation_blocks_phase_c0 jobRef 2 2).2
theorem reservation_blocks_phase_step0 : (Spec.Coordinator.reserve reservation_blocks_phase_c0 jobRef 2 2).1 = .ok 2 := by decide
theorem reservation_blocks_phase_rust0 : vdiff_kernel.coordinator.reserve reservation_blocks_phase_r0 rustJob 2#usize 2#usize
    ⦃ r t => (absCoordinatorResult (·.val) r, absCoordinator t) = (.ok 2, reservation_blocks_phase_c1) ⦄ := by
  apply spec_mono (coordinator_reserve_refines reservation_blocks_phase_r0 rustJob 2#usize 2#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.reserve (absCoordinator reservation_blocks_phase_r0) (absJobRef rustJob) 2 2
      = (.ok 2, reservation_blocks_phase_c1) := by decide
  exact h.trans hs

def reservation_blocks_phase_r1 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat reservation_blocks_phase_c1.ledger.computation (by decide),
    Usize.ofNat reservation_blocks_phase_c1.ledger.cleanup (by decide),
    Usize.ofNat reservation_blocks_phase_c1.ledger.grant (by decide),
    reservation_blocks_phase_c1.ledger.active, reservation_blocks_phase_c1.ledger.cleaning⟩, rustPhase reservation_blocks_phase_c1.phase⟩
def reservation_blocks_phase_c2 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.enterDiffing reservation_blocks_phase_c1 jobRef).2
theorem reservation_blocks_phase_step1 : (Spec.Coordinator.enterDiffing reservation_blocks_phase_c1 jobRef).1 = .error (.fuel .activeGrant) := by decide
theorem reservation_blocks_phase_rust1 : vdiff_kernel.coordinator.enter_diffing reservation_blocks_phase_r1 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.error (.fuel .activeGrant), reservation_blocks_phase_c2) ⦄ := by
  apply spec_mono (coordinator_enter_diffing_refines reservation_blocks_phase_r1 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.enterDiffing (absCoordinator reservation_blocks_phase_r1) (absJobRef rustJob)
      = (.error (.fuel .activeGrant), reservation_blocks_phase_c2) := by decide
  exact h.trans hs

def reservation_blocks_phase_r2 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat reservation_blocks_phase_c2.ledger.computation (by decide),
    Usize.ofNat reservation_blocks_phase_c2.ledger.cleanup (by decide),
    Usize.ofNat reservation_blocks_phase_c2.ledger.grant (by decide),
    reservation_blocks_phase_c2.ledger.active, reservation_blocks_phase_c2.ledger.cleaning⟩, rustPhase reservation_blocks_phase_c2.phase⟩
def reservation_blocks_phase_c3 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.settle reservation_blocks_phase_c2 jobRef 2).2
theorem reservation_blocks_phase_step2 : (Spec.Coordinator.settle reservation_blocks_phase_c2 jobRef 2).1 = .ok () := by decide
theorem reservation_blocks_phase_rust2 : vdiff_kernel.coordinator.settle reservation_blocks_phase_r2 rustJob 2#usize
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), reservation_blocks_phase_c3) ⦄ := by
  apply spec_mono (coordinator_settle_refines reservation_blocks_phase_r2 rustJob 2#usize (valid_small reservation_blocks_phase_r2 (by unfold Spec.Coordinator.Valid Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance absCoordinator absLedger; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.settle (absCoordinator reservation_blocks_phase_r2) (absJobRef rustJob) 2
      = (.ok (), reservation_blocks_phase_c3) := by decide
  exact h.trans hs

def reservation_blocks_phase_r3 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat reservation_blocks_phase_c3.ledger.computation (by decide),
    Usize.ofNat reservation_blocks_phase_c3.ledger.cleanup (by decide),
    Usize.ofNat reservation_blocks_phase_c3.ledger.grant (by decide),
    reservation_blocks_phase_c3.ledger.active, reservation_blocks_phase_c3.ledger.cleaning⟩, rustPhase reservation_blocks_phase_c3.phase⟩
def reservation_blocks_phase_c4 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.enterDiffing reservation_blocks_phase_c3 jobRef).2
theorem reservation_blocks_phase_step3 : (Spec.Coordinator.enterDiffing reservation_blocks_phase_c3 jobRef).1 = .ok () := by decide
theorem reservation_blocks_phase_rust3 : vdiff_kernel.coordinator.enter_diffing reservation_blocks_phase_r3 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), reservation_blocks_phase_c4) ⦄ := by
  apply spec_mono (coordinator_enter_diffing_refines reservation_blocks_phase_r3 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.enterDiffing (absCoordinator reservation_blocks_phase_r3) (absJobRef rustJob)
      = (.ok (), reservation_blocks_phase_c4) := by decide
  exact h.trans hs

theorem reservation_blocks_phase_final : reservation_blocks_phase_c4 =
  ⟨jobRef, ⟨4, 2, 0, false, false⟩, Spec.Coordinator.Phase.diffing⟩ := by decide

def conservative_fault_c0 : Spec.Coordinator.Coordinator :=
  ⟨jobRef, ⟨6, 2, 0, false, false⟩, Spec.Coordinator.Phase.preparing⟩
theorem conservative_fault_spec_admit : Spec.Coordinator.admit jobRef 8 2 = .ok conservative_fault_c0 := by decide
theorem conservative_fault_rust_admit : vdiff_kernel.coordinator.admit rustJob 8#usize 2#usize
    ⦃ r => absCoordinatorResult absCoordinator r = .ok conservative_fault_c0 ⦄ := by
  apply spec_mono (coordinator_admit_refines rustJob 8#usize 2#usize)
  intro r h
  exact h.trans (by decide)

def conservative_fault_r0 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat conservative_fault_c0.ledger.computation (by decide),
    Usize.ofNat conservative_fault_c0.ledger.cleanup (by decide),
    Usize.ofNat conservative_fault_c0.ledger.grant (by decide),
    conservative_fault_c0.ledger.active, conservative_fault_c0.ledger.cleaning⟩, rustPhase conservative_fault_c0.phase⟩
def conservative_fault_c1 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.enterDiffing conservative_fault_c0 jobRef).2
theorem conservative_fault_step0 : (Spec.Coordinator.enterDiffing conservative_fault_c0 jobRef).1 = .ok () := by decide
theorem conservative_fault_rust0 : vdiff_kernel.coordinator.enter_diffing conservative_fault_r0 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), conservative_fault_c1) ⦄ := by
  apply spec_mono (coordinator_enter_diffing_refines conservative_fault_r0 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.enterDiffing (absCoordinator conservative_fault_r0) (absJobRef rustJob)
      = (.ok (), conservative_fault_c1) := by decide
  exact h.trans hs

def conservative_fault_r1 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat conservative_fault_c1.ledger.computation (by decide),
    Usize.ofNat conservative_fault_c1.ledger.cleanup (by decide),
    Usize.ofNat conservative_fault_c1.ledger.grant (by decide),
    conservative_fault_c1.ledger.active, conservative_fault_c1.ledger.cleaning⟩, rustPhase conservative_fault_c1.phase⟩
def conservative_fault_c2 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.reserve conservative_fault_c1 jobRef 3 1).2
theorem conservative_fault_step1 : (Spec.Coordinator.reserve conservative_fault_c1 jobRef 3 1).1 = .ok 3 := by decide
theorem conservative_fault_rust1 : vdiff_kernel.coordinator.reserve conservative_fault_r1 rustJob 3#usize 1#usize
    ⦃ r t => (absCoordinatorResult (·.val) r, absCoordinator t) = (.ok 3, conservative_fault_c2) ⦄ := by
  apply spec_mono (coordinator_reserve_refines conservative_fault_r1 rustJob 3#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.reserve (absCoordinator conservative_fault_r1) (absJobRef rustJob) 3 1
      = (.ok 3, conservative_fault_c2) := by decide
  exact h.trans hs

def conservative_fault_r2 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat conservative_fault_c2.ledger.computation (by decide),
    Usize.ofNat conservative_fault_c2.ledger.cleanup (by decide),
    Usize.ofNat conservative_fault_c2.ledger.grant (by decide),
    conservative_fault_c2.ledger.active, conservative_fault_c2.ledger.cleaning⟩, rustPhase conservative_fault_c2.phase⟩
def conservative_fault_c3 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.fail conservative_fault_c2 jobRef).2
theorem conservative_fault_step2 : (Spec.Coordinator.fail conservative_fault_c2 jobRef).1 = .error (.fuel .activeGrant) := by decide
theorem conservative_fault_rust2 : vdiff_kernel.coordinator.fail conservative_fault_r2 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.error (.fuel .activeGrant), conservative_fault_c3) ⦄ := by
  apply spec_mono (coordinator_fail_refines conservative_fault_r2 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.fail (absCoordinator conservative_fault_r2) (absJobRef rustJob)
      = (.error (.fuel .activeGrant), conservative_fault_c3) := by decide
  exact h.trans hs

def conservative_fault_r3 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat conservative_fault_c3.ledger.computation (by decide),
    Usize.ofNat conservative_fault_c3.ledger.cleanup (by decide),
    Usize.ofNat conservative_fault_c3.ledger.grant (by decide),
    conservative_fault_c3.ledger.active, conservative_fault_c3.ledger.cleaning⟩, rustPhase conservative_fault_c3.phase⟩
def conservative_fault_c4 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.settle conservative_fault_c3 jobRef 3).2
theorem conservative_fault_step3 : (Spec.Coordinator.settle conservative_fault_c3 jobRef 3).1 = .ok () := by decide
theorem conservative_fault_rust3 : vdiff_kernel.coordinator.settle conservative_fault_r3 rustJob 3#usize
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), conservative_fault_c4) ⦄ := by
  apply spec_mono (coordinator_settle_refines conservative_fault_r3 rustJob 3#usize (valid_small conservative_fault_r3 (by unfold Spec.Coordinator.Valid Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance absCoordinator absLedger; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.settle (absCoordinator conservative_fault_r3) (absJobRef rustJob) 3
      = (.ok (), conservative_fault_c4) := by decide
  exact h.trans hs

def conservative_fault_r4 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat conservative_fault_c4.ledger.computation (by decide),
    Usize.ofNat conservative_fault_c4.ledger.cleanup (by decide),
    Usize.ofNat conservative_fault_c4.ledger.grant (by decide),
    conservative_fault_c4.ledger.active, conservative_fault_c4.ledger.cleaning⟩, rustPhase conservative_fault_c4.phase⟩
def conservative_fault_c5 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.fail conservative_fault_c4 jobRef).2
theorem conservative_fault_step4 : (Spec.Coordinator.fail conservative_fault_c4 jobRef).1 = .ok () := by decide
theorem conservative_fault_rust4 : vdiff_kernel.coordinator.fail conservative_fault_r4 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), conservative_fault_c5) ⦄ := by
  apply spec_mono (coordinator_fail_refines conservative_fault_r4 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.fail (absCoordinator conservative_fault_r4) (absJobRef rustJob)
      = (.ok (), conservative_fault_c5) := by decide
  exact h.trans hs

def conservative_fault_r5 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat conservative_fault_c5.ledger.computation (by decide),
    Usize.ofNat conservative_fault_c5.ledger.cleanup (by decide),
    Usize.ofNat conservative_fault_c5.ledger.grant (by decide),
    conservative_fault_c5.ledger.active, conservative_fault_c5.ledger.cleaning⟩, rustPhase conservative_fault_c5.phase⟩
def conservative_fault_c6 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.startCleanup conservative_fault_c5 jobRef).2
theorem conservative_fault_step5 : (Spec.Coordinator.startCleanup conservative_fault_c5 jobRef).1 = .ok () := by decide
theorem conservative_fault_rust5 : vdiff_kernel.coordinator.start_cleanup conservative_fault_r5 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), conservative_fault_c6) ⦄ := by
  apply spec_mono (coordinator_start_cleanup_refines conservative_fault_r5 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.startCleanup (absCoordinator conservative_fault_r5) (absJobRef rustJob)
      = (.ok (), conservative_fault_c6) := by decide
  exact h.trans hs

def conservative_fault_r6 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat conservative_fault_c6.ledger.computation (by decide),
    Usize.ofNat conservative_fault_c6.ledger.cleanup (by decide),
    Usize.ofNat conservative_fault_c6.ledger.grant (by decide),
    conservative_fault_c6.ledger.active, conservative_fault_c6.ledger.cleaning⟩, rustPhase conservative_fault_c6.phase⟩
def conservative_fault_c7 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.finish conservative_fault_c6 jobRef).2
theorem conservative_fault_step6 : (Spec.Coordinator.finish conservative_fault_c6 jobRef).1 = .ok () := by decide
theorem conservative_fault_rust6 : vdiff_kernel.coordinator.finish conservative_fault_r6 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), conservative_fault_c7) ⦄ := by
  apply spec_mono (coordinator_finish_refines conservative_fault_r6 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.finish (absCoordinator conservative_fault_r6) (absJobRef rustJob)
      = (.ok (), conservative_fault_c7) := by decide
  exact h.trans hs

theorem conservative_fault_final : conservative_fault_c7 =
  ⟨jobRef, ⟨3, 2, 0, false, true⟩, Spec.Coordinator.Phase.done⟩ := by decide

def zero_grants_c0 : Spec.Coordinator.Coordinator :=
  ⟨jobRef, ⟨6, 2, 0, false, false⟩, Spec.Coordinator.Phase.preparing⟩
theorem zero_grants_spec_admit : Spec.Coordinator.admit jobRef 8 2 = .ok zero_grants_c0 := by decide
theorem zero_grants_rust_admit : vdiff_kernel.coordinator.admit rustJob 8#usize 2#usize
    ⦃ r => absCoordinatorResult absCoordinator r = .ok zero_grants_c0 ⦄ := by
  apply spec_mono (coordinator_admit_refines rustJob 8#usize 2#usize)
  intro r h
  exact h.trans (by decide)

def zero_grants_r0 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat zero_grants_c0.ledger.computation (by decide),
    Usize.ofNat zero_grants_c0.ledger.cleanup (by decide),
    Usize.ofNat zero_grants_c0.ledger.grant (by decide),
    zero_grants_c0.ledger.active, zero_grants_c0.ledger.cleaning⟩, rustPhase zero_grants_c0.phase⟩
def zero_grants_c1 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.reserve zero_grants_c0 jobRef 0 0).2
theorem zero_grants_step0 : (Spec.Coordinator.reserve zero_grants_c0 jobRef 0 0).1 = .error (.fuel .zeroMinimum) := by decide
theorem zero_grants_rust0 : vdiff_kernel.coordinator.reserve zero_grants_r0 rustJob 0#usize 0#usize
    ⦃ r t => (absCoordinatorResult (·.val) r, absCoordinator t) = (.error (.fuel .zeroMinimum), zero_grants_c1) ⦄ := by
  apply spec_mono (coordinator_reserve_refines zero_grants_r0 rustJob 0#usize 0#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.reserve (absCoordinator zero_grants_r0) (absJobRef rustJob) 0 0
      = (.error (.fuel .zeroMinimum), zero_grants_c1) := by decide
  exact h.trans hs

def zero_grants_r1 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat zero_grants_c1.ledger.computation (by decide),
    Usize.ofNat zero_grants_c1.ledger.cleanup (by decide),
    Usize.ofNat zero_grants_c1.ledger.grant (by decide),
    zero_grants_c1.ledger.active, zero_grants_c1.ledger.cleaning⟩, rustPhase zero_grants_c1.phase⟩
def zero_grants_c2 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.reserve zero_grants_c1 jobRef 0 1).2
theorem zero_grants_step1 : (Spec.Coordinator.reserve zero_grants_c1 jobRef 0 1).1 = .ok 0 := by decide
theorem zero_grants_rust1 : vdiff_kernel.coordinator.reserve zero_grants_r1 rustJob 0#usize 1#usize
    ⦃ r t => (absCoordinatorResult (·.val) r, absCoordinator t) = (.ok 0, zero_grants_c2) ⦄ := by
  apply spec_mono (coordinator_reserve_refines zero_grants_r1 rustJob 0#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.reserve (absCoordinator zero_grants_r1) (absJobRef rustJob) 0 1
      = (.ok 0, zero_grants_c2) := by decide
  exact h.trans hs

def zero_grants_r2 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat zero_grants_c2.ledger.computation (by decide),
    Usize.ofNat zero_grants_c2.ledger.cleanup (by decide),
    Usize.ofNat zero_grants_c2.ledger.grant (by decide),
    zero_grants_c2.ledger.active, zero_grants_c2.ledger.cleaning⟩, rustPhase zero_grants_c2.phase⟩
def zero_grants_c3 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.settle zero_grants_c2 jobRef 0).2
theorem zero_grants_step2 : (Spec.Coordinator.settle zero_grants_c2 jobRef 0).1 = .ok () := by decide
theorem zero_grants_rust2 : vdiff_kernel.coordinator.settle zero_grants_r2 rustJob 0#usize
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), zero_grants_c3) ⦄ := by
  apply spec_mono (coordinator_settle_refines zero_grants_r2 rustJob 0#usize (valid_small zero_grants_r2 (by unfold Spec.Coordinator.Valid Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance absCoordinator absLedger; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.settle (absCoordinator zero_grants_r2) (absJobRef rustJob) 0
      = (.ok (), zero_grants_c3) := by decide
  exact h.trans hs

def zero_grants_r3 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat zero_grants_c3.ledger.computation (by decide),
    Usize.ofNat zero_grants_c3.ledger.cleanup (by decide),
    Usize.ofNat zero_grants_c3.ledger.grant (by decide),
    zero_grants_c3.ledger.active, zero_grants_c3.ledger.cleaning⟩, rustPhase zero_grants_c3.phase⟩
def zero_grants_c4 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.reserve zero_grants_c3 jobRef 6 6).2
theorem zero_grants_step3 : (Spec.Coordinator.reserve zero_grants_c3 jobRef 6 6).1 = .ok 6 := by decide
theorem zero_grants_rust3 : vdiff_kernel.coordinator.reserve zero_grants_r3 rustJob 6#usize 6#usize
    ⦃ r t => (absCoordinatorResult (·.val) r, absCoordinator t) = (.ok 6, zero_grants_c4) ⦄ := by
  apply spec_mono (coordinator_reserve_refines zero_grants_r3 rustJob 6#usize 6#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.reserve (absCoordinator zero_grants_r3) (absJobRef rustJob) 6 6
      = (.ok 6, zero_grants_c4) := by decide
  exact h.trans hs

def zero_grants_r4 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat zero_grants_c4.ledger.computation (by decide),
    Usize.ofNat zero_grants_c4.ledger.cleanup (by decide),
    Usize.ofNat zero_grants_c4.ledger.grant (by decide),
    zero_grants_c4.ledger.active, zero_grants_c4.ledger.cleaning⟩, rustPhase zero_grants_c4.phase⟩
def zero_grants_c5 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.settle zero_grants_c4 jobRef 6).2
theorem zero_grants_step4 : (Spec.Coordinator.settle zero_grants_c4 jobRef 6).1 = .ok () := by decide
theorem zero_grants_rust4 : vdiff_kernel.coordinator.settle zero_grants_r4 rustJob 6#usize
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), zero_grants_c5) ⦄ := by
  apply spec_mono (coordinator_settle_refines zero_grants_r4 rustJob 6#usize (valid_small zero_grants_r4 (by unfold Spec.Coordinator.Valid Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance absCoordinator absLedger; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.settle (absCoordinator zero_grants_r4) (absJobRef rustJob) 6
      = (.ok (), zero_grants_c5) := by decide
  exact h.trans hs

def zero_grants_r5 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat zero_grants_c5.ledger.computation (by decide),
    Usize.ofNat zero_grants_c5.ledger.cleanup (by decide),
    Usize.ofNat zero_grants_c5.ledger.grant (by decide),
    zero_grants_c5.ledger.active, zero_grants_c5.ledger.cleaning⟩, rustPhase zero_grants_c5.phase⟩
def zero_grants_c6 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.reserve zero_grants_c5 jobRef 1 1).2
theorem zero_grants_step5 : (Spec.Coordinator.reserve zero_grants_c5 jobRef 1 1).1 = .error (.fuel .exhausted) := by decide
theorem zero_grants_rust5 : vdiff_kernel.coordinator.reserve zero_grants_r5 rustJob 1#usize 1#usize
    ⦃ r t => (absCoordinatorResult (·.val) r, absCoordinator t) = (.error (.fuel .exhausted), zero_grants_c6) ⦄ := by
  apply spec_mono (coordinator_reserve_refines zero_grants_r5 rustJob 1#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.reserve (absCoordinator zero_grants_r5) (absJobRef rustJob) 1 1
      = (.error (.fuel .exhausted), zero_grants_c6) := by decide
  exact h.trans hs

theorem zero_grants_final : zero_grants_c6 =
  ⟨jobRef, ⟨0, 2, 0, false, false⟩, Spec.Coordinator.Phase.preparing⟩ := by decide

def settle_overreport_c0 : Spec.Coordinator.Coordinator :=
  ⟨jobRef, ⟨6, 2, 0, false, false⟩, Spec.Coordinator.Phase.preparing⟩
theorem settle_overreport_spec_admit : Spec.Coordinator.admit jobRef 8 2 = .ok settle_overreport_c0 := by decide
theorem settle_overreport_rust_admit : vdiff_kernel.coordinator.admit rustJob 8#usize 2#usize
    ⦃ r => absCoordinatorResult absCoordinator r = .ok settle_overreport_c0 ⦄ := by
  apply spec_mono (coordinator_admit_refines rustJob 8#usize 2#usize)
  intro r h
  exact h.trans (by decide)

def settle_overreport_r0 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat settle_overreport_c0.ledger.computation (by decide),
    Usize.ofNat settle_overreport_c0.ledger.cleanup (by decide),
    Usize.ofNat settle_overreport_c0.ledger.grant (by decide),
    settle_overreport_c0.ledger.active, settle_overreport_c0.ledger.cleaning⟩, rustPhase settle_overreport_c0.phase⟩
def settle_overreport_c1 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.reserve settle_overreport_c0 jobRef 2 2).2
theorem settle_overreport_step0 : (Spec.Coordinator.reserve settle_overreport_c0 jobRef 2 2).1 = .ok 2 := by decide
theorem settle_overreport_rust0 : vdiff_kernel.coordinator.reserve settle_overreport_r0 rustJob 2#usize 2#usize
    ⦃ r t => (absCoordinatorResult (·.val) r, absCoordinator t) = (.ok 2, settle_overreport_c1) ⦄ := by
  apply spec_mono (coordinator_reserve_refines settle_overreport_r0 rustJob 2#usize 2#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.reserve (absCoordinator settle_overreport_r0) (absJobRef rustJob) 2 2
      = (.ok 2, settle_overreport_c1) := by decide
  exact h.trans hs

def settle_overreport_r1 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat settle_overreport_c1.ledger.computation (by decide),
    Usize.ofNat settle_overreport_c1.ledger.cleanup (by decide),
    Usize.ofNat settle_overreport_c1.ledger.grant (by decide),
    settle_overreport_c1.ledger.active, settle_overreport_c1.ledger.cleaning⟩, rustPhase settle_overreport_c1.phase⟩
def settle_overreport_c2 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.settle settle_overreport_c1 jobRef 3).2
theorem settle_overreport_step1 : (Spec.Coordinator.settle settle_overreport_c1 jobRef 3).1 = .error (.fuel .overreported) := by decide
theorem settle_overreport_rust1 : vdiff_kernel.coordinator.settle settle_overreport_r1 rustJob 3#usize
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.error (.fuel .overreported), settle_overreport_c2) ⦄ := by
  apply spec_mono (coordinator_settle_refines settle_overreport_r1 rustJob 3#usize (valid_small settle_overreport_r1 (by unfold Spec.Coordinator.Valid Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance absCoordinator absLedger; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.settle (absCoordinator settle_overreport_r1) (absJobRef rustJob) 3
      = (.error (.fuel .overreported), settle_overreport_c2) := by decide
  exact h.trans hs

def settle_overreport_r2 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat settle_overreport_c2.ledger.computation (by decide),
    Usize.ofNat settle_overreport_c2.ledger.cleanup (by decide),
    Usize.ofNat settle_overreport_c2.ledger.grant (by decide),
    settle_overreport_c2.ledger.active, settle_overreport_c2.ledger.cleaning⟩, rustPhase settle_overreport_c2.phase⟩
def settle_overreport_c3 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.settle settle_overreport_c2 jobRef 2).2
theorem settle_overreport_step2 : (Spec.Coordinator.settle settle_overreport_c2 jobRef 2).1 = .ok () := by decide
theorem settle_overreport_rust2 : vdiff_kernel.coordinator.settle settle_overreport_r2 rustJob 2#usize
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), settle_overreport_c3) ⦄ := by
  apply spec_mono (coordinator_settle_refines settle_overreport_r2 rustJob 2#usize (valid_small settle_overreport_r2 (by unfold Spec.Coordinator.Valid Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance absCoordinator absLedger; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.settle (absCoordinator settle_overreport_r2) (absJobRef rustJob) 2
      = (.ok (), settle_overreport_c3) := by decide
  exact h.trans hs

theorem settle_overreport_final : settle_overreport_c3 =
  ⟨jobRef, ⟨4, 2, 0, false, false⟩, Spec.Coordinator.Phase.preparing⟩ := by decide

def grant_blocks_cleanup_c0 : Spec.Coordinator.Coordinator :=
  ⟨jobRef, ⟨6, 2, 0, false, false⟩, Spec.Coordinator.Phase.preparing⟩
theorem grant_blocks_cleanup_spec_admit : Spec.Coordinator.admit jobRef 8 2 = .ok grant_blocks_cleanup_c0 := by decide
theorem grant_blocks_cleanup_rust_admit : vdiff_kernel.coordinator.admit rustJob 8#usize 2#usize
    ⦃ r => absCoordinatorResult absCoordinator r = .ok grant_blocks_cleanup_c0 ⦄ := by
  apply spec_mono (coordinator_admit_refines rustJob 8#usize 2#usize)
  intro r h
  exact h.trans (by decide)

def grant_blocks_cleanup_r0 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat grant_blocks_cleanup_c0.ledger.computation (by decide),
    Usize.ofNat grant_blocks_cleanup_c0.ledger.cleanup (by decide),
    Usize.ofNat grant_blocks_cleanup_c0.ledger.grant (by decide),
    grant_blocks_cleanup_c0.ledger.active, grant_blocks_cleanup_c0.ledger.cleaning⟩, rustPhase grant_blocks_cleanup_c0.phase⟩
def grant_blocks_cleanup_c1 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.reserve grant_blocks_cleanup_c0 jobRef 1 1).2
theorem grant_blocks_cleanup_step0 : (Spec.Coordinator.reserve grant_blocks_cleanup_c0 jobRef 1 1).1 = .ok 1 := by decide
theorem grant_blocks_cleanup_rust0 : vdiff_kernel.coordinator.reserve grant_blocks_cleanup_r0 rustJob 1#usize 1#usize
    ⦃ r t => (absCoordinatorResult (·.val) r, absCoordinator t) = (.ok 1, grant_blocks_cleanup_c1) ⦄ := by
  apply spec_mono (coordinator_reserve_refines grant_blocks_cleanup_r0 rustJob 1#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.reserve (absCoordinator grant_blocks_cleanup_r0) (absJobRef rustJob) 1 1
      = (.ok 1, grant_blocks_cleanup_c1) := by decide
  exact h.trans hs

def grant_blocks_cleanup_r1 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat grant_blocks_cleanup_c1.ledger.computation (by decide),
    Usize.ofNat grant_blocks_cleanup_c1.ledger.cleanup (by decide),
    Usize.ofNat grant_blocks_cleanup_c1.ledger.grant (by decide),
    grant_blocks_cleanup_c1.ledger.active, grant_blocks_cleanup_c1.ledger.cleaning⟩, rustPhase grant_blocks_cleanup_c1.phase⟩
def grant_blocks_cleanup_c2 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.startCleanup grant_blocks_cleanup_c1 jobRef).2
theorem grant_blocks_cleanup_step1 : (Spec.Coordinator.startCleanup grant_blocks_cleanup_c1 jobRef).1 = .error (.fuel .activeGrant) := by decide
theorem grant_blocks_cleanup_rust1 : vdiff_kernel.coordinator.start_cleanup grant_blocks_cleanup_r1 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.error (.fuel .activeGrant), grant_blocks_cleanup_c2) ⦄ := by
  apply spec_mono (coordinator_start_cleanup_refines grant_blocks_cleanup_r1 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.startCleanup (absCoordinator grant_blocks_cleanup_r1) (absJobRef rustJob)
      = (.error (.fuel .activeGrant), grant_blocks_cleanup_c2) := by decide
  exact h.trans hs

def grant_blocks_cleanup_r2 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat grant_blocks_cleanup_c2.ledger.computation (by decide),
    Usize.ofNat grant_blocks_cleanup_c2.ledger.cleanup (by decide),
    Usize.ofNat grant_blocks_cleanup_c2.ledger.grant (by decide),
    grant_blocks_cleanup_c2.ledger.active, grant_blocks_cleanup_c2.ledger.cleaning⟩, rustPhase grant_blocks_cleanup_c2.phase⟩
def grant_blocks_cleanup_c3 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.settle grant_blocks_cleanup_c2 jobRef 1).2
theorem grant_blocks_cleanup_step2 : (Spec.Coordinator.settle grant_blocks_cleanup_c2 jobRef 1).1 = .ok () := by decide
theorem grant_blocks_cleanup_rust2 : vdiff_kernel.coordinator.settle grant_blocks_cleanup_r2 rustJob 1#usize
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), grant_blocks_cleanup_c3) ⦄ := by
  apply spec_mono (coordinator_settle_refines grant_blocks_cleanup_r2 rustJob 1#usize (valid_small grant_blocks_cleanup_r2 (by unfold Spec.Coordinator.Valid Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance absCoordinator absLedger; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.settle (absCoordinator grant_blocks_cleanup_r2) (absJobRef rustJob) 1
      = (.ok (), grant_blocks_cleanup_c3) := by decide
  exact h.trans hs

def grant_blocks_cleanup_r3 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat grant_blocks_cleanup_c3.ledger.computation (by decide),
    Usize.ofNat grant_blocks_cleanup_c3.ledger.cleanup (by decide),
    Usize.ofNat grant_blocks_cleanup_c3.ledger.grant (by decide),
    grant_blocks_cleanup_c3.ledger.active, grant_blocks_cleanup_c3.ledger.cleaning⟩, rustPhase grant_blocks_cleanup_c3.phase⟩
def grant_blocks_cleanup_c4 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.startCleanup grant_blocks_cleanup_c3 jobRef).2
theorem grant_blocks_cleanup_step3 : (Spec.Coordinator.startCleanup grant_blocks_cleanup_c3 jobRef).1 = .ok () := by decide
theorem grant_blocks_cleanup_rust3 : vdiff_kernel.coordinator.start_cleanup grant_blocks_cleanup_r3 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), grant_blocks_cleanup_c4) ⦄ := by
  apply spec_mono (coordinator_start_cleanup_refines grant_blocks_cleanup_r3 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.startCleanup (absCoordinator grant_blocks_cleanup_r3) (absJobRef rustJob)
      = (.ok (), grant_blocks_cleanup_c4) := by decide
  exact h.trans hs

def grant_blocks_cleanup_r4 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat grant_blocks_cleanup_c4.ledger.computation (by decide),
    Usize.ofNat grant_blocks_cleanup_c4.ledger.cleanup (by decide),
    Usize.ofNat grant_blocks_cleanup_c4.ledger.grant (by decide),
    grant_blocks_cleanup_c4.ledger.active, grant_blocks_cleanup_c4.ledger.cleaning⟩, rustPhase grant_blocks_cleanup_c4.phase⟩
def grant_blocks_cleanup_c5 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.finish grant_blocks_cleanup_c4 jobRef).2
theorem grant_blocks_cleanup_step4 : (Spec.Coordinator.finish grant_blocks_cleanup_c4 jobRef).1 = .ok () := by decide
theorem grant_blocks_cleanup_rust4 : vdiff_kernel.coordinator.finish grant_blocks_cleanup_r4 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), grant_blocks_cleanup_c5) ⦄ := by
  apply spec_mono (coordinator_finish_refines grant_blocks_cleanup_r4 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.finish (absCoordinator grant_blocks_cleanup_r4) (absJobRef rustJob)
      = (.ok (), grant_blocks_cleanup_c5) := by decide
  exact h.trans hs

theorem grant_blocks_cleanup_final : grant_blocks_cleanup_c5 =
  ⟨jobRef, ⟨5, 2, 0, false, true⟩, Spec.Coordinator.Phase.done⟩ := by decide

def repeated_terminal_c0 : Spec.Coordinator.Coordinator :=
  ⟨jobRef, ⟨6, 2, 0, false, false⟩, Spec.Coordinator.Phase.preparing⟩
theorem repeated_terminal_spec_admit : Spec.Coordinator.admit jobRef 8 2 = .ok repeated_terminal_c0 := by decide
theorem repeated_terminal_rust_admit : vdiff_kernel.coordinator.admit rustJob 8#usize 2#usize
    ⦃ r => absCoordinatorResult absCoordinator r = .ok repeated_terminal_c0 ⦄ := by
  apply spec_mono (coordinator_admit_refines rustJob 8#usize 2#usize)
  intro r h
  exact h.trans (by decide)

def repeated_terminal_r0 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat repeated_terminal_c0.ledger.computation (by decide),
    Usize.ofNat repeated_terminal_c0.ledger.cleanup (by decide),
    Usize.ofNat repeated_terminal_c0.ledger.grant (by decide),
    repeated_terminal_c0.ledger.active, repeated_terminal_c0.ledger.cleaning⟩, rustPhase repeated_terminal_c0.phase⟩
def repeated_terminal_c1 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.startCleanup repeated_terminal_c0 jobRef).2
theorem repeated_terminal_step0 : (Spec.Coordinator.startCleanup repeated_terminal_c0 jobRef).1 = .ok () := by decide
theorem repeated_terminal_rust0 : vdiff_kernel.coordinator.start_cleanup repeated_terminal_r0 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), repeated_terminal_c1) ⦄ := by
  apply spec_mono (coordinator_start_cleanup_refines repeated_terminal_r0 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.startCleanup (absCoordinator repeated_terminal_r0) (absJobRef rustJob)
      = (.ok (), repeated_terminal_c1) := by decide
  exact h.trans hs

def repeated_terminal_r1 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat repeated_terminal_c1.ledger.computation (by decide),
    Usize.ofNat repeated_terminal_c1.ledger.cleanup (by decide),
    Usize.ofNat repeated_terminal_c1.ledger.grant (by decide),
    repeated_terminal_c1.ledger.active, repeated_terminal_c1.ledger.cleaning⟩, rustPhase repeated_terminal_c1.phase⟩
def repeated_terminal_c2 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.finish repeated_terminal_c1 jobRef).2
theorem repeated_terminal_step1 : (Spec.Coordinator.finish repeated_terminal_c1 jobRef).1 = .ok () := by decide
theorem repeated_terminal_rust1 : vdiff_kernel.coordinator.finish repeated_terminal_r1 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), repeated_terminal_c2) ⦄ := by
  apply spec_mono (coordinator_finish_refines repeated_terminal_r1 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.finish (absCoordinator repeated_terminal_r1) (absJobRef rustJob)
      = (.ok (), repeated_terminal_c2) := by decide
  exact h.trans hs

def repeated_terminal_r2 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat repeated_terminal_c2.ledger.computation (by decide),
    Usize.ofNat repeated_terminal_c2.ledger.cleanup (by decide),
    Usize.ofNat repeated_terminal_c2.ledger.grant (by decide),
    repeated_terminal_c2.ledger.active, repeated_terminal_c2.ledger.cleaning⟩, rustPhase repeated_terminal_c2.phase⟩
def repeated_terminal_c3 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.finish repeated_terminal_c2 jobRef).2
theorem repeated_terminal_step2 : (Spec.Coordinator.finish repeated_terminal_c2 jobRef).1 = .error .phase := by decide
theorem repeated_terminal_rust2 : vdiff_kernel.coordinator.finish repeated_terminal_r2 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.error .phase, repeated_terminal_c3) ⦄ := by
  apply spec_mono (coordinator_finish_refines repeated_terminal_r2 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.finish (absCoordinator repeated_terminal_r2) (absJobRef rustJob)
      = (.error .phase, repeated_terminal_c3) := by decide
  exact h.trans hs

def repeated_terminal_r3 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat repeated_terminal_c3.ledger.computation (by decide),
    Usize.ofNat repeated_terminal_c3.ledger.cleanup (by decide),
    Usize.ofNat repeated_terminal_c3.ledger.grant (by decide),
    repeated_terminal_c3.ledger.active, repeated_terminal_c3.ledger.cleaning⟩, rustPhase repeated_terminal_c3.phase⟩
def repeated_terminal_c4 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.startCleanup repeated_terminal_c3 jobRef).2
theorem repeated_terminal_step3 : (Spec.Coordinator.startCleanup repeated_terminal_c3 jobRef).1 = .error .terminal := by decide
theorem repeated_terminal_rust3 : vdiff_kernel.coordinator.start_cleanup repeated_terminal_r3 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.error .terminal, repeated_terminal_c4) ⦄ := by
  apply spec_mono (coordinator_start_cleanup_refines repeated_terminal_r3 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.startCleanup (absCoordinator repeated_terminal_r3) (absJobRef rustJob)
      = (.error .terminal, repeated_terminal_c4) := by decide
  exact h.trans hs

def repeated_terminal_r4 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat repeated_terminal_c4.ledger.computation (by decide),
    Usize.ofNat repeated_terminal_c4.ledger.cleanup (by decide),
    Usize.ofNat repeated_terminal_c4.ledger.grant (by decide),
    repeated_terminal_c4.ledger.active, repeated_terminal_c4.ledger.cleaning⟩, rustPhase repeated_terminal_c4.phase⟩
def repeated_terminal_c5 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.reserve repeated_terminal_c4 jobRef 1 1).2
theorem repeated_terminal_step4 : (Spec.Coordinator.reserve repeated_terminal_c4 jobRef 1 1).1 = .error .terminal := by decide
theorem repeated_terminal_rust4 : vdiff_kernel.coordinator.reserve repeated_terminal_r4 rustJob 1#usize 1#usize
    ⦃ r t => (absCoordinatorResult (·.val) r, absCoordinator t) = (.error .terminal, repeated_terminal_c5) ⦄ := by
  apply spec_mono (coordinator_reserve_refines repeated_terminal_r4 rustJob 1#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.reserve (absCoordinator repeated_terminal_r4) (absJobRef rustJob) 1 1
      = (.error .terminal, repeated_terminal_c5) := by decide
  exact h.trans hs

def repeated_terminal_r5 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat repeated_terminal_c5.ledger.computation (by decide),
    Usize.ofNat repeated_terminal_c5.ledger.cleanup (by decide),
    Usize.ofNat repeated_terminal_c5.ledger.grant (by decide),
    repeated_terminal_c5.ledger.active, repeated_terminal_c5.ledger.cleaning⟩, rustPhase repeated_terminal_c5.phase⟩
def repeated_terminal_c6 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.settle repeated_terminal_c5 jobRef 0).2
theorem repeated_terminal_step5 : (Spec.Coordinator.settle repeated_terminal_c5 jobRef 0).1 = .error (.fuel .noGrant) := by decide
theorem repeated_terminal_rust5 : vdiff_kernel.coordinator.settle repeated_terminal_r5 rustJob 0#usize
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.error (.fuel .noGrant), repeated_terminal_c6) ⦄ := by
  apply spec_mono (coordinator_settle_refines repeated_terminal_r5 rustJob 0#usize (valid_small repeated_terminal_r5 (by unfold Spec.Coordinator.Valid Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance absCoordinator absLedger; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.settle (absCoordinator repeated_terminal_r5) (absJobRef rustJob) 0
      = (.error (.fuel .noGrant), repeated_terminal_c6) := by decide
  exact h.trans hs

def repeated_terminal_r6 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat repeated_terminal_c6.ledger.computation (by decide),
    Usize.ofNat repeated_terminal_c6.ledger.cleanup (by decide),
    Usize.ofNat repeated_terminal_c6.ledger.grant (by decide),
    repeated_terminal_c6.ledger.active, repeated_terminal_c6.ledger.cleaning⟩, rustPhase repeated_terminal_c6.phase⟩
def repeated_terminal_c7 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.enterDiffing repeated_terminal_c6 jobRef).2
theorem repeated_terminal_step6 : (Spec.Coordinator.enterDiffing repeated_terminal_c6 jobRef).1 = .error .phase := by decide
theorem repeated_terminal_rust6 : vdiff_kernel.coordinator.enter_diffing repeated_terminal_r6 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.error .phase, repeated_terminal_c7) ⦄ := by
  apply spec_mono (coordinator_enter_diffing_refines repeated_terminal_r6 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.enterDiffing (absCoordinator repeated_terminal_r6) (absJobRef rustJob)
      = (.error .phase, repeated_terminal_c7) := by decide
  exact h.trans hs

def repeated_terminal_r7 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat repeated_terminal_c7.ledger.computation (by decide),
    Usize.ofNat repeated_terminal_c7.ledger.cleanup (by decide),
    Usize.ofNat repeated_terminal_c7.ledger.grant (by decide),
    repeated_terminal_c7.ledger.active, repeated_terminal_c7.ledger.cleaning⟩, rustPhase repeated_terminal_c7.phase⟩
def repeated_terminal_c8 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.fail repeated_terminal_c7 jobRef).2
theorem repeated_terminal_step7 : (Spec.Coordinator.fail repeated_terminal_c7 jobRef).1 = .error .phase := by decide
theorem repeated_terminal_rust7 : vdiff_kernel.coordinator.fail repeated_terminal_r7 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.error .phase, repeated_terminal_c8) ⦄ := by
  apply spec_mono (coordinator_fail_refines repeated_terminal_r7 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.fail (absCoordinator repeated_terminal_r7) (absJobRef rustJob)
      = (.error .phase, repeated_terminal_c8) := by decide
  exact h.trans hs

theorem repeated_terminal_final : repeated_terminal_c8 =
  ⟨jobRef, ⟨6, 2, 0, false, true⟩, Spec.Coordinator.Phase.done⟩ := by decide

def fail_then_terminal_c0 : Spec.Coordinator.Coordinator :=
  ⟨jobRef, ⟨6, 2, 0, false, false⟩, Spec.Coordinator.Phase.preparing⟩
theorem fail_then_terminal_spec_admit : Spec.Coordinator.admit jobRef 8 2 = .ok fail_then_terminal_c0 := by decide
theorem fail_then_terminal_rust_admit : vdiff_kernel.coordinator.admit rustJob 8#usize 2#usize
    ⦃ r => absCoordinatorResult absCoordinator r = .ok fail_then_terminal_c0 ⦄ := by
  apply spec_mono (coordinator_admit_refines rustJob 8#usize 2#usize)
  intro r h
  exact h.trans (by decide)

def fail_then_terminal_r0 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat fail_then_terminal_c0.ledger.computation (by decide),
    Usize.ofNat fail_then_terminal_c0.ledger.cleanup (by decide),
    Usize.ofNat fail_then_terminal_c0.ledger.grant (by decide),
    fail_then_terminal_c0.ledger.active, fail_then_terminal_c0.ledger.cleaning⟩, rustPhase fail_then_terminal_c0.phase⟩
def fail_then_terminal_c1 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.fail fail_then_terminal_c0 jobRef).2
theorem fail_then_terminal_step0 : (Spec.Coordinator.fail fail_then_terminal_c0 jobRef).1 = .ok () := by decide
theorem fail_then_terminal_rust0 : vdiff_kernel.coordinator.fail fail_then_terminal_r0 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), fail_then_terminal_c1) ⦄ := by
  apply spec_mono (coordinator_fail_refines fail_then_terminal_r0 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.fail (absCoordinator fail_then_terminal_r0) (absJobRef rustJob)
      = (.ok (), fail_then_terminal_c1) := by decide
  exact h.trans hs

def fail_then_terminal_r1 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat fail_then_terminal_c1.ledger.computation (by decide),
    Usize.ofNat fail_then_terminal_c1.ledger.cleanup (by decide),
    Usize.ofNat fail_then_terminal_c1.ledger.grant (by decide),
    fail_then_terminal_c1.ledger.active, fail_then_terminal_c1.ledger.cleaning⟩, rustPhase fail_then_terminal_c1.phase⟩
def fail_then_terminal_c2 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.fail fail_then_terminal_c1 jobRef).2
theorem fail_then_terminal_step1 : (Spec.Coordinator.fail fail_then_terminal_c1 jobRef).1 = .ok () := by decide
theorem fail_then_terminal_rust1 : vdiff_kernel.coordinator.fail fail_then_terminal_r1 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), fail_then_terminal_c2) ⦄ := by
  apply spec_mono (coordinator_fail_refines fail_then_terminal_r1 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.fail (absCoordinator fail_then_terminal_r1) (absJobRef rustJob)
      = (.ok (), fail_then_terminal_c2) := by decide
  exact h.trans hs

def fail_then_terminal_r2 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat fail_then_terminal_c2.ledger.computation (by decide),
    Usize.ofNat fail_then_terminal_c2.ledger.cleanup (by decide),
    Usize.ofNat fail_then_terminal_c2.ledger.grant (by decide),
    fail_then_terminal_c2.ledger.active, fail_then_terminal_c2.ledger.cleaning⟩, rustPhase fail_then_terminal_c2.phase⟩
def fail_then_terminal_c3 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.reserve fail_then_terminal_c2 jobRef 1 1).2
theorem fail_then_terminal_step2 : (Spec.Coordinator.reserve fail_then_terminal_c2 jobRef 1 1).1 = .error .terminal := by decide
theorem fail_then_terminal_rust2 : vdiff_kernel.coordinator.reserve fail_then_terminal_r2 rustJob 1#usize 1#usize
    ⦃ r t => (absCoordinatorResult (·.val) r, absCoordinator t) = (.error .terminal, fail_then_terminal_c3) ⦄ := by
  apply spec_mono (coordinator_reserve_refines fail_then_terminal_r2 rustJob 1#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.reserve (absCoordinator fail_then_terminal_r2) (absJobRef rustJob) 1 1
      = (.error .terminal, fail_then_terminal_c3) := by decide
  exact h.trans hs

def fail_then_terminal_r3 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat fail_then_terminal_c3.ledger.computation (by decide),
    Usize.ofNat fail_then_terminal_c3.ledger.cleanup (by decide),
    Usize.ofNat fail_then_terminal_c3.ledger.grant (by decide),
    fail_then_terminal_c3.ledger.active, fail_then_terminal_c3.ledger.cleaning⟩, rustPhase fail_then_terminal_c3.phase⟩
def fail_then_terminal_c4 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.startCleanup fail_then_terminal_c3 jobRef).2
theorem fail_then_terminal_step3 : (Spec.Coordinator.startCleanup fail_then_terminal_c3 jobRef).1 = .ok () := by decide
theorem fail_then_terminal_rust3 : vdiff_kernel.coordinator.start_cleanup fail_then_terminal_r3 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), fail_then_terminal_c4) ⦄ := by
  apply spec_mono (coordinator_start_cleanup_refines fail_then_terminal_r3 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.startCleanup (absCoordinator fail_then_terminal_r3) (absJobRef rustJob)
      = (.ok (), fail_then_terminal_c4) := by decide
  exact h.trans hs

def fail_then_terminal_r4 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat fail_then_terminal_c4.ledger.computation (by decide),
    Usize.ofNat fail_then_terminal_c4.ledger.cleanup (by decide),
    Usize.ofNat fail_then_terminal_c4.ledger.grant (by decide),
    fail_then_terminal_c4.ledger.active, fail_then_terminal_c4.ledger.cleaning⟩, rustPhase fail_then_terminal_c4.phase⟩
def fail_then_terminal_c5 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.finish fail_then_terminal_c4 jobRef).2
theorem fail_then_terminal_step4 : (Spec.Coordinator.finish fail_then_terminal_c4 jobRef).1 = .ok () := by decide
theorem fail_then_terminal_rust4 : vdiff_kernel.coordinator.finish fail_then_terminal_r4 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), fail_then_terminal_c5) ⦄ := by
  apply spec_mono (coordinator_finish_refines fail_then_terminal_r4 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.finish (absCoordinator fail_then_terminal_r4) (absJobRef rustJob)
      = (.ok (), fail_then_terminal_c5) := by decide
  exact h.trans hs

def fail_then_terminal_r5 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat fail_then_terminal_c5.ledger.computation (by decide),
    Usize.ofNat fail_then_terminal_c5.ledger.cleanup (by decide),
    Usize.ofNat fail_then_terminal_c5.ledger.grant (by decide),
    fail_then_terminal_c5.ledger.active, fail_then_terminal_c5.ledger.cleaning⟩, rustPhase fail_then_terminal_c5.phase⟩
def fail_then_terminal_c6 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.enterDiffing fail_then_terminal_c5 jobRef).2
theorem fail_then_terminal_step5 : (Spec.Coordinator.enterDiffing fail_then_terminal_c5 jobRef).1 = .error .phase := by decide
theorem fail_then_terminal_rust5 : vdiff_kernel.coordinator.enter_diffing fail_then_terminal_r5 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.error .phase, fail_then_terminal_c6) ⦄ := by
  apply spec_mono (coordinator_enter_diffing_refines fail_then_terminal_r5 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.enterDiffing (absCoordinator fail_then_terminal_r5) (absJobRef rustJob)
      = (.error .phase, fail_then_terminal_c6) := by decide
  exact h.trans hs

theorem fail_then_terminal_final : fail_then_terminal_c6 =
  ⟨jobRef, ⟨6, 2, 0, false, true⟩, Spec.Coordinator.Phase.done⟩ := by decide

def long_cycle_c0 : Spec.Coordinator.Coordinator :=
  ⟨jobRef, ⟨6, 2, 0, false, false⟩, Spec.Coordinator.Phase.preparing⟩
theorem long_cycle_spec_admit : Spec.Coordinator.admit jobRef 8 2 = .ok long_cycle_c0 := by decide
theorem long_cycle_rust_admit : vdiff_kernel.coordinator.admit rustJob 8#usize 2#usize
    ⦃ r => absCoordinatorResult absCoordinator r = .ok long_cycle_c0 ⦄ := by
  apply spec_mono (coordinator_admit_refines rustJob 8#usize 2#usize)
  intro r h
  exact h.trans (by decide)

def long_cycle_r0 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat long_cycle_c0.ledger.computation (by decide),
    Usize.ofNat long_cycle_c0.ledger.cleanup (by decide),
    Usize.ofNat long_cycle_c0.ledger.grant (by decide),
    long_cycle_c0.ledger.active, long_cycle_c0.ledger.cleaning⟩, rustPhase long_cycle_c0.phase⟩
def long_cycle_c1 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.enterDiffing long_cycle_c0 jobRef).2
theorem long_cycle_step0 : (Spec.Coordinator.enterDiffing long_cycle_c0 jobRef).1 = .ok () := by decide
theorem long_cycle_rust0 : vdiff_kernel.coordinator.enter_diffing long_cycle_r0 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), long_cycle_c1) ⦄ := by
  apply spec_mono (coordinator_enter_diffing_refines long_cycle_r0 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.enterDiffing (absCoordinator long_cycle_r0) (absJobRef rustJob)
      = (.ok (), long_cycle_c1) := by decide
  exact h.trans hs

def long_cycle_r1 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat long_cycle_c1.ledger.computation (by decide),
    Usize.ofNat long_cycle_c1.ledger.cleanup (by decide),
    Usize.ofNat long_cycle_c1.ledger.grant (by decide),
    long_cycle_c1.ledger.active, long_cycle_c1.ledger.cleaning⟩, rustPhase long_cycle_c1.phase⟩
def long_cycle_c2 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.reserve long_cycle_c1 jobRef 2 1).2
theorem long_cycle_step1 : (Spec.Coordinator.reserve long_cycle_c1 jobRef 2 1).1 = .ok 2 := by decide
theorem long_cycle_rust1 : vdiff_kernel.coordinator.reserve long_cycle_r1 rustJob 2#usize 1#usize
    ⦃ r t => (absCoordinatorResult (·.val) r, absCoordinator t) = (.ok 2, long_cycle_c2) ⦄ := by
  apply spec_mono (coordinator_reserve_refines long_cycle_r1 rustJob 2#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.reserve (absCoordinator long_cycle_r1) (absJobRef rustJob) 2 1
      = (.ok 2, long_cycle_c2) := by decide
  exact h.trans hs

def long_cycle_r2 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat long_cycle_c2.ledger.computation (by decide),
    Usize.ofNat long_cycle_c2.ledger.cleanup (by decide),
    Usize.ofNat long_cycle_c2.ledger.grant (by decide),
    long_cycle_c2.ledger.active, long_cycle_c2.ledger.cleaning⟩, rustPhase long_cycle_c2.phase⟩
def long_cycle_c3 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.settle long_cycle_c2 jobRef 2).2
theorem long_cycle_step2 : (Spec.Coordinator.settle long_cycle_c2 jobRef 2).1 = .ok () := by decide
theorem long_cycle_rust2 : vdiff_kernel.coordinator.settle long_cycle_r2 rustJob 2#usize
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), long_cycle_c3) ⦄ := by
  apply spec_mono (coordinator_settle_refines long_cycle_r2 rustJob 2#usize (valid_small long_cycle_r2 (by unfold Spec.Coordinator.Valid Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance absCoordinator absLedger; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.settle (absCoordinator long_cycle_r2) (absJobRef rustJob) 2
      = (.ok (), long_cycle_c3) := by decide
  exact h.trans hs

def long_cycle_r3 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat long_cycle_c3.ledger.computation (by decide),
    Usize.ofNat long_cycle_c3.ledger.cleanup (by decide),
    Usize.ofNat long_cycle_c3.ledger.grant (by decide),
    long_cycle_c3.ledger.active, long_cycle_c3.ledger.cleaning⟩, rustPhase long_cycle_c3.phase⟩
def long_cycle_c4 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.enterChecking long_cycle_c3 jobRef).2
theorem long_cycle_step3 : (Spec.Coordinator.enterChecking long_cycle_c3 jobRef).1 = .ok () := by decide
theorem long_cycle_rust3 : vdiff_kernel.coordinator.enter_checking long_cycle_r3 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), long_cycle_c4) ⦄ := by
  apply spec_mono (coordinator_enter_checking_refines long_cycle_r3 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.enterChecking (absCoordinator long_cycle_r3) (absJobRef rustJob)
      = (.ok (), long_cycle_c4) := by decide
  exact h.trans hs

def long_cycle_r4 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat long_cycle_c4.ledger.computation (by decide),
    Usize.ofNat long_cycle_c4.ledger.cleanup (by decide),
    Usize.ofNat long_cycle_c4.ledger.grant (by decide),
    long_cycle_c4.ledger.active, long_cycle_c4.ledger.cleaning⟩, rustPhase long_cycle_c4.phase⟩
def long_cycle_c5 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.reserve long_cycle_c4 jobRef 3 3).2
theorem long_cycle_step4 : (Spec.Coordinator.reserve long_cycle_c4 jobRef 3 3).1 = .ok 3 := by decide
theorem long_cycle_rust4 : vdiff_kernel.coordinator.reserve long_cycle_r4 rustJob 3#usize 3#usize
    ⦃ r t => (absCoordinatorResult (·.val) r, absCoordinator t) = (.ok 3, long_cycle_c5) ⦄ := by
  apply spec_mono (coordinator_reserve_refines long_cycle_r4 rustJob 3#usize 3#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.reserve (absCoordinator long_cycle_r4) (absJobRef rustJob) 3 3
      = (.ok 3, long_cycle_c5) := by decide
  exact h.trans hs

def long_cycle_r5 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat long_cycle_c5.ledger.computation (by decide),
    Usize.ofNat long_cycle_c5.ledger.cleanup (by decide),
    Usize.ofNat long_cycle_c5.ledger.grant (by decide),
    long_cycle_c5.ledger.active, long_cycle_c5.ledger.cleaning⟩, rustPhase long_cycle_c5.phase⟩
def long_cycle_c6 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.settle long_cycle_c5 jobRef 1).2
theorem long_cycle_step5 : (Spec.Coordinator.settle long_cycle_c5 jobRef 1).1 = .ok () := by decide
theorem long_cycle_rust5 : vdiff_kernel.coordinator.settle long_cycle_r5 rustJob 1#usize
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), long_cycle_c6) ⦄ := by
  apply spec_mono (coordinator_settle_refines long_cycle_r5 rustJob 1#usize (valid_small long_cycle_r5 (by unfold Spec.Coordinator.Valid Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance absCoordinator absLedger; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.settle (absCoordinator long_cycle_r5) (absJobRef rustJob) 1
      = (.ok (), long_cycle_c6) := by decide
  exact h.trans hs

def long_cycle_r6 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat long_cycle_c6.ledger.computation (by decide),
    Usize.ofNat long_cycle_c6.ledger.cleanup (by decide),
    Usize.ofNat long_cycle_c6.ledger.grant (by decide),
    long_cycle_c6.ledger.active, long_cycle_c6.ledger.cleaning⟩, rustPhase long_cycle_c6.phase⟩
def long_cycle_c7 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.enterEncoding long_cycle_c6 jobRef).2
theorem long_cycle_step6 : (Spec.Coordinator.enterEncoding long_cycle_c6 jobRef).1 = .ok () := by decide
theorem long_cycle_rust6 : vdiff_kernel.coordinator.enter_encoding long_cycle_r6 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), long_cycle_c7) ⦄ := by
  apply spec_mono (coordinator_enter_encoding_refines long_cycle_r6 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.enterEncoding (absCoordinator long_cycle_r6) (absJobRef rustJob)
      = (.ok (), long_cycle_c7) := by decide
  exact h.trans hs

def long_cycle_r7 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat long_cycle_c7.ledger.computation (by decide),
    Usize.ofNat long_cycle_c7.ledger.cleanup (by decide),
    Usize.ofNat long_cycle_c7.ledger.grant (by decide),
    long_cycle_c7.ledger.active, long_cycle_c7.ledger.cleaning⟩, rustPhase long_cycle_c7.phase⟩
def long_cycle_c8 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.startCleanup long_cycle_c7 jobRef).2
theorem long_cycle_step7 : (Spec.Coordinator.startCleanup long_cycle_c7 jobRef).1 = .ok () := by decide
theorem long_cycle_rust7 : vdiff_kernel.coordinator.start_cleanup long_cycle_r7 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), long_cycle_c8) ⦄ := by
  apply spec_mono (coordinator_start_cleanup_refines long_cycle_r7 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.startCleanup (absCoordinator long_cycle_r7) (absJobRef rustJob)
      = (.ok (), long_cycle_c8) := by decide
  exact h.trans hs

def long_cycle_r8 : vdiff_kernel.coordinator.Coordinator :=
  ⟨rustJob, ⟨Usize.ofNat long_cycle_c8.ledger.computation (by decide),
    Usize.ofNat long_cycle_c8.ledger.cleanup (by decide),
    Usize.ofNat long_cycle_c8.ledger.grant (by decide),
    long_cycle_c8.ledger.active, long_cycle_c8.ledger.cleaning⟩, rustPhase long_cycle_c8.phase⟩
def long_cycle_c9 : Spec.Coordinator.Coordinator :=
  (Spec.Coordinator.finish long_cycle_c8 jobRef).2
theorem long_cycle_step8 : (Spec.Coordinator.finish long_cycle_c8 jobRef).1 = .ok () := by decide
theorem long_cycle_rust8 : vdiff_kernel.coordinator.finish long_cycle_r8 rustJob
    ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = (.ok (), long_cycle_c9) ⦄ := by
  apply spec_mono (coordinator_finish_refines long_cycle_r8 rustJob)
  rintro ⟨r, t⟩ h
  have hs : Spec.Coordinator.finish (absCoordinator long_cycle_r8) (absJobRef rustJob)
      = (.ok (), long_cycle_c9) := by decide
  exact h.trans hs

theorem long_cycle_final : long_cycle_c9 =
  ⟨jobRef, ⟨3, 2, 0, false, true⟩, Spec.Coordinator.Phase.done⟩ := by decide

end VerifiedDiff.CoordinatorFixtures
