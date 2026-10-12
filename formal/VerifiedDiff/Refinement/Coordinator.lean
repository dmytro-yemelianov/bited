import VerifiedDiff.Refinement.Abstraction
import VerifiedDiff.Refinement.Fuel
import VerifiedDiff.Proofs.Coordinator

open Aeneas Aeneas.Std Result WP
open VerifiedDiffRust

namespace VerifiedDiff.Refinement

@[step] theorem coordinator_phase_eq_spec (a b : vdiff_contracts.coordinator.Phase) :
    vdiff_contracts.coordinator.phase_eq a b ⦃ r =>
      r = decide (absCoordinatorPhase a = absCoordinatorPhase b) ⦄ := by
  unfold vdiff_contracts.coordinator.phase_eq
  cases a <;> cases b <;> simp [absCoordinatorPhase]

@[step] theorem coordinator_computation_phase_spec (p : vdiff_contracts.coordinator.Phase) :
    vdiff_contracts.coordinator.computation_phase p ⦃ r =>
      r = Spec.Coordinator.computation (absCoordinatorPhase p) ⦄ := by
  unfold vdiff_contracts.coordinator.computation_phase
  cases p <;> simp [absCoordinatorPhase, Spec.Coordinator.computation]

@[step] theorem coordinator_correlated_spec (c : vdiff_kernel.coordinator.Coordinator)
    (who : vdiff_contracts.coordinator.JobRef) :
    vdiff_kernel.coordinator.correlated c who ⦃ r =>
      r = Spec.Coordinator.correlated (absCoordinator c) (absJobRef who) ⦄ := by
  unfold vdiff_kernel.coordinator.correlated
  split_ifs with h1 h2
  · simp_all [absCoordinator, absJobRef, Spec.Coordinator.correlated, UScalar.eq_equiv]
  · simp_all [absCoordinator, absJobRef, Spec.Coordinator.correlated, UScalar.eq_equiv]
  · simp_all [absCoordinator, absJobRef, Spec.Coordinator.correlated, UScalar.eq_equiv]

@[step] theorem coordinator_active_spec (c : vdiff_kernel.coordinator.Coordinator) :
    vdiff_kernel.coordinator.active c ⦃ r => r = (absLedger c.ledger).active ⦄ := by
  unfold vdiff_kernel.coordinator.active
  simp [vdiff_kernel.fuel.snapshot, absLedger]

@[step] theorem coordinator_admit_refines (job : vdiff_contracts.coordinator.JobRef)
    (total cleanup : Usize) :
    vdiff_kernel.coordinator.admit job total cleanup ⦃ r =>
      absCoordinatorResult absCoordinator r =
        Spec.Coordinator.admit (absJobRef job) total.val cleanup.val ⦄ := by
  unfold vdiff_kernel.coordinator.admit
  let* ⟨r, hr⟩ ← fuel_new_refines total cleanup
  cases r with
  | Ok ledger =>
    simp_all [absCoordinatorResult, absCoordinator, absJobRef, absCoordinatorPhase,
      absLedger, absFuelResult, Spec.Coordinator.admit, Spec.Fuel.create]
    split_ifs <;> simp_all
  | Err fe =>
    cases fe <;>
      simp_all [absCoordinatorResult, absCoordinatorError, absFuelResult, absFuelError,
        Spec.Coordinator.admit, Spec.Fuel.create] <;>
      split_ifs <;> simp_all

@[step] theorem coordinator_reserve_refines (c : vdiff_kernel.coordinator.Coordinator)
    (who : vdiff_contracts.coordinator.JobRef) (requested minimum : Usize) :
    vdiff_kernel.coordinator.reserve c who requested minimum ⦃ r t =>
      (absCoordinatorResult (·.val) r, absCoordinator t) =
        Spec.Coordinator.reserve (absCoordinator c) (absJobRef who) requested.val minimum.val ⦄ := by
  unfold vdiff_kernel.coordinator.reserve
  let* ⟨b, hb⟩ ← coordinator_correlated_spec c who
  split_ifs with hcorr
  · let* ⟨b1, hb1⟩ ← coordinator_phase_eq_spec c.phase vdiff_contracts.coordinator.Phase.Done
    split_ifs with hdone
    · simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
        absCoordinatorPhase, absLedger, Spec.Coordinator.reserve]
    · let* ⟨b2, hb2⟩ ← coordinator_phase_eq_spec c.phase vdiff_contracts.coordinator.Phase.Failed
      split_ifs with hfailed
      · simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
          absCoordinatorPhase, absLedger, Spec.Coordinator.reserve]
      · let* ⟨r, l, hrl⟩ ← fuel_reserve_refines c.ledger requested minimum
        cases r with
        | Ok grant =>
          simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
            absCoordinatorPhase, absLedger, absFuelResult, absFuelError,
            Spec.Coordinator.reserve, Spec.Fuel.reserve, Spec.Fuel.balance]
          split_ifs <;> simp_all
        | Err e =>
          simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
            absCoordinatorPhase, absLedger, absFuelResult, absFuelError,
            Spec.Coordinator.reserve, Spec.Fuel.reserve, Spec.Fuel.balance]
          split_ifs <;> simp_all
  · simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
      absCoordinatorPhase, absLedger, Spec.Coordinator.reserve]

@[step] theorem coordinator_settle_refines (c : vdiff_kernel.coordinator.Coordinator)
    (who : vdiff_contracts.coordinator.JobRef) (used : Usize)
    (hv : Spec.Coordinator.Valid Usize.max (absCoordinator c)) :
    vdiff_kernel.coordinator.settle c who used ⦃ r t =>
      (absCoordinatorResult id r, absCoordinator t) =
        Spec.Coordinator.settle (absCoordinator c) (absJobRef who) used.val ⦄ := by
  unfold vdiff_kernel.coordinator.settle
  let* ⟨b, hb⟩ ← coordinator_correlated_spec c who
  split_ifs with hcorr
  · let* ⟨r, l, hrl⟩ ← fuel_settle_refines c.ledger used hv
    cases r with
    | Ok u =>
      simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
        absCoordinatorPhase, absLedger, absFuelResult, absFuelError,
        Spec.Coordinator.settle, Spec.Fuel.settle]
      split_ifs <;> simp_all
    | Err e =>
      simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
        absCoordinatorPhase, absLedger, absFuelResult, absFuelError,
        Spec.Coordinator.settle, Spec.Fuel.settle]
      split_ifs <;> simp_all
  · simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
      absCoordinatorPhase, absLedger, Spec.Coordinator.settle]

@[step] theorem coordinator_enter_refines (c : vdiff_kernel.coordinator.Coordinator)
    (who : vdiff_contracts.coordinator.JobRef)
    (prev dst : vdiff_contracts.coordinator.Phase) :
    vdiff_kernel.coordinator.enter c who prev dst ⦃ r t =>
      (absCoordinatorResult id r, absCoordinator t) =
        Spec.Coordinator.enter (absCoordinator c) (absJobRef who)
          (absCoordinatorPhase prev) (absCoordinatorPhase dst) ⦄ := by
  unfold vdiff_kernel.coordinator.enter
  let* ⟨b, hb⟩ ← coordinator_correlated_spec c who
  split_ifs with hcorr
  · let* ⟨b1, hb1⟩ ← coordinator_phase_eq_spec c.phase prev
    split_ifs with hprev
    · let* ⟨b2, hb2⟩ ← coordinator_active_spec c
      split_ifs with hact
      · simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
          absCoordinatorPhase, absLedger, absFuelError, Spec.Coordinator.enter]
      · simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
          absCoordinatorPhase, absLedger, absFuelError, Spec.Coordinator.enter]
    · simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
        absCoordinatorPhase, absLedger, absFuelError, Spec.Coordinator.enter]
  · simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
      absCoordinatorPhase, absLedger, absFuelError, Spec.Coordinator.enter]

@[step] theorem coordinator_enter_diffing_refines (c : vdiff_kernel.coordinator.Coordinator)
    (who : vdiff_contracts.coordinator.JobRef) :
    vdiff_kernel.coordinator.enter_diffing c who ⦃ r t =>
      (absCoordinatorResult id r, absCoordinator t) =
        Spec.Coordinator.enterDiffing (absCoordinator c) (absJobRef who) ⦄ := by
  unfold vdiff_kernel.coordinator.enter_diffing Spec.Coordinator.enterDiffing
  exact coordinator_enter_refines c who vdiff_contracts.coordinator.Phase.Preparing
    vdiff_contracts.coordinator.Phase.Diffing

@[step] theorem coordinator_enter_checking_refines (c : vdiff_kernel.coordinator.Coordinator)
    (who : vdiff_contracts.coordinator.JobRef) :
    vdiff_kernel.coordinator.enter_checking c who ⦃ r t =>
      (absCoordinatorResult id r, absCoordinator t) =
        Spec.Coordinator.enterChecking (absCoordinator c) (absJobRef who) ⦄ := by
  unfold vdiff_kernel.coordinator.enter_checking Spec.Coordinator.enterChecking
  exact coordinator_enter_refines c who vdiff_contracts.coordinator.Phase.Diffing
    vdiff_contracts.coordinator.Phase.Checking

@[step] theorem coordinator_enter_encoding_refines (c : vdiff_kernel.coordinator.Coordinator)
    (who : vdiff_contracts.coordinator.JobRef) :
    vdiff_kernel.coordinator.enter_encoding c who ⦃ r t =>
      (absCoordinatorResult id r, absCoordinator t) =
        Spec.Coordinator.enterEncoding (absCoordinator c) (absJobRef who) ⦄ := by
  unfold vdiff_kernel.coordinator.enter_encoding Spec.Coordinator.enterEncoding
  exact coordinator_enter_refines c who vdiff_contracts.coordinator.Phase.Checking
    vdiff_contracts.coordinator.Phase.Encoding

@[step] theorem coordinator_start_cleanup_refines (c : vdiff_kernel.coordinator.Coordinator)
    (who : vdiff_contracts.coordinator.JobRef) :
    vdiff_kernel.coordinator.start_cleanup c who ⦃ r t =>
      (absCoordinatorResult id r, absCoordinator t) =
        Spec.Coordinator.startCleanup (absCoordinator c) (absJobRef who) ⦄ := by
  unfold vdiff_kernel.coordinator.start_cleanup
  let* ⟨b, hb⟩ ← coordinator_correlated_spec c who
  split_ifs with hcorr
  · let* ⟨b1, hb1⟩ ← coordinator_phase_eq_spec c.phase vdiff_contracts.coordinator.Phase.Done
    split_ifs with hdone
    · simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
        absCoordinatorPhase, absLedger, Spec.Coordinator.startCleanup]
    · let* ⟨r, l, hrl⟩ ← fuel_cleanup_refines c.ledger
      cases r with
      | Ok u =>
        simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
          absCoordinatorPhase, absLedger, absFuelResult, absFuelError,
          Spec.Coordinator.startCleanup, Spec.Fuel.startCleanup]
        split_ifs <;> simp_all
      | Err e =>
        simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
          absCoordinatorPhase, absLedger, absFuelResult, absFuelError,
          Spec.Coordinator.startCleanup, Spec.Fuel.startCleanup]
        split_ifs <;> simp_all
  · simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
      absCoordinatorPhase, absLedger, Spec.Coordinator.startCleanup]

@[step] theorem coordinator_fail_refines (c : vdiff_kernel.coordinator.Coordinator)
    (who : vdiff_contracts.coordinator.JobRef) :
    vdiff_kernel.coordinator.fail c who ⦃ r t =>
      (absCoordinatorResult id r, absCoordinator t) =
        Spec.Coordinator.fail (absCoordinator c) (absJobRef who) ⦄ := by
  unfold vdiff_kernel.coordinator.fail
  let* ⟨b, hb⟩ ← coordinator_correlated_spec c who
  split_ifs with hcorr
  · let* ⟨b1, hb1⟩ ← coordinator_computation_phase_spec c.phase
    split_ifs with hcomp
    · let* ⟨b2, hb2⟩ ← coordinator_active_spec c
      split_ifs with hact
      · simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
          absCoordinatorPhase, absLedger, absFuelError, Spec.Coordinator.fail]
      · simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
          absCoordinatorPhase, absLedger, absFuelError, Spec.Coordinator.fail]
    · let* ⟨b2, hb2⟩ ← coordinator_phase_eq_spec c.phase vdiff_contracts.coordinator.Phase.Failed
      split_ifs with hfailed
      · let* ⟨b3, hb3⟩ ← coordinator_active_spec c
        split_ifs with hact
        · simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
            absCoordinatorPhase, absLedger, absFuelError, Spec.Coordinator.fail]
        · simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
            absCoordinatorPhase, absLedger, absFuelError, Spec.Coordinator.fail]
      · simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
          absCoordinatorPhase, absLedger, absFuelError, Spec.Coordinator.fail]
  · simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
      absCoordinatorPhase, absLedger, Spec.Coordinator.fail]

@[step] theorem coordinator_finish_refines (c : vdiff_kernel.coordinator.Coordinator)
    (who : vdiff_contracts.coordinator.JobRef) :
    vdiff_kernel.coordinator.finish c who ⦃ r t =>
      (absCoordinatorResult id r, absCoordinator t) =
        Spec.Coordinator.finish (absCoordinator c) (absJobRef who) ⦄ := by
  unfold vdiff_kernel.coordinator.finish
  let* ⟨b, hb⟩ ← coordinator_correlated_spec c who
  split_ifs with hcorr
  · let* ⟨b1, hb1⟩ ← coordinator_phase_eq_spec c.phase vdiff_contracts.coordinator.Phase.Cleaning
    split_ifs with hclean
    · let* ⟨b2, hb2⟩ ← coordinator_active_spec c
      split_ifs with hact
      · simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
          absCoordinatorPhase, absLedger, absFuelError, Spec.Coordinator.finish]
      · simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
          absCoordinatorPhase, absLedger, absFuelError, Spec.Coordinator.finish]
    · simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
        absCoordinatorPhase, absLedger, absFuelError, Spec.Coordinator.finish]
  · simp_all [absCoordinatorResult, absCoordinatorError, absCoordinator, absJobRef,
      absCoordinatorPhase, absLedger, absFuelError, Spec.Coordinator.finish]

@[step] theorem coordinator_snapshot_refines (c : vdiff_kernel.coordinator.Coordinator) :
    vdiff_kernel.coordinator.snapshot c ⦃ r =>
      absCoordinatorSnapshot r = Spec.Coordinator.observe (absCoordinator c) ⦄ := by
  unfold vdiff_kernel.coordinator.snapshot
  let* ⟨fs, hfs⟩ ← fuel_snapshot_refines c.ledger
  simp_all [absCoordinatorSnapshot, absCoordinator, absJobRef, absCoordinatorPhase,
    absFuelSnapshot, absLedger, Spec.Coordinator.observe]

end VerifiedDiff.Refinement
