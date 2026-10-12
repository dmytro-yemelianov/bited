import VerifiedDiff.Refinement.Abstraction
import VerifiedDiff.Proofs.Fuel

open Aeneas Aeneas.Std Result WP
open VerifiedDiffRust VerifiedDiffRust.vdiff_kernel

namespace VerifiedDiff.Refinement

@[step] theorem fuel_new_refines (total cleanup : Usize) :
    fuel.new_ledger total cleanup ⦃ r => absFuelResult absLedger r =
      Spec.Fuel.create total.val cleanup.val ⦄ := by
  unfold fuel.new_ledger
  step*
  all_goals simp_all [absFuelResult, absFuelError, absLedger, Spec.Fuel.create]
  all_goals try split_ifs <;> simp_all
  all_goals scalar_tac

@[step] theorem fuel_balance_refines (s : fuel.Ledger) :
    fuel.balance s ⦃ r => r.val = Spec.Fuel.balance (absLedger s) ⦄ := by
  unfold fuel.balance
  step* <;> simp_all [absLedger, Spec.Fuel.balance]

@[step] theorem fuel_reserve_refines (s : fuel.Ledger) (requested minimum : Usize) :
    fuel.reserve s requested minimum ⦃ r t =>
      (absFuelResult (·.val) r, absLedger t) =
        Spec.Fuel.reserve (absLedger s) requested.val minimum.val ⦄ := by
  unfold fuel.reserve
  step*
  all_goals simp_all [absFuelResult, absFuelError, absLedger,
    Spec.Fuel.reserve, Spec.Fuel.balance]
  all_goals try split_ifs <;> simp_all
  all_goals scalar_tac

@[step] theorem fuel_settle_refines (s : fuel.Ledger) (used : Usize)
    (hv : Spec.Fuel.Valid Usize.max (absLedger s)) :
    fuel.settle s used ⦃ r t =>
      (absFuelResult id r, absLedger t) = Spec.Fuel.settle (absLedger s) used.val ⦄ := by
  have hg := hv.2
  unfold fuel.settle
  step*
  all_goals simp_all [absFuelResult, absFuelError, absLedger,
    Spec.Fuel.settle, Spec.Fuel.Valid, Spec.Fuel.potential, Spec.Fuel.balance]
  all_goals try split_ifs at *
  all_goals try simp_all
  all_goals scalar_tac

@[step] theorem fuel_cleanup_refines (s : fuel.Ledger) :
    fuel.start_cleanup s ⦃ r t =>
      (absFuelResult id r, absLedger t) = Spec.Fuel.startCleanup (absLedger s) ⦄ := by
  unfold fuel.start_cleanup
  step* <;> simp_all [absFuelResult, absFuelError, absLedger, Spec.Fuel.startCleanup]

@[step] theorem fuel_snapshot_refines (s : fuel.Ledger) :
    fuel.snapshot s ⦃ r => absFuelSnapshot r = absLedger s ⦄ := by
  unfold fuel.snapshot
  simp [WP.spec_ok, absLedger, absFuelSnapshot]

end VerifiedDiff.Refinement
