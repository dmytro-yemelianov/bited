-- Generated from conformance/fuel.tsv by tools/fixtures.py.
import VerifiedDiff.Refinement.Fuel

open Aeneas Aeneas.Std Result WP VerifiedDiffRust
open VerifiedDiff VerifiedDiff.Refinement

namespace VerifiedDiff.FuelFixtures

private theorem small_valid (s : vdiff_kernel.fuel.Ledger)
    (h : Spec.Fuel.Valid 65535 (absLedger s)) : Spec.Fuel.Valid Usize.max (absLedger s) :=
  ⟨h.1.trans (by scalar_tac), h.2⟩

def empty_s0 : Spec.Fuel.Ledger := ⟨0, 0, 0, false, false⟩
theorem empty_create : Spec.Fuel.create 0 0 = .ok empty_s0 := by decide
theorem empty_final : empty_s0 = ⟨0, 0, 0, false, false⟩ := by decide

theorem bad_cleanup_spec : Spec.Fuel.create 2 3 = .error .cleanupLimit := by decide

def all_cleanup_s0 : Spec.Fuel.Ledger := ⟨0, 4, 0, false, false⟩
theorem all_cleanup_create : Spec.Fuel.create 4 4 = .ok all_cleanup_s0 := by decide
def all_cleanup_s1 : Spec.Fuel.Ledger := (Spec.Fuel.reserve all_cleanup_s0 1 1).2
theorem all_cleanup_step0 : (Spec.Fuel.reserve all_cleanup_s0 1 1).1 = .error .exhausted := by decide
def all_cleanup_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat all_cleanup_s0.computation (by decide),
    Usize.ofNat all_cleanup_s0.cleanup (by decide),
    Usize.ofNat all_cleanup_s0.grant (by decide),
    all_cleanup_s0.active, all_cleanup_s0.cleaning⟩
theorem all_cleanup_rust0 : vdiff_kernel.fuel.reserve all_cleanup_r0 1#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.error .exhausted, all_cleanup_s1) ⦄ := by
  apply spec_mono (fuel_reserve_refines all_cleanup_r0 1#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger all_cleanup_r0) 1 1 = (.error .exhausted, all_cleanup_s1) := by decide
  exact h.trans hs
theorem all_cleanup_final : all_cleanup_s1 = ⟨0, 4, 0, false, false⟩ := by decide

def zero_exhausted_s0 : Spec.Fuel.Ledger := ⟨0, 0, 0, false, false⟩
theorem zero_exhausted_create : Spec.Fuel.create 0 0 = .ok zero_exhausted_s0 := by decide
def zero_exhausted_s1 : Spec.Fuel.Ledger := (Spec.Fuel.reserve zero_exhausted_s0 0 1).2
theorem zero_exhausted_step0 : (Spec.Fuel.reserve zero_exhausted_s0 0 1).1 = .ok 0 := by decide
def zero_exhausted_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat zero_exhausted_s0.computation (by decide),
    Usize.ofNat zero_exhausted_s0.cleanup (by decide),
    Usize.ofNat zero_exhausted_s0.grant (by decide),
    zero_exhausted_s0.active, zero_exhausted_s0.cleaning⟩
theorem zero_exhausted_rust0 : vdiff_kernel.fuel.reserve zero_exhausted_r0 0#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.ok 0, zero_exhausted_s1) ⦄ := by
  apply spec_mono (fuel_reserve_refines zero_exhausted_r0 0#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger zero_exhausted_r0) 0 1 = (.ok 0, zero_exhausted_s1) := by decide
  exact h.trans hs
def zero_exhausted_s2 : Spec.Fuel.Ledger := (Spec.Fuel.settle zero_exhausted_s1 0).2
theorem zero_exhausted_step1 : (Spec.Fuel.settle zero_exhausted_s1 0).1 = .ok () := by decide
def zero_exhausted_r1 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat zero_exhausted_s1.computation (by decide),
    Usize.ofNat zero_exhausted_s1.cleanup (by decide),
    Usize.ofNat zero_exhausted_s1.grant (by decide),
    zero_exhausted_s1.active, zero_exhausted_s1.cleaning⟩
theorem zero_exhausted_rust1 : vdiff_kernel.fuel.settle zero_exhausted_r1 0#usize
    ⦃ r t => (absFuelResult id r, absLedger t) = (.ok (), zero_exhausted_s2) ⦄ := by
  apply spec_mono (fuel_settle_refines zero_exhausted_r1 0#usize (small_valid zero_exhausted_r1 (by unfold Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.settle (absLedger zero_exhausted_r1) 0 = (.ok (), zero_exhausted_s2) := by decide
  exact h.trans hs
theorem zero_exhausted_final : zero_exhausted_s2 = ⟨0, 0, 0, false, false⟩ := by decide

def zero_minimum_s0 : Spec.Fuel.Ledger := ⟨6, 2, 0, false, false⟩
theorem zero_minimum_create : Spec.Fuel.create 8 2 = .ok zero_minimum_s0 := by decide
def zero_minimum_s1 : Spec.Fuel.Ledger := (Spec.Fuel.reserve zero_minimum_s0 0 0).2
theorem zero_minimum_step0 : (Spec.Fuel.reserve zero_minimum_s0 0 0).1 = .error .zeroMinimum := by decide
def zero_minimum_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat zero_minimum_s0.computation (by decide),
    Usize.ofNat zero_minimum_s0.cleanup (by decide),
    Usize.ofNat zero_minimum_s0.grant (by decide),
    zero_minimum_s0.active, zero_minimum_s0.cleaning⟩
theorem zero_minimum_rust0 : vdiff_kernel.fuel.reserve zero_minimum_r0 0#usize 0#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.error .zeroMinimum, zero_minimum_s1) ⦄ := by
  apply spec_mono (fuel_reserve_refines zero_minimum_r0 0#usize 0#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger zero_minimum_r0) 0 0 = (.error .zeroMinimum, zero_minimum_s1) := by decide
  exact h.trans hs
theorem zero_minimum_final : zero_minimum_s1 = ⟨6, 2, 0, false, false⟩ := by decide

def small_request_s0 : Spec.Fuel.Ledger := ⟨6, 2, 0, false, false⟩
theorem small_request_create : Spec.Fuel.create 8 2 = .ok small_request_s0 := by decide
def small_request_s1 : Spec.Fuel.Ledger := (Spec.Fuel.reserve small_request_s0 2 3).2
theorem small_request_step0 : (Spec.Fuel.reserve small_request_s0 2 3).1 = .error .belowMinimum := by decide
def small_request_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat small_request_s0.computation (by decide),
    Usize.ofNat small_request_s0.cleanup (by decide),
    Usize.ofNat small_request_s0.grant (by decide),
    small_request_s0.active, small_request_s0.cleaning⟩
theorem small_request_rust0 : vdiff_kernel.fuel.reserve small_request_r0 2#usize 3#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.error .belowMinimum, small_request_s1) ⦄ := by
  apply spec_mono (fuel_reserve_refines small_request_r0 2#usize 3#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger small_request_r0) 2 3 = (.error .belowMinimum, small_request_s1) := by decide
  exact h.trans hs
theorem small_request_final : small_request_s1 = ⟨6, 2, 0, false, false⟩ := by decide

def exhaustion_priority_s0 : Spec.Fuel.Ledger := ⟨2, 2, 0, false, false⟩
theorem exhaustion_priority_create : Spec.Fuel.create 4 2 = .ok exhaustion_priority_s0 := by decide
def exhaustion_priority_s1 : Spec.Fuel.Ledger := (Spec.Fuel.reserve exhaustion_priority_s0 1 3).2
theorem exhaustion_priority_step0 : (Spec.Fuel.reserve exhaustion_priority_s0 1 3).1 = .error .exhausted := by decide
def exhaustion_priority_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat exhaustion_priority_s0.computation (by decide),
    Usize.ofNat exhaustion_priority_s0.cleanup (by decide),
    Usize.ofNat exhaustion_priority_s0.grant (by decide),
    exhaustion_priority_s0.active, exhaustion_priority_s0.cleaning⟩
theorem exhaustion_priority_rust0 : vdiff_kernel.fuel.reserve exhaustion_priority_r0 1#usize 3#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.error .exhausted, exhaustion_priority_s1) ⦄ := by
  apply spec_mono (fuel_reserve_refines exhaustion_priority_r0 1#usize 3#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger exhaustion_priority_r0) 1 3 = (.error .exhausted, exhaustion_priority_s1) := by decide
  exact h.trans hs
theorem exhaustion_priority_final : exhaustion_priority_s1 = ⟨2, 2, 0, false, false⟩ := by decide

def exact_minimum_s0 : Spec.Fuel.Ledger := ⟨6, 2, 0, false, false⟩
theorem exact_minimum_create : Spec.Fuel.create 8 2 = .ok exact_minimum_s0 := by decide
def exact_minimum_s1 : Spec.Fuel.Ledger := (Spec.Fuel.reserve exact_minimum_s0 3 3).2
theorem exact_minimum_step0 : (Spec.Fuel.reserve exact_minimum_s0 3 3).1 = .ok 3 := by decide
def exact_minimum_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat exact_minimum_s0.computation (by decide),
    Usize.ofNat exact_minimum_s0.cleanup (by decide),
    Usize.ofNat exact_minimum_s0.grant (by decide),
    exact_minimum_s0.active, exact_minimum_s0.cleaning⟩
theorem exact_minimum_rust0 : vdiff_kernel.fuel.reserve exact_minimum_r0 3#usize 3#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.ok 3, exact_minimum_s1) ⦄ := by
  apply spec_mono (fuel_reserve_refines exact_minimum_r0 3#usize 3#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger exact_minimum_r0) 3 3 = (.ok 3, exact_minimum_s1) := by decide
  exact h.trans hs
theorem exact_minimum_final : exact_minimum_s1 = ⟨6, 2, 3, true, false⟩ := by decide

def clamped_s0 : Spec.Fuel.Ledger := ⟨6, 2, 0, false, false⟩
theorem clamped_create : Spec.Fuel.create 8 2 = .ok clamped_s0 := by decide
def clamped_s1 : Spec.Fuel.Ledger := (Spec.Fuel.reserve clamped_s0 9 2).2
theorem clamped_step0 : (Spec.Fuel.reserve clamped_s0 9 2).1 = .ok 6 := by decide
def clamped_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat clamped_s0.computation (by decide),
    Usize.ofNat clamped_s0.cleanup (by decide),
    Usize.ofNat clamped_s0.grant (by decide),
    clamped_s0.active, clamped_s0.cleaning⟩
theorem clamped_rust0 : vdiff_kernel.fuel.reserve clamped_r0 9#usize 2#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.ok 6, clamped_s1) ⦄ := by
  apply spec_mono (fuel_reserve_refines clamped_r0 9#usize 2#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger clamped_r0) 9 2 = (.ok 6, clamped_s1) := by decide
  exact h.trans hs
theorem clamped_final : clamped_s1 = ⟨6, 2, 6, true, false⟩ := by decide

def exact_balance_s0 : Spec.Fuel.Ledger := ⟨6, 2, 0, false, false⟩
theorem exact_balance_create : Spec.Fuel.create 8 2 = .ok exact_balance_s0 := by decide
def exact_balance_s1 : Spec.Fuel.Ledger := (Spec.Fuel.reserve exact_balance_s0 6 6).2
theorem exact_balance_step0 : (Spec.Fuel.reserve exact_balance_s0 6 6).1 = .ok 6 := by decide
def exact_balance_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat exact_balance_s0.computation (by decide),
    Usize.ofNat exact_balance_s0.cleanup (by decide),
    Usize.ofNat exact_balance_s0.grant (by decide),
    exact_balance_s0.active, exact_balance_s0.cleaning⟩
theorem exact_balance_rust0 : vdiff_kernel.fuel.reserve exact_balance_r0 6#usize 6#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.ok 6, exact_balance_s1) ⦄ := by
  apply spec_mono (fuel_reserve_refines exact_balance_r0 6#usize 6#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger exact_balance_r0) 6 6 = (.ok 6, exact_balance_s1) := by decide
  exact h.trans hs
theorem exact_balance_final : exact_balance_s1 = ⟨6, 2, 6, true, false⟩ := by decide

def duplicate_s0 : Spec.Fuel.Ledger := ⟨6, 2, 0, false, false⟩
theorem duplicate_create : Spec.Fuel.create 8 2 = .ok duplicate_s0 := by decide
def duplicate_s1 : Spec.Fuel.Ledger := (Spec.Fuel.reserve duplicate_s0 3 1).2
theorem duplicate_step0 : (Spec.Fuel.reserve duplicate_s0 3 1).1 = .ok 3 := by decide
def duplicate_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat duplicate_s0.computation (by decide),
    Usize.ofNat duplicate_s0.cleanup (by decide),
    Usize.ofNat duplicate_s0.grant (by decide),
    duplicate_s0.active, duplicate_s0.cleaning⟩
theorem duplicate_rust0 : vdiff_kernel.fuel.reserve duplicate_r0 3#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.ok 3, duplicate_s1) ⦄ := by
  apply spec_mono (fuel_reserve_refines duplicate_r0 3#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger duplicate_r0) 3 1 = (.ok 3, duplicate_s1) := by decide
  exact h.trans hs
def duplicate_s2 : Spec.Fuel.Ledger := (Spec.Fuel.reserve duplicate_s1 6 1).2
theorem duplicate_step1 : (Spec.Fuel.reserve duplicate_s1 6 1).1 = .error .activeGrant := by decide
def duplicate_r1 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat duplicate_s1.computation (by decide),
    Usize.ofNat duplicate_s1.cleanup (by decide),
    Usize.ofNat duplicate_s1.grant (by decide),
    duplicate_s1.active, duplicate_s1.cleaning⟩
theorem duplicate_rust1 : vdiff_kernel.fuel.reserve duplicate_r1 6#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.error .activeGrant, duplicate_s2) ⦄ := by
  apply spec_mono (fuel_reserve_refines duplicate_r1 6#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger duplicate_r1) 6 1 = (.error .activeGrant, duplicate_s2) := by decide
  exact h.trans hs
theorem duplicate_final : duplicate_s2 = ⟨6, 2, 3, true, false⟩ := by decide

def active_priority_s0 : Spec.Fuel.Ledger := ⟨6, 2, 0, false, false⟩
theorem active_priority_create : Spec.Fuel.create 8 2 = .ok active_priority_s0 := by decide
def active_priority_s1 : Spec.Fuel.Ledger := (Spec.Fuel.reserve active_priority_s0 3 1).2
theorem active_priority_step0 : (Spec.Fuel.reserve active_priority_s0 3 1).1 = .ok 3 := by decide
def active_priority_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat active_priority_s0.computation (by decide),
    Usize.ofNat active_priority_s0.cleanup (by decide),
    Usize.ofNat active_priority_s0.grant (by decide),
    active_priority_s0.active, active_priority_s0.cleaning⟩
theorem active_priority_rust0 : vdiff_kernel.fuel.reserve active_priority_r0 3#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.ok 3, active_priority_s1) ⦄ := by
  apply spec_mono (fuel_reserve_refines active_priority_r0 3#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger active_priority_r0) 3 1 = (.ok 3, active_priority_s1) := by decide
  exact h.trans hs
def active_priority_s2 : Spec.Fuel.Ledger := (Spec.Fuel.reserve active_priority_s1 0 0).2
theorem active_priority_step1 : (Spec.Fuel.reserve active_priority_s1 0 0).1 = .error .activeGrant := by decide
def active_priority_r1 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat active_priority_s1.computation (by decide),
    Usize.ofNat active_priority_s1.cleanup (by decide),
    Usize.ofNat active_priority_s1.grant (by decide),
    active_priority_s1.active, active_priority_s1.cleaning⟩
theorem active_priority_rust1 : vdiff_kernel.fuel.reserve active_priority_r1 0#usize 0#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.error .activeGrant, active_priority_s2) ⦄ := by
  apply spec_mono (fuel_reserve_refines active_priority_r1 0#usize 0#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger active_priority_r1) 0 0 = (.error .activeGrant, active_priority_s2) := by decide
  exact h.trans hs
theorem active_priority_final : active_priority_s2 = ⟨6, 2, 3, true, false⟩ := by decide

def zero_duplicate_s0 : Spec.Fuel.Ledger := ⟨6, 2, 0, false, false⟩
theorem zero_duplicate_create : Spec.Fuel.create 8 2 = .ok zero_duplicate_s0 := by decide
def zero_duplicate_s1 : Spec.Fuel.Ledger := (Spec.Fuel.reserve zero_duplicate_s0 0 1).2
theorem zero_duplicate_step0 : (Spec.Fuel.reserve zero_duplicate_s0 0 1).1 = .ok 0 := by decide
def zero_duplicate_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat zero_duplicate_s0.computation (by decide),
    Usize.ofNat zero_duplicate_s0.cleanup (by decide),
    Usize.ofNat zero_duplicate_s0.grant (by decide),
    zero_duplicate_s0.active, zero_duplicate_s0.cleaning⟩
theorem zero_duplicate_rust0 : vdiff_kernel.fuel.reserve zero_duplicate_r0 0#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.ok 0, zero_duplicate_s1) ⦄ := by
  apply spec_mono (fuel_reserve_refines zero_duplicate_r0 0#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger zero_duplicate_r0) 0 1 = (.ok 0, zero_duplicate_s1) := by decide
  exact h.trans hs
def zero_duplicate_s2 : Spec.Fuel.Ledger := (Spec.Fuel.reserve zero_duplicate_s1 1 1).2
theorem zero_duplicate_step1 : (Spec.Fuel.reserve zero_duplicate_s1 1 1).1 = .error .activeGrant := by decide
def zero_duplicate_r1 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat zero_duplicate_s1.computation (by decide),
    Usize.ofNat zero_duplicate_s1.cleanup (by decide),
    Usize.ofNat zero_duplicate_s1.grant (by decide),
    zero_duplicate_s1.active, zero_duplicate_s1.cleaning⟩
theorem zero_duplicate_rust1 : vdiff_kernel.fuel.reserve zero_duplicate_r1 1#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.error .activeGrant, zero_duplicate_s2) ⦄ := by
  apply spec_mono (fuel_reserve_refines zero_duplicate_r1 1#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger zero_duplicate_r1) 1 1 = (.error .activeGrant, zero_duplicate_s2) := by decide
  exact h.trans hs
theorem zero_duplicate_final : zero_duplicate_s2 = ⟨6, 2, 0, true, false⟩ := by decide

def no_grant_s0 : Spec.Fuel.Ledger := ⟨6, 2, 0, false, false⟩
theorem no_grant_create : Spec.Fuel.create 8 2 = .ok no_grant_s0 := by decide
def no_grant_s1 : Spec.Fuel.Ledger := (Spec.Fuel.settle no_grant_s0 0).2
theorem no_grant_step0 : (Spec.Fuel.settle no_grant_s0 0).1 = .error .noGrant := by decide
def no_grant_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat no_grant_s0.computation (by decide),
    Usize.ofNat no_grant_s0.cleanup (by decide),
    Usize.ofNat no_grant_s0.grant (by decide),
    no_grant_s0.active, no_grant_s0.cleaning⟩
theorem no_grant_rust0 : vdiff_kernel.fuel.settle no_grant_r0 0#usize
    ⦃ r t => (absFuelResult id r, absLedger t) = (.error .noGrant, no_grant_s1) ⦄ := by
  apply spec_mono (fuel_settle_refines no_grant_r0 0#usize (small_valid no_grant_r0 (by unfold Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.settle (absLedger no_grant_r0) 0 = (.error .noGrant, no_grant_s1) := by decide
  exact h.trans hs
theorem no_grant_final : no_grant_s1 = ⟨6, 2, 0, false, false⟩ := by decide

def overreport_s0 : Spec.Fuel.Ledger := ⟨6, 2, 0, false, false⟩
theorem overreport_create : Spec.Fuel.create 8 2 = .ok overreport_s0 := by decide
def overreport_s1 : Spec.Fuel.Ledger := (Spec.Fuel.reserve overreport_s0 3 1).2
theorem overreport_step0 : (Spec.Fuel.reserve overreport_s0 3 1).1 = .ok 3 := by decide
def overreport_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat overreport_s0.computation (by decide),
    Usize.ofNat overreport_s0.cleanup (by decide),
    Usize.ofNat overreport_s0.grant (by decide),
    overreport_s0.active, overreport_s0.cleaning⟩
theorem overreport_rust0 : vdiff_kernel.fuel.reserve overreport_r0 3#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.ok 3, overreport_s1) ⦄ := by
  apply spec_mono (fuel_reserve_refines overreport_r0 3#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger overreport_r0) 3 1 = (.ok 3, overreport_s1) := by decide
  exact h.trans hs
def overreport_s2 : Spec.Fuel.Ledger := (Spec.Fuel.settle overreport_s1 4).2
theorem overreport_step1 : (Spec.Fuel.settle overreport_s1 4).1 = .error .overreported := by decide
def overreport_r1 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat overreport_s1.computation (by decide),
    Usize.ofNat overreport_s1.cleanup (by decide),
    Usize.ofNat overreport_s1.grant (by decide),
    overreport_s1.active, overreport_s1.cleaning⟩
theorem overreport_rust1 : vdiff_kernel.fuel.settle overreport_r1 4#usize
    ⦃ r t => (absFuelResult id r, absLedger t) = (.error .overreported, overreport_s2) ⦄ := by
  apply spec_mono (fuel_settle_refines overreport_r1 4#usize (small_valid overreport_r1 (by unfold Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.settle (absLedger overreport_r1) 4 = (.error .overreported, overreport_s2) := by decide
  exact h.trans hs
theorem overreport_final : overreport_s2 = ⟨6, 2, 3, true, false⟩ := by decide

def actual_charge_s0 : Spec.Fuel.Ledger := ⟨6, 2, 0, false, false⟩
theorem actual_charge_create : Spec.Fuel.create 8 2 = .ok actual_charge_s0 := by decide
def actual_charge_s1 : Spec.Fuel.Ledger := (Spec.Fuel.reserve actual_charge_s0 6 1).2
theorem actual_charge_step0 : (Spec.Fuel.reserve actual_charge_s0 6 1).1 = .ok 6 := by decide
def actual_charge_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat actual_charge_s0.computation (by decide),
    Usize.ofNat actual_charge_s0.cleanup (by decide),
    Usize.ofNat actual_charge_s0.grant (by decide),
    actual_charge_s0.active, actual_charge_s0.cleaning⟩
theorem actual_charge_rust0 : vdiff_kernel.fuel.reserve actual_charge_r0 6#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.ok 6, actual_charge_s1) ⦄ := by
  apply spec_mono (fuel_reserve_refines actual_charge_r0 6#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger actual_charge_r0) 6 1 = (.ok 6, actual_charge_s1) := by decide
  exact h.trans hs
def actual_charge_s2 : Spec.Fuel.Ledger := (Spec.Fuel.settle actual_charge_s1 2).2
theorem actual_charge_step1 : (Spec.Fuel.settle actual_charge_s1 2).1 = .ok () := by decide
def actual_charge_r1 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat actual_charge_s1.computation (by decide),
    Usize.ofNat actual_charge_s1.cleanup (by decide),
    Usize.ofNat actual_charge_s1.grant (by decide),
    actual_charge_s1.active, actual_charge_s1.cleaning⟩
theorem actual_charge_rust1 : vdiff_kernel.fuel.settle actual_charge_r1 2#usize
    ⦃ r t => (absFuelResult id r, absLedger t) = (.ok (), actual_charge_s2) ⦄ := by
  apply spec_mono (fuel_settle_refines actual_charge_r1 2#usize (small_valid actual_charge_r1 (by unfold Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.settle (absLedger actual_charge_r1) 2 = (.ok (), actual_charge_s2) := by decide
  exact h.trans hs
def actual_charge_s3 : Spec.Fuel.Ledger := (Spec.Fuel.reserve actual_charge_s2 5 1).2
theorem actual_charge_step2 : (Spec.Fuel.reserve actual_charge_s2 5 1).1 = .ok 4 := by decide
def actual_charge_r2 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat actual_charge_s2.computation (by decide),
    Usize.ofNat actual_charge_s2.cleanup (by decide),
    Usize.ofNat actual_charge_s2.grant (by decide),
    actual_charge_s2.active, actual_charge_s2.cleaning⟩
theorem actual_charge_rust2 : vdiff_kernel.fuel.reserve actual_charge_r2 5#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.ok 4, actual_charge_s3) ⦄ := by
  apply spec_mono (fuel_reserve_refines actual_charge_r2 5#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger actual_charge_r2) 5 1 = (.ok 4, actual_charge_s3) := by decide
  exact h.trans hs
theorem actual_charge_final : actual_charge_s3 = ⟨4, 2, 4, true, false⟩ := by decide

def unused_release_s0 : Spec.Fuel.Ledger := ⟨6, 2, 0, false, false⟩
theorem unused_release_create : Spec.Fuel.create 8 2 = .ok unused_release_s0 := by decide
def unused_release_s1 : Spec.Fuel.Ledger := (Spec.Fuel.reserve unused_release_s0 6 1).2
theorem unused_release_step0 : (Spec.Fuel.reserve unused_release_s0 6 1).1 = .ok 6 := by decide
def unused_release_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat unused_release_s0.computation (by decide),
    Usize.ofNat unused_release_s0.cleanup (by decide),
    Usize.ofNat unused_release_s0.grant (by decide),
    unused_release_s0.active, unused_release_s0.cleaning⟩
theorem unused_release_rust0 : vdiff_kernel.fuel.reserve unused_release_r0 6#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.ok 6, unused_release_s1) ⦄ := by
  apply spec_mono (fuel_reserve_refines unused_release_r0 6#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger unused_release_r0) 6 1 = (.ok 6, unused_release_s1) := by decide
  exact h.trans hs
def unused_release_s2 : Spec.Fuel.Ledger := (Spec.Fuel.settle unused_release_s1 0).2
theorem unused_release_step1 : (Spec.Fuel.settle unused_release_s1 0).1 = .ok () := by decide
def unused_release_r1 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat unused_release_s1.computation (by decide),
    Usize.ofNat unused_release_s1.cleanup (by decide),
    Usize.ofNat unused_release_s1.grant (by decide),
    unused_release_s1.active, unused_release_s1.cleaning⟩
theorem unused_release_rust1 : vdiff_kernel.fuel.settle unused_release_r1 0#usize
    ⦃ r t => (absFuelResult id r, absLedger t) = (.ok (), unused_release_s2) ⦄ := by
  apply spec_mono (fuel_settle_refines unused_release_r1 0#usize (small_valid unused_release_r1 (by unfold Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.settle (absLedger unused_release_r1) 0 = (.ok (), unused_release_s2) := by decide
  exact h.trans hs
def unused_release_s3 : Spec.Fuel.Ledger := (Spec.Fuel.reserve unused_release_s2 6 1).2
theorem unused_release_step2 : (Spec.Fuel.reserve unused_release_s2 6 1).1 = .ok 6 := by decide
def unused_release_r2 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat unused_release_s2.computation (by decide),
    Usize.ofNat unused_release_s2.cleanup (by decide),
    Usize.ofNat unused_release_s2.grant (by decide),
    unused_release_s2.active, unused_release_s2.cleaning⟩
theorem unused_release_rust2 : vdiff_kernel.fuel.reserve unused_release_r2 6#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.ok 6, unused_release_s3) ⦄ := by
  apply spec_mono (fuel_reserve_refines unused_release_r2 6#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger unused_release_r2) 6 1 = (.ok 6, unused_release_s3) := by decide
  exact h.trans hs
theorem unused_release_final : unused_release_s3 = ⟨6, 2, 6, true, false⟩ := by decide

def duplicate_settle_s0 : Spec.Fuel.Ledger := ⟨6, 2, 0, false, false⟩
theorem duplicate_settle_create : Spec.Fuel.create 8 2 = .ok duplicate_settle_s0 := by decide
def duplicate_settle_s1 : Spec.Fuel.Ledger := (Spec.Fuel.reserve duplicate_settle_s0 3 1).2
theorem duplicate_settle_step0 : (Spec.Fuel.reserve duplicate_settle_s0 3 1).1 = .ok 3 := by decide
def duplicate_settle_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat duplicate_settle_s0.computation (by decide),
    Usize.ofNat duplicate_settle_s0.cleanup (by decide),
    Usize.ofNat duplicate_settle_s0.grant (by decide),
    duplicate_settle_s0.active, duplicate_settle_s0.cleaning⟩
theorem duplicate_settle_rust0 : vdiff_kernel.fuel.reserve duplicate_settle_r0 3#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.ok 3, duplicate_settle_s1) ⦄ := by
  apply spec_mono (fuel_reserve_refines duplicate_settle_r0 3#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger duplicate_settle_r0) 3 1 = (.ok 3, duplicate_settle_s1) := by decide
  exact h.trans hs
def duplicate_settle_s2 : Spec.Fuel.Ledger := (Spec.Fuel.settle duplicate_settle_s1 3).2
theorem duplicate_settle_step1 : (Spec.Fuel.settle duplicate_settle_s1 3).1 = .ok () := by decide
def duplicate_settle_r1 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat duplicate_settle_s1.computation (by decide),
    Usize.ofNat duplicate_settle_s1.cleanup (by decide),
    Usize.ofNat duplicate_settle_s1.grant (by decide),
    duplicate_settle_s1.active, duplicate_settle_s1.cleaning⟩
theorem duplicate_settle_rust1 : vdiff_kernel.fuel.settle duplicate_settle_r1 3#usize
    ⦃ r t => (absFuelResult id r, absLedger t) = (.ok (), duplicate_settle_s2) ⦄ := by
  apply spec_mono (fuel_settle_refines duplicate_settle_r1 3#usize (small_valid duplicate_settle_r1 (by unfold Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.settle (absLedger duplicate_settle_r1) 3 = (.ok (), duplicate_settle_s2) := by decide
  exact h.trans hs
def duplicate_settle_s3 : Spec.Fuel.Ledger := (Spec.Fuel.settle duplicate_settle_s2 3).2
theorem duplicate_settle_step2 : (Spec.Fuel.settle duplicate_settle_s2 3).1 = .error .noGrant := by decide
def duplicate_settle_r2 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat duplicate_settle_s2.computation (by decide),
    Usize.ofNat duplicate_settle_s2.cleanup (by decide),
    Usize.ofNat duplicate_settle_s2.grant (by decide),
    duplicate_settle_s2.active, duplicate_settle_s2.cleaning⟩
theorem duplicate_settle_rust2 : vdiff_kernel.fuel.settle duplicate_settle_r2 3#usize
    ⦃ r t => (absFuelResult id r, absLedger t) = (.error .noGrant, duplicate_settle_s3) ⦄ := by
  apply spec_mono (fuel_settle_refines duplicate_settle_r2 3#usize (small_valid duplicate_settle_r2 (by unfold Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.settle (absLedger duplicate_settle_r2) 3 = (.error .noGrant, duplicate_settle_s3) := by decide
  exact h.trans hs
theorem duplicate_settle_final : duplicate_settle_s3 = ⟨3, 2, 0, false, false⟩ := by decide

def exhausted_s0 : Spec.Fuel.Ledger := ⟨6, 2, 0, false, false⟩
theorem exhausted_create : Spec.Fuel.create 8 2 = .ok exhausted_s0 := by decide
def exhausted_s1 : Spec.Fuel.Ledger := (Spec.Fuel.reserve exhausted_s0 6 1).2
theorem exhausted_step0 : (Spec.Fuel.reserve exhausted_s0 6 1).1 = .ok 6 := by decide
def exhausted_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat exhausted_s0.computation (by decide),
    Usize.ofNat exhausted_s0.cleanup (by decide),
    Usize.ofNat exhausted_s0.grant (by decide),
    exhausted_s0.active, exhausted_s0.cleaning⟩
theorem exhausted_rust0 : vdiff_kernel.fuel.reserve exhausted_r0 6#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.ok 6, exhausted_s1) ⦄ := by
  apply spec_mono (fuel_reserve_refines exhausted_r0 6#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger exhausted_r0) 6 1 = (.ok 6, exhausted_s1) := by decide
  exact h.trans hs
def exhausted_s2 : Spec.Fuel.Ledger := (Spec.Fuel.settle exhausted_s1 6).2
theorem exhausted_step1 : (Spec.Fuel.settle exhausted_s1 6).1 = .ok () := by decide
def exhausted_r1 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat exhausted_s1.computation (by decide),
    Usize.ofNat exhausted_s1.cleanup (by decide),
    Usize.ofNat exhausted_s1.grant (by decide),
    exhausted_s1.active, exhausted_s1.cleaning⟩
theorem exhausted_rust1 : vdiff_kernel.fuel.settle exhausted_r1 6#usize
    ⦃ r t => (absFuelResult id r, absLedger t) = (.ok (), exhausted_s2) ⦄ := by
  apply spec_mono (fuel_settle_refines exhausted_r1 6#usize (small_valid exhausted_r1 (by unfold Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.settle (absLedger exhausted_r1) 6 = (.ok (), exhausted_s2) := by decide
  exact h.trans hs
def exhausted_s3 : Spec.Fuel.Ledger := (Spec.Fuel.reserve exhausted_s2 1 1).2
theorem exhausted_step2 : (Spec.Fuel.reserve exhausted_s2 1 1).1 = .error .exhausted := by decide
def exhausted_r2 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat exhausted_s2.computation (by decide),
    Usize.ofNat exhausted_s2.cleanup (by decide),
    Usize.ofNat exhausted_s2.grant (by decide),
    exhausted_s2.active, exhausted_s2.cleaning⟩
theorem exhausted_rust2 : vdiff_kernel.fuel.reserve exhausted_r2 1#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.error .exhausted, exhausted_s3) ⦄ := by
  apply spec_mono (fuel_reserve_refines exhausted_r2 1#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger exhausted_r2) 1 1 = (.error .exhausted, exhausted_s3) := by decide
  exact h.trans hs
theorem exhausted_final : exhausted_s3 = ⟨0, 2, 0, false, false⟩ := by decide

def cleanup_active_s0 : Spec.Fuel.Ledger := ⟨6, 2, 0, false, false⟩
theorem cleanup_active_create : Spec.Fuel.create 8 2 = .ok cleanup_active_s0 := by decide
def cleanup_active_s1 : Spec.Fuel.Ledger := (Spec.Fuel.reserve cleanup_active_s0 3 1).2
theorem cleanup_active_step0 : (Spec.Fuel.reserve cleanup_active_s0 3 1).1 = .ok 3 := by decide
def cleanup_active_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat cleanup_active_s0.computation (by decide),
    Usize.ofNat cleanup_active_s0.cleanup (by decide),
    Usize.ofNat cleanup_active_s0.grant (by decide),
    cleanup_active_s0.active, cleanup_active_s0.cleaning⟩
theorem cleanup_active_rust0 : vdiff_kernel.fuel.reserve cleanup_active_r0 3#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.ok 3, cleanup_active_s1) ⦄ := by
  apply spec_mono (fuel_reserve_refines cleanup_active_r0 3#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger cleanup_active_r0) 3 1 = (.ok 3, cleanup_active_s1) := by decide
  exact h.trans hs
def cleanup_active_s2 : Spec.Fuel.Ledger := (Spec.Fuel.startCleanup cleanup_active_s1).2
theorem cleanup_active_step1 : (Spec.Fuel.startCleanup cleanup_active_s1).1 = .error .activeGrant := by decide
def cleanup_active_r1 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat cleanup_active_s1.computation (by decide),
    Usize.ofNat cleanup_active_s1.cleanup (by decide),
    Usize.ofNat cleanup_active_s1.grant (by decide),
    cleanup_active_s1.active, cleanup_active_s1.cleaning⟩
theorem cleanup_active_rust1 : vdiff_kernel.fuel.start_cleanup cleanup_active_r1
    ⦃ r t => (absFuelResult id r, absLedger t) = (.error .activeGrant, cleanup_active_s2) ⦄ := by
  apply spec_mono (fuel_cleanup_refines cleanup_active_r1)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.startCleanup (absLedger cleanup_active_r1) = (.error .activeGrant, cleanup_active_s2) := by decide
  exact h.trans hs
theorem cleanup_active_final : cleanup_active_s2 = ⟨6, 2, 3, true, false⟩ := by decide

def cleanup_idempotent_s0 : Spec.Fuel.Ledger := ⟨6, 2, 0, false, false⟩
theorem cleanup_idempotent_create : Spec.Fuel.create 8 2 = .ok cleanup_idempotent_s0 := by decide
def cleanup_idempotent_s1 : Spec.Fuel.Ledger := (Spec.Fuel.startCleanup cleanup_idempotent_s0).2
theorem cleanup_idempotent_step0 : (Spec.Fuel.startCleanup cleanup_idempotent_s0).1 = .ok () := by decide
def cleanup_idempotent_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat cleanup_idempotent_s0.computation (by decide),
    Usize.ofNat cleanup_idempotent_s0.cleanup (by decide),
    Usize.ofNat cleanup_idempotent_s0.grant (by decide),
    cleanup_idempotent_s0.active, cleanup_idempotent_s0.cleaning⟩
theorem cleanup_idempotent_rust0 : vdiff_kernel.fuel.start_cleanup cleanup_idempotent_r0
    ⦃ r t => (absFuelResult id r, absLedger t) = (.ok (), cleanup_idempotent_s1) ⦄ := by
  apply spec_mono (fuel_cleanup_refines cleanup_idempotent_r0)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.startCleanup (absLedger cleanup_idempotent_r0) = (.ok (), cleanup_idempotent_s1) := by decide
  exact h.trans hs
def cleanup_idempotent_s2 : Spec.Fuel.Ledger := (Spec.Fuel.startCleanup cleanup_idempotent_s1).2
theorem cleanup_idempotent_step1 : (Spec.Fuel.startCleanup cleanup_idempotent_s1).1 = .ok () := by decide
def cleanup_idempotent_r1 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat cleanup_idempotent_s1.computation (by decide),
    Usize.ofNat cleanup_idempotent_s1.cleanup (by decide),
    Usize.ofNat cleanup_idempotent_s1.grant (by decide),
    cleanup_idempotent_s1.active, cleanup_idempotent_s1.cleaning⟩
theorem cleanup_idempotent_rust1 : vdiff_kernel.fuel.start_cleanup cleanup_idempotent_r1
    ⦃ r t => (absFuelResult id r, absLedger t) = (.ok (), cleanup_idempotent_s2) ⦄ := by
  apply spec_mono (fuel_cleanup_refines cleanup_idempotent_r1)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.startCleanup (absLedger cleanup_idempotent_r1) = (.ok (), cleanup_idempotent_s2) := by decide
  exact h.trans hs
theorem cleanup_idempotent_final : cleanup_idempotent_s2 = ⟨6, 2, 0, false, true⟩ := by decide

def cleanup_clamp_s0 : Spec.Fuel.Ledger := ⟨6, 2, 0, false, false⟩
theorem cleanup_clamp_create : Spec.Fuel.create 8 2 = .ok cleanup_clamp_s0 := by decide
def cleanup_clamp_s1 : Spec.Fuel.Ledger := (Spec.Fuel.startCleanup cleanup_clamp_s0).2
theorem cleanup_clamp_step0 : (Spec.Fuel.startCleanup cleanup_clamp_s0).1 = .ok () := by decide
def cleanup_clamp_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat cleanup_clamp_s0.computation (by decide),
    Usize.ofNat cleanup_clamp_s0.cleanup (by decide),
    Usize.ofNat cleanup_clamp_s0.grant (by decide),
    cleanup_clamp_s0.active, cleanup_clamp_s0.cleaning⟩
theorem cleanup_clamp_rust0 : vdiff_kernel.fuel.start_cleanup cleanup_clamp_r0
    ⦃ r t => (absFuelResult id r, absLedger t) = (.ok (), cleanup_clamp_s1) ⦄ := by
  apply spec_mono (fuel_cleanup_refines cleanup_clamp_r0)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.startCleanup (absLedger cleanup_clamp_r0) = (.ok (), cleanup_clamp_s1) := by decide
  exact h.trans hs
def cleanup_clamp_s2 : Spec.Fuel.Ledger := (Spec.Fuel.reserve cleanup_clamp_s1 6 1).2
theorem cleanup_clamp_step1 : (Spec.Fuel.reserve cleanup_clamp_s1 6 1).1 = .ok 2 := by decide
def cleanup_clamp_r1 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat cleanup_clamp_s1.computation (by decide),
    Usize.ofNat cleanup_clamp_s1.cleanup (by decide),
    Usize.ofNat cleanup_clamp_s1.grant (by decide),
    cleanup_clamp_s1.active, cleanup_clamp_s1.cleaning⟩
theorem cleanup_clamp_rust1 : vdiff_kernel.fuel.reserve cleanup_clamp_r1 6#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.ok 2, cleanup_clamp_s2) ⦄ := by
  apply spec_mono (fuel_reserve_refines cleanup_clamp_r1 6#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger cleanup_clamp_r1) 6 1 = (.ok 2, cleanup_clamp_s2) := by decide
  exact h.trans hs
theorem cleanup_clamp_final : cleanup_clamp_s2 = ⟨6, 2, 2, true, true⟩ := by decide

def cleanup_charge_s0 : Spec.Fuel.Ledger := ⟨6, 2, 0, false, false⟩
theorem cleanup_charge_create : Spec.Fuel.create 8 2 = .ok cleanup_charge_s0 := by decide
def cleanup_charge_s1 : Spec.Fuel.Ledger := (Spec.Fuel.startCleanup cleanup_charge_s0).2
theorem cleanup_charge_step0 : (Spec.Fuel.startCleanup cleanup_charge_s0).1 = .ok () := by decide
def cleanup_charge_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat cleanup_charge_s0.computation (by decide),
    Usize.ofNat cleanup_charge_s0.cleanup (by decide),
    Usize.ofNat cleanup_charge_s0.grant (by decide),
    cleanup_charge_s0.active, cleanup_charge_s0.cleaning⟩
theorem cleanup_charge_rust0 : vdiff_kernel.fuel.start_cleanup cleanup_charge_r0
    ⦃ r t => (absFuelResult id r, absLedger t) = (.ok (), cleanup_charge_s1) ⦄ := by
  apply spec_mono (fuel_cleanup_refines cleanup_charge_r0)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.startCleanup (absLedger cleanup_charge_r0) = (.ok (), cleanup_charge_s1) := by decide
  exact h.trans hs
def cleanup_charge_s2 : Spec.Fuel.Ledger := (Spec.Fuel.reserve cleanup_charge_s1 2 1).2
theorem cleanup_charge_step1 : (Spec.Fuel.reserve cleanup_charge_s1 2 1).1 = .ok 2 := by decide
def cleanup_charge_r1 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat cleanup_charge_s1.computation (by decide),
    Usize.ofNat cleanup_charge_s1.cleanup (by decide),
    Usize.ofNat cleanup_charge_s1.grant (by decide),
    cleanup_charge_s1.active, cleanup_charge_s1.cleaning⟩
theorem cleanup_charge_rust1 : vdiff_kernel.fuel.reserve cleanup_charge_r1 2#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.ok 2, cleanup_charge_s2) ⦄ := by
  apply spec_mono (fuel_reserve_refines cleanup_charge_r1 2#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger cleanup_charge_r1) 2 1 = (.ok 2, cleanup_charge_s2) := by decide
  exact h.trans hs
def cleanup_charge_s3 : Spec.Fuel.Ledger := (Spec.Fuel.settle cleanup_charge_s2 1).2
theorem cleanup_charge_step2 : (Spec.Fuel.settle cleanup_charge_s2 1).1 = .ok () := by decide
def cleanup_charge_r2 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat cleanup_charge_s2.computation (by decide),
    Usize.ofNat cleanup_charge_s2.cleanup (by decide),
    Usize.ofNat cleanup_charge_s2.grant (by decide),
    cleanup_charge_s2.active, cleanup_charge_s2.cleaning⟩
theorem cleanup_charge_rust2 : vdiff_kernel.fuel.settle cleanup_charge_r2 1#usize
    ⦃ r t => (absFuelResult id r, absLedger t) = (.ok (), cleanup_charge_s3) ⦄ := by
  apply spec_mono (fuel_settle_refines cleanup_charge_r2 1#usize (small_valid cleanup_charge_r2 (by unfold Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.settle (absLedger cleanup_charge_r2) 1 = (.ok (), cleanup_charge_s3) := by decide
  exact h.trans hs
theorem cleanup_charge_final : cleanup_charge_s3 = ⟨6, 1, 0, false, true⟩ := by decide

def cleanup_exhausted_s0 : Spec.Fuel.Ledger := ⟨6, 2, 0, false, false⟩
theorem cleanup_exhausted_create : Spec.Fuel.create 8 2 = .ok cleanup_exhausted_s0 := by decide
def cleanup_exhausted_s1 : Spec.Fuel.Ledger := (Spec.Fuel.startCleanup cleanup_exhausted_s0).2
theorem cleanup_exhausted_step0 : (Spec.Fuel.startCleanup cleanup_exhausted_s0).1 = .ok () := by decide
def cleanup_exhausted_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat cleanup_exhausted_s0.computation (by decide),
    Usize.ofNat cleanup_exhausted_s0.cleanup (by decide),
    Usize.ofNat cleanup_exhausted_s0.grant (by decide),
    cleanup_exhausted_s0.active, cleanup_exhausted_s0.cleaning⟩
theorem cleanup_exhausted_rust0 : vdiff_kernel.fuel.start_cleanup cleanup_exhausted_r0
    ⦃ r t => (absFuelResult id r, absLedger t) = (.ok (), cleanup_exhausted_s1) ⦄ := by
  apply spec_mono (fuel_cleanup_refines cleanup_exhausted_r0)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.startCleanup (absLedger cleanup_exhausted_r0) = (.ok (), cleanup_exhausted_s1) := by decide
  exact h.trans hs
def cleanup_exhausted_s2 : Spec.Fuel.Ledger := (Spec.Fuel.reserve cleanup_exhausted_s1 2 1).2
theorem cleanup_exhausted_step1 : (Spec.Fuel.reserve cleanup_exhausted_s1 2 1).1 = .ok 2 := by decide
def cleanup_exhausted_r1 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat cleanup_exhausted_s1.computation (by decide),
    Usize.ofNat cleanup_exhausted_s1.cleanup (by decide),
    Usize.ofNat cleanup_exhausted_s1.grant (by decide),
    cleanup_exhausted_s1.active, cleanup_exhausted_s1.cleaning⟩
theorem cleanup_exhausted_rust1 : vdiff_kernel.fuel.reserve cleanup_exhausted_r1 2#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.ok 2, cleanup_exhausted_s2) ⦄ := by
  apply spec_mono (fuel_reserve_refines cleanup_exhausted_r1 2#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger cleanup_exhausted_r1) 2 1 = (.ok 2, cleanup_exhausted_s2) := by decide
  exact h.trans hs
def cleanup_exhausted_s3 : Spec.Fuel.Ledger := (Spec.Fuel.settle cleanup_exhausted_s2 2).2
theorem cleanup_exhausted_step2 : (Spec.Fuel.settle cleanup_exhausted_s2 2).1 = .ok () := by decide
def cleanup_exhausted_r2 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat cleanup_exhausted_s2.computation (by decide),
    Usize.ofNat cleanup_exhausted_s2.cleanup (by decide),
    Usize.ofNat cleanup_exhausted_s2.grant (by decide),
    cleanup_exhausted_s2.active, cleanup_exhausted_s2.cleaning⟩
theorem cleanup_exhausted_rust2 : vdiff_kernel.fuel.settle cleanup_exhausted_r2 2#usize
    ⦃ r t => (absFuelResult id r, absLedger t) = (.ok (), cleanup_exhausted_s3) ⦄ := by
  apply spec_mono (fuel_settle_refines cleanup_exhausted_r2 2#usize (small_valid cleanup_exhausted_r2 (by unfold Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.settle (absLedger cleanup_exhausted_r2) 2 = (.ok (), cleanup_exhausted_s3) := by decide
  exact h.trans hs
def cleanup_exhausted_s4 : Spec.Fuel.Ledger := (Spec.Fuel.reserve cleanup_exhausted_s3 1 1).2
theorem cleanup_exhausted_step3 : (Spec.Fuel.reserve cleanup_exhausted_s3 1 1).1 = .error .exhausted := by decide
def cleanup_exhausted_r3 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat cleanup_exhausted_s3.computation (by decide),
    Usize.ofNat cleanup_exhausted_s3.cleanup (by decide),
    Usize.ofNat cleanup_exhausted_s3.grant (by decide),
    cleanup_exhausted_s3.active, cleanup_exhausted_s3.cleaning⟩
theorem cleanup_exhausted_rust3 : vdiff_kernel.fuel.reserve cleanup_exhausted_r3 1#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.error .exhausted, cleanup_exhausted_s4) ⦄ := by
  apply spec_mono (fuel_reserve_refines cleanup_exhausted_r3 1#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger cleanup_exhausted_r3) 1 1 = (.error .exhausted, cleanup_exhausted_s4) := by decide
  exact h.trans hs
theorem cleanup_exhausted_final : cleanup_exhausted_s4 = ⟨6, 0, 0, false, true⟩ := by decide

def cleanup_after_work_s0 : Spec.Fuel.Ledger := ⟨6, 2, 0, false, false⟩
theorem cleanup_after_work_create : Spec.Fuel.create 8 2 = .ok cleanup_after_work_s0 := by decide
def cleanup_after_work_s1 : Spec.Fuel.Ledger := (Spec.Fuel.reserve cleanup_after_work_s0 6 1).2
theorem cleanup_after_work_step0 : (Spec.Fuel.reserve cleanup_after_work_s0 6 1).1 = .ok 6 := by decide
def cleanup_after_work_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat cleanup_after_work_s0.computation (by decide),
    Usize.ofNat cleanup_after_work_s0.cleanup (by decide),
    Usize.ofNat cleanup_after_work_s0.grant (by decide),
    cleanup_after_work_s0.active, cleanup_after_work_s0.cleaning⟩
theorem cleanup_after_work_rust0 : vdiff_kernel.fuel.reserve cleanup_after_work_r0 6#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.ok 6, cleanup_after_work_s1) ⦄ := by
  apply spec_mono (fuel_reserve_refines cleanup_after_work_r0 6#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger cleanup_after_work_r0) 6 1 = (.ok 6, cleanup_after_work_s1) := by decide
  exact h.trans hs
def cleanup_after_work_s2 : Spec.Fuel.Ledger := (Spec.Fuel.settle cleanup_after_work_s1 6).2
theorem cleanup_after_work_step1 : (Spec.Fuel.settle cleanup_after_work_s1 6).1 = .ok () := by decide
def cleanup_after_work_r1 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat cleanup_after_work_s1.computation (by decide),
    Usize.ofNat cleanup_after_work_s1.cleanup (by decide),
    Usize.ofNat cleanup_after_work_s1.grant (by decide),
    cleanup_after_work_s1.active, cleanup_after_work_s1.cleaning⟩
theorem cleanup_after_work_rust1 : vdiff_kernel.fuel.settle cleanup_after_work_r1 6#usize
    ⦃ r t => (absFuelResult id r, absLedger t) = (.ok (), cleanup_after_work_s2) ⦄ := by
  apply spec_mono (fuel_settle_refines cleanup_after_work_r1 6#usize (small_valid cleanup_after_work_r1 (by unfold Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.settle (absLedger cleanup_after_work_r1) 6 = (.ok (), cleanup_after_work_s2) := by decide
  exact h.trans hs
def cleanup_after_work_s3 : Spec.Fuel.Ledger := (Spec.Fuel.startCleanup cleanup_after_work_s2).2
theorem cleanup_after_work_step2 : (Spec.Fuel.startCleanup cleanup_after_work_s2).1 = .ok () := by decide
def cleanup_after_work_r2 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat cleanup_after_work_s2.computation (by decide),
    Usize.ofNat cleanup_after_work_s2.cleanup (by decide),
    Usize.ofNat cleanup_after_work_s2.grant (by decide),
    cleanup_after_work_s2.active, cleanup_after_work_s2.cleaning⟩
theorem cleanup_after_work_rust2 : vdiff_kernel.fuel.start_cleanup cleanup_after_work_r2
    ⦃ r t => (absFuelResult id r, absLedger t) = (.ok (), cleanup_after_work_s3) ⦄ := by
  apply spec_mono (fuel_cleanup_refines cleanup_after_work_r2)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.startCleanup (absLedger cleanup_after_work_r2) = (.ok (), cleanup_after_work_s3) := by decide
  exact h.trans hs
def cleanup_after_work_s4 : Spec.Fuel.Ledger := (Spec.Fuel.reserve cleanup_after_work_s3 3 1).2
theorem cleanup_after_work_step3 : (Spec.Fuel.reserve cleanup_after_work_s3 3 1).1 = .ok 2 := by decide
def cleanup_after_work_r3 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat cleanup_after_work_s3.computation (by decide),
    Usize.ofNat cleanup_after_work_s3.cleanup (by decide),
    Usize.ofNat cleanup_after_work_s3.grant (by decide),
    cleanup_after_work_s3.active, cleanup_after_work_s3.cleaning⟩
theorem cleanup_after_work_rust3 : vdiff_kernel.fuel.reserve cleanup_after_work_r3 3#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.ok 2, cleanup_after_work_s4) ⦄ := by
  apply spec_mono (fuel_reserve_refines cleanup_after_work_r3 3#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger cleanup_after_work_r3) 3 1 = (.ok 2, cleanup_after_work_s4) := by decide
  exact h.trans hs
def cleanup_after_work_s5 : Spec.Fuel.Ledger := (Spec.Fuel.settle cleanup_after_work_s4 2).2
theorem cleanup_after_work_step4 : (Spec.Fuel.settle cleanup_after_work_s4 2).1 = .ok () := by decide
def cleanup_after_work_r4 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat cleanup_after_work_s4.computation (by decide),
    Usize.ofNat cleanup_after_work_s4.cleanup (by decide),
    Usize.ofNat cleanup_after_work_s4.grant (by decide),
    cleanup_after_work_s4.active, cleanup_after_work_s4.cleaning⟩
theorem cleanup_after_work_rust4 : vdiff_kernel.fuel.settle cleanup_after_work_r4 2#usize
    ⦃ r t => (absFuelResult id r, absLedger t) = (.ok (), cleanup_after_work_s5) ⦄ := by
  apply spec_mono (fuel_settle_refines cleanup_after_work_r4 2#usize (small_valid cleanup_after_work_r4 (by unfold Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.settle (absLedger cleanup_after_work_r4) 2 = (.ok (), cleanup_after_work_s5) := by decide
  exact h.trans hs
theorem cleanup_after_work_final : cleanup_after_work_s5 = ⟨0, 0, 0, false, true⟩ := by decide

def fault_recovery_s0 : Spec.Fuel.Ledger := ⟨6, 2, 0, false, false⟩
theorem fault_recovery_create : Spec.Fuel.create 8 2 = .ok fault_recovery_s0 := by decide
def fault_recovery_s1 : Spec.Fuel.Ledger := (Spec.Fuel.reserve fault_recovery_s0 6 1).2
theorem fault_recovery_step0 : (Spec.Fuel.reserve fault_recovery_s0 6 1).1 = .ok 6 := by decide
def fault_recovery_r0 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat fault_recovery_s0.computation (by decide),
    Usize.ofNat fault_recovery_s0.cleanup (by decide),
    Usize.ofNat fault_recovery_s0.grant (by decide),
    fault_recovery_s0.active, fault_recovery_s0.cleaning⟩
theorem fault_recovery_rust0 : vdiff_kernel.fuel.reserve fault_recovery_r0 6#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.ok 6, fault_recovery_s1) ⦄ := by
  apply spec_mono (fuel_reserve_refines fault_recovery_r0 6#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger fault_recovery_r0) 6 1 = (.ok 6, fault_recovery_s1) := by decide
  exact h.trans hs
def fault_recovery_s2 : Spec.Fuel.Ledger := (Spec.Fuel.settle fault_recovery_s1 7).2
theorem fault_recovery_step1 : (Spec.Fuel.settle fault_recovery_s1 7).1 = .error .overreported := by decide
def fault_recovery_r1 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat fault_recovery_s1.computation (by decide),
    Usize.ofNat fault_recovery_s1.cleanup (by decide),
    Usize.ofNat fault_recovery_s1.grant (by decide),
    fault_recovery_s1.active, fault_recovery_s1.cleaning⟩
theorem fault_recovery_rust1 : vdiff_kernel.fuel.settle fault_recovery_r1 7#usize
    ⦃ r t => (absFuelResult id r, absLedger t) = (.error .overreported, fault_recovery_s2) ⦄ := by
  apply spec_mono (fuel_settle_refines fault_recovery_r1 7#usize (small_valid fault_recovery_r1 (by unfold Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.settle (absLedger fault_recovery_r1) 7 = (.error .overreported, fault_recovery_s2) := by decide
  exact h.trans hs
def fault_recovery_s3 : Spec.Fuel.Ledger := (Spec.Fuel.settle fault_recovery_s2 6).2
theorem fault_recovery_step2 : (Spec.Fuel.settle fault_recovery_s2 6).1 = .ok () := by decide
def fault_recovery_r2 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat fault_recovery_s2.computation (by decide),
    Usize.ofNat fault_recovery_s2.cleanup (by decide),
    Usize.ofNat fault_recovery_s2.grant (by decide),
    fault_recovery_s2.active, fault_recovery_s2.cleaning⟩
theorem fault_recovery_rust2 : vdiff_kernel.fuel.settle fault_recovery_r2 6#usize
    ⦃ r t => (absFuelResult id r, absLedger t) = (.ok (), fault_recovery_s3) ⦄ := by
  apply spec_mono (fuel_settle_refines fault_recovery_r2 6#usize (small_valid fault_recovery_r2 (by unfold Spec.Fuel.Valid Spec.Fuel.potential Spec.Fuel.balance; decide)))
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.settle (absLedger fault_recovery_r2) 6 = (.ok (), fault_recovery_s3) := by decide
  exact h.trans hs
def fault_recovery_s4 : Spec.Fuel.Ledger := (Spec.Fuel.startCleanup fault_recovery_s3).2
theorem fault_recovery_step3 : (Spec.Fuel.startCleanup fault_recovery_s3).1 = .ok () := by decide
def fault_recovery_r3 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat fault_recovery_s3.computation (by decide),
    Usize.ofNat fault_recovery_s3.cleanup (by decide),
    Usize.ofNat fault_recovery_s3.grant (by decide),
    fault_recovery_s3.active, fault_recovery_s3.cleaning⟩
theorem fault_recovery_rust3 : vdiff_kernel.fuel.start_cleanup fault_recovery_r3
    ⦃ r t => (absFuelResult id r, absLedger t) = (.ok (), fault_recovery_s4) ⦄ := by
  apply spec_mono (fuel_cleanup_refines fault_recovery_r3)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.startCleanup (absLedger fault_recovery_r3) = (.ok (), fault_recovery_s4) := by decide
  exact h.trans hs
def fault_recovery_s5 : Spec.Fuel.Ledger := (Spec.Fuel.reserve fault_recovery_s4 2 1).2
theorem fault_recovery_step4 : (Spec.Fuel.reserve fault_recovery_s4 2 1).1 = .ok 2 := by decide
def fault_recovery_r4 : vdiff_kernel.fuel.Ledger :=
  ⟨Usize.ofNat fault_recovery_s4.computation (by decide),
    Usize.ofNat fault_recovery_s4.cleanup (by decide),
    Usize.ofNat fault_recovery_s4.grant (by decide),
    fault_recovery_s4.active, fault_recovery_s4.cleaning⟩
theorem fault_recovery_rust4 : vdiff_kernel.fuel.reserve fault_recovery_r4 2#usize 1#usize
    ⦃ r t => (absFuelResult (·.val) r, absLedger t) = (.ok 2, fault_recovery_s5) ⦄ := by
  apply spec_mono (fuel_reserve_refines fault_recovery_r4 2#usize 1#usize)
  rintro ⟨r, t⟩ h
  have hs : Spec.Fuel.reserve (absLedger fault_recovery_r4) 2 1 = (.ok 2, fault_recovery_s5) := by decide
  exact h.trans hs
theorem fault_recovery_final : fault_recovery_s5 = ⟨0, 2, 2, true, true⟩ := by decide

def max_total_s0 : Spec.Fuel.Ledger := ⟨18446744073709551614, 1, 0, false, false⟩
theorem max_total_create : Spec.Fuel.create 18446744073709551615 1 = .ok max_total_s0 := by decide
def max_total_s1 : Spec.Fuel.Ledger := (Spec.Fuel.reserve max_total_s0 18446744073709551615 1).2
theorem max_total_step0 : (Spec.Fuel.reserve max_total_s0 18446744073709551615 1).1 = .ok 18446744073709551614 := by decide
def max_total_s2 : Spec.Fuel.Ledger := (Spec.Fuel.settle max_total_s1 18446744073709551614).2
theorem max_total_step1 : (Spec.Fuel.settle max_total_s1 18446744073709551614).1 = .ok () := by decide
def max_total_s3 : Spec.Fuel.Ledger := (Spec.Fuel.startCleanup max_total_s2).2
theorem max_total_step2 : (Spec.Fuel.startCleanup max_total_s2).1 = .ok () := by decide
def max_total_s4 : Spec.Fuel.Ledger := (Spec.Fuel.reserve max_total_s3 18446744073709551615 1).2
theorem max_total_step3 : (Spec.Fuel.reserve max_total_s3 18446744073709551615 1).1 = .ok 1 := by decide
def max_total_s5 : Spec.Fuel.Ledger := (Spec.Fuel.settle max_total_s4 1).2
theorem max_total_step4 : (Spec.Fuel.settle max_total_s4 1).1 = .ok () := by decide
theorem max_total_final : max_total_s5 = ⟨0, 0, 0, false, true⟩ := by decide

def max_cleanup_s0 : Spec.Fuel.Ledger := ⟨0, 18446744073709551615, 0, false, false⟩
theorem max_cleanup_create : Spec.Fuel.create 18446744073709551615 18446744073709551615 = .ok max_cleanup_s0 := by decide
def max_cleanup_s1 : Spec.Fuel.Ledger := (Spec.Fuel.reserve max_cleanup_s0 1 1).2
theorem max_cleanup_step0 : (Spec.Fuel.reserve max_cleanup_s0 1 1).1 = .error .exhausted := by decide
def max_cleanup_s2 : Spec.Fuel.Ledger := (Spec.Fuel.startCleanup max_cleanup_s1).2
theorem max_cleanup_step1 : (Spec.Fuel.startCleanup max_cleanup_s1).1 = .ok () := by decide
def max_cleanup_s3 : Spec.Fuel.Ledger := (Spec.Fuel.reserve max_cleanup_s2 18446744073709551615 18446744073709551615).2
theorem max_cleanup_step2 : (Spec.Fuel.reserve max_cleanup_s2 18446744073709551615 18446744073709551615).1 = .ok 18446744073709551615 := by decide
def max_cleanup_s4 : Spec.Fuel.Ledger := (Spec.Fuel.settle max_cleanup_s3 18446744073709551615).2
theorem max_cleanup_step3 : (Spec.Fuel.settle max_cleanup_s3 18446744073709551615).1 = .ok () := by decide
theorem max_cleanup_final : max_cleanup_s4 = ⟨0, 0, 0, false, true⟩ := by decide

theorem max_rejection_spec : Spec.Fuel.create 18446744073709551614 18446744073709551615 = .error .cleanupLimit := by decide

end VerifiedDiff.FuelFixtures
