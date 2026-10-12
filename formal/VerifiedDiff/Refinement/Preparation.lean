import VerifiedDiff.Refinement.Initialization
import VerifiedDiff.Refinement.SlicedDiff
import VerifiedDiff.Refinement.Fuel

open Aeneas Aeneas.Std Result WP VerifiedDiffRust.vdiff_engine VerifiedDiffRust

namespace VerifiedDiff.Refinement

/-- A bounded report settles successfully against the same active grant. -/
theorem fuel_settle_report (ledger : vdiff_kernel.fuel.Ledger) (used : Usize)
    (hv : Spec.Fuel.Valid Usize.max (absLedger ledger))
    (ha : ledger.active = true) (hb : used.val ≤ ledger.grant.val) :
    vdiff_kernel.fuel.settle ledger used ⦃ result next => SettledReport ledger next used result ⦄ := by
  apply spec_mono (fuel_settle_refines ledger used hv)
  rintro ⟨result, next⟩ he
  have hex : result = .Ok () := by
    cases result with
    | Ok u => cases u; rfl
    | Err e =>
      have hp := congrArg Prod.fst he
      simp [absFuelResult, Spec.Fuel.settle, absLedger, ha, Nat.not_lt.mpr hb] at hp
  have hh : Spec.Fuel.settle (absLedger ledger) used.val =
      (.ok (), absLedger next) := by simpa [hex, absFuelResult] using he.symm
  have valid := Spec.Fuel.settle_valid (absLedger ledger) used.val Usize.max hv
  rw [hh] at valid
  have charges := Spec.Fuel.settle_charges (absLedger ledger) used.val Usize.max
    (absLedger next) hv hh
  exact ⟨hex, valid.1, charges.1, charges.2.1, charges.2.2.1, charges.2.2.2.1,
    fun h => UScalar.eq_of_val_eq (charges.2.2.2.2.1 h),
    fun h => UScalar.eq_of_val_eq (charges.2.2.2.2.2 h)⟩

/-- Compose the actual DP call with settlement of its own returned report. -/
theorem sliced_settlement_bridge (ledger : vdiff_kernel.fuel.Ledger)
    (s : sliced.Session) (a : Spec.SlicedDiff.State) (grant : Usize)
    (hs : SessionRel s a) (hv : Spec.Fuel.Valid Usize.max (absLedger ledger))
    (ha : ledger.active = true) (hg : ledger.grant = grant) :
    sliced.advance s grant ⦃ r _ =>
      vdiff_kernel.fuel.settle ledger r.1.work_used ⦃ result next =>
        SettledReport ledger next r.1.work_used result ⦄ ⦄ := by
  apply spec_mono (sliced_advance_refines s a grant hs)
  rintro ⟨⟨report, session⟩, back⟩ ⟨_, _, _, hwork, _⟩
  exact fuel_settle_report ledger report.work_used hv ha (by simpa [hg] using hwork)

/-- The same bridge for the initializer, retaining its explicit provider
    correspondence/termination premise. -/
theorem initialization_settlement_bridge {S Storage : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) (abstract : S → Storage)
    (perform : Spec.Initialization.Action → Storage → Bool × Storage)
    (hp : InitializationSinkSpec inst abstract perform)
    (ledger : vdiff_kernel.fuel.Ledger) (s : vdiff_kernel.initialization.Initialization)
    (sink : S) (grant : Usize) (hv : Spec.Fuel.Valid Usize.max (absLedger ledger))
    (ha : ledger.active = true) (hg : ledger.grant = grant) :
    vdiff_kernel.initialization.advance inst s sink grant ⦃ report _ _ =>
      vdiff_kernel.fuel.settle ledger report.work_used ⦃ result next =>
        SettledReport ledger next report.work_used result ⦄ ⦄ := by
  apply spec_mono (initialization_advance_refines inst abstract perform hp s sink grant)
  rintro ⟨report, t, next⟩ ⟨_, _, hwork, _⟩
  exact fuel_settle_report ledger report.work_used hv ha (by simpa [hg] using hwork)

end VerifiedDiff.Refinement
