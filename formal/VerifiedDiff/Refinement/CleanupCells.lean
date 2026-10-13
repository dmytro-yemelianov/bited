import VerifiedDiff.Generated.VdiffVerify
import VerifiedDiff.Proofs.Cleanup

open Aeneas Aeneas.Std Result WP
open VerifiedDiffRust.vdiff_kernel VerifiedDiffRust

/-! Refinement of the reference-table cleanup scan (ADR 0024). It is the byte scan of
    `Refinement/Cleanup` over `Usize` cells, with the same specification. -/

namespace VerifiedDiff.Refinement

/-- One scan loop: zeroes positions from the cursor up to the loop end, which
    the grant or the buffer length determines, and reports the work used. -/
theorem scrub_cells_loop_spec (buf : Slice Usize) (grant i used : Usize) :
    vdiff_kernel.cleanup_cells.scrub_cells_loop buf grant i used ⦃ x =>
      x.1.val.map (·.val) = VerifiedDiff.Spec.Cleanup.zeroRange (buf.val.map (·.val)) i.val
          (VerifiedDiff.Spec.Cleanup.loopEnd buf.val.length grant.val i.val used.val) ∧
      x.2.1.val = VerifiedDiff.Spec.Cleanup.loopEnd buf.val.length grant.val i.val used.val ∧
      x.2.2.val = used.val +
          (VerifiedDiff.Spec.Cleanup.loopEnd buf.val.length grant.val i.val used.val - i.val) ⦄ := by
  unfold vdiff_kernel.cleanup_cells.scrub_cells_loop
  dsimp only
  split
  · rename_i hlt
    split
    · rename_i hu
      have hi : i.val < buf.val.length := by scalar_tac
      have hu' : used.val < grant.val := by scalar_tac
      apply WP.spec_bind (Slice.update_spec buf i 0#usize hi)
      rintro s hs
      step as ⟨i2, hi2⟩
      step as ⟨used1, hused1⟩
      apply spec_mono (scrub_cells_loop_spec s grant i2 used1)
      rintro x ⟨h1, h2, h3⟩
      have hsL : s.val.map (·.val) = (buf.val.map (·.val)).set i.val 0 := by
        rw [hs, Slice.set_val_eq, List.map_set]
        simp
      have hslen : s.val.length = buf.val.length := by
        rw [hs, Slice.set_val_eq]
        simp
      have hgt : i.val < VerifiedDiff.Spec.Cleanup.loopEnd buf.val.length grant.val i.val used.val :=
        VerifiedDiff.Spec.Cleanup.loopEnd_gt _ _ _ _ hi hu'
      have hstep := VerifiedDiff.Spec.Cleanup.loopEnd_step buf.val.length grant.val i.val used.val hi hu'
      rw [hslen, hi2, hused1, hstep, hsL] at h1
      rw [hslen, hi2, hused1, hstep] at h2 h3
      have hi' : i.val < (buf.val.map (·.val)).length := by simpa using hi
      refine ⟨?_, h2, ?_⟩
      · rw [h1, VerifiedDiff.Spec.Cleanup.zeroRange_set _ _ _ hgt hi']
      · rw [h3]
        omega
    · rename_i hu
      have hd : VerifiedDiff.Spec.Cleanup.loopEnd buf.val.length grant.val i.val used.val = i.val :=
        VerifiedDiff.Spec.Cleanup.loopEnd_done _ _ _ _ (Or.inr (by scalar_tac))
      simp only [WP.spec_ok]
      rw [hd, VerifiedDiff.Spec.Cleanup.zeroRange_self]
      simp
  · rename_i hge
    have hd : VerifiedDiff.Spec.Cleanup.loopEnd buf.val.length grant.val i.val used.val = i.val :=
      VerifiedDiff.Spec.Cleanup.loopEnd_done _ _ _ _ (Or.inl (by scalar_tac))
    simp only [WP.spec_ok]
    rw [hd, VerifiedDiff.Spec.Cleanup.zeroRange_self]
    simp
termination_by buf.val.length - i.val
decreasing_by all_goals (first | omega | scalar_decr_tac)

/-- One scan step refines the specification step: the buffer, the work used and
    the cursor are the specification's. -/
theorem scrub_cells_spec (buf : Slice Usize) (next grant : Usize) :
    vdiff_kernel.cleanup_cells.scrub_cells buf next grant ⦃ x =>
      x.2.val.map (·.val) =
          (VerifiedDiff.Spec.Cleanup.scrub (buf.val.map (·.val)) next.val grant.val).1 ∧
      x.1.1.val = (VerifiedDiff.Spec.Cleanup.scrub (buf.val.map (·.val)) next.val grant.val).2.1 ∧
      x.1.2.val = (VerifiedDiff.Spec.Cleanup.scrub (buf.val.map (·.val)) next.val grant.val).2.2 ⦄ := by
  unfold vdiff_kernel.cleanup_cells.scrub_cells
  apply WP.spec_bind (scrub_cells_loop_spec buf grant next 0#usize)
  rintro ⟨b, i', u⟩ ⟨h1, h2, h3⟩
  step*
  unfold VerifiedDiff.Spec.Cleanup.scrub
  simp only [List.length_map, VerifiedDiff.Spec.Cleanup.stop_eq_loopEnd]
  refine ⟨h1, ?_, h2⟩
  rw [h3]
  simp

/-- The scan step refines the specification step and stays within its grant and
    the bytes remaining. -/
theorem scrub_cells_refines (buf : Slice Usize) (next grant : Usize) :
    vdiff_kernel.cleanup_cells.scrub_cells buf next grant ⦃ x =>
      x.2.val.map (·.val) =
          (VerifiedDiff.Spec.Cleanup.scrub (buf.val.map (·.val)) next.val grant.val).1 ∧
      x.1.1.val = (VerifiedDiff.Spec.Cleanup.scrub (buf.val.map (·.val)) next.val grant.val).2.1 ∧
      x.1.2.val = (VerifiedDiff.Spec.Cleanup.scrub (buf.val.map (·.val)) next.val grant.val).2.2 ∧
      x.1.1.val ≤ grant.val ∧ x.1.1.val ≤ buf.val.length - next.val ⦄ := by
  apply spec_mono (scrub_cells_spec buf next grant)
  rintro x ⟨h1, h2, h3⟩
  have hb := VerifiedDiff.Spec.Cleanup.scrub_bounded (buf.val.map (·.val)) next.val grant.val
  simp only [List.length_map] at hb
  exact ⟨h1, h2, h3, by rw [h2]; exact hb.1, by rw [h2]; exact hb.2⟩

end VerifiedDiff.Refinement
