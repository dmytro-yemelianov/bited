import VerifiedDiff.Refinement.Abstraction
import VerifiedDiff.Proofs.Admission

open Aeneas Aeneas.Std Result WP
open VerifiedDiffRust VerifiedDiffRust.vdiff_kernel

namespace VerifiedDiff.Refinement

/-- Total admission correspondence, including representation/quota precedence. -/
@[step] theorem reference_cells_refines (n m limit : Usize) :
    admission.reference_cells n m limit ⦃ r => absWorkspaceResult (·.val) r =
      Spec.Admission.referenceCells Usize.max limit.val n.val m.val ⦄ := by
  unfold admission.reference_cells
  have hmax : core.num.Usize.MAX.val = Usize.max := by simp
  split
  · rename_i h
    have hn : n.val = Usize.max := by rw [h, hmax]
    have hover : Usize.max < Spec.cells n.val m.val := by
      unfold Spec.cells; rw [hn]; nlinarith
    simp [WP.spec_ok, absWorkspaceResult, absWorkspaceError, Spec.Admission.referenceCells, hover]
  · split
    · rename_i _ h
      have hm : m.val = Usize.max := by rw [h, hmax]
      have hover : Usize.max < Spec.cells n.val m.val := by
        unfold Spec.cells; rw [hm]; nlinarith
      simp [WP.spec_ok, absWorkspaceResult, absWorkspaceError, Spec.Admission.referenceCells, hover]
    · rename_i hn hm
      have hn' : n.val < Usize.max := by
        have : n.val ≠ Usize.max := fun h => hn (UScalar.eq_of_val_eq (by rw [h, hmax]))
        scalar_tac
      have hm' : m.val < Usize.max := by
        have : m.val ≠ Usize.max := fun h => hm (UScalar.eq_of_val_eq (by rw [h, hmax]))
        scalar_tac
      let* ⟨ rows, rows_post ⟩ ← Usize.add_spec
      let* ⟨ width, width_post ⟩ ← Usize.add_spec
      let* ⟨ q, q_post ⟩ ← Usize.div_spec
      split
      · rename_i hgt
        have hlt : q.val < rows.val := by scalar_tac
        rw [q_post, Nat.div_lt_iff_lt_mul (by omega)] at hlt
        have hover : Usize.max < Spec.cells n.val m.val := by
          unfold Spec.cells; rw [← rows_post, ← width_post]; exact hlt
        simp [WP.spec_ok, absWorkspaceResult, absWorkspaceError, Spec.Admission.referenceCells, hover]
      · rename_i hle
        have hle' : rows.val ≤ Usize.max / width.val := by
          have : rows.val ≤ q.val := by scalar_tac
          rwa [q_post] at this
        have hmul : rows.val * width.val ≤ Usize.max :=
          (Nat.mul_le_mul_right _ hle').trans (Nat.div_mul_le_self _ _)
        have hfits : Spec.cells n.val m.val ≤ Usize.max := by
          unfold Spec.cells; rw [← rows_post, ← width_post]; exact hmul
        let* ⟨ count, count_post ⟩ ← Usize.mul_spec
        have hcount : count.val = Spec.cells n.val m.val := by
          rw [count_post, rows_post, width_post]; rfl
        step*
        all_goals simp_all [absWorkspaceResult, absWorkspaceError, Spec.Admission.referenceCells]
        all_goals try split_ifs
        all_goals try simp_all
        all_goals scalar_tac

end VerifiedDiff.Refinement
