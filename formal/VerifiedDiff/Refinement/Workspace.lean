import VerifiedDiff.Refinement.Admission
import VerifiedDiff.Proofs.Workspace

open Aeneas Aeneas.Std Result WP
open VerifiedDiffRust VerifiedDiffRust.vdiff_kernel

namespace VerifiedDiff.Refinement

@[step] theorem buffer_bytes_refines (count size allocation : Usize) :
    workspace.buffer_bytes count size allocation ⦃ r => absStorageResult (·.val) r =
      Spec.Workspace.bufferBytes Usize.max allocation.val count.val size.val ⦄ := by
  unfold workspace.buffer_bytes
  split
  · have hs : 0 < size.val := by scalar_tac
    let* ⟨ q, q_post ⟩ ← Usize.div_spec
    split
    · rename_i hgt
      have hlt : q.val < count.val := by scalar_tac
      rw [q_post, Nat.div_lt_iff_lt_mul hs] at hlt
      simp [WP.spec_ok, absStorageResult, absStorageError, Spec.Workspace.bufferBytes, hlt]
    · have hle : count.val ≤ Usize.max / size.val := by scalar_tac
      have hmul : count.val * size.val ≤ Usize.max :=
        (Nat.mul_le_mul_right _ hle).trans (Nat.div_mul_le_self _ _)
      step*
      all_goals simp_all [absStorageResult, absStorageError, Spec.Workspace.bufferBytes]
      all_goals try split_ifs
      all_goals try simp_all
      all_goals scalar_tac
  · have hs : size.val = 0 := by scalar_tac
    step*
    all_goals simp_all [absStorageResult, absStorageError, Spec.Workspace.bufferBytes]
    all_goals scalar_tac

set_option maxHeartbeats 2000000 in
@[step] theorem reference_storage_refines (n m : Usize)
    (layout : vdiff_contracts.workspace.WorkspaceLayout)
    (limits : vdiff_contracts.workspace.WorkspaceLimits) :
    workspace.reference_storage n m layout limits ⦃ r => absStorageResult absReferenceStorage r =
      Spec.Workspace.referenceStorage Usize.max (absWorkspaceLayout layout)
        (absWorkspaceLimits limits) n.val m.val ⦄ := by
  unfold workspace.reference_storage
  step*
  all_goals simp_all [Spec.Workspace.referenceStorage, Spec.Admission.referenceCells,
    absWorkspaceResult, absWorkspaceError, absStorageResult, absStorageError,
    absWorkspaceLayout, absWorkspaceLimits, absReferenceStorage, Spec.Workspace.required,
    Bind.bind, Except.bind]
  all_goals try (split at cf_post <;> simp_all)
  all_goals try (split at cf1_post <;> simp_all)
  all_goals try simp_all [Spec.Workspace.bufferBytes]
  all_goals try split_ifs at *
  all_goals try simp_all
  all_goals try split_ifs
  all_goals try simp_all
  all_goals scalar_tac

end VerifiedDiff.Refinement
