-- Generated from conformance/admission.tsv by tools/fixtures.py.
import VerifiedDiff.Public

open Aeneas Aeneas.Std Result WP VerifiedDiffRust
open VerifiedDiff VerifiedDiff.Refinement

namespace VerifiedDiff.AdmissionFixtures

theorem empty_spec : Spec.Admission.referenceCells 18446744073709551615 1
    0 0 = .ok 1 := by decide

theorem empty_rust : vdiff_kernel.admission.reference_cells 0#usize 0#usize 1#usize
    ⦃ r => absWorkspaceResult (·.val) r = .ok 1 ⦄ := by
  apply spec_mono (reference_cells_refines 0#usize 0#usize 1#usize)
  intro r h
  have hs : Spec.Admission.referenceCells Usize.max 1 0 0 = .ok 1 := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    unfold Spec.Admission.referenceCells Spec.cells
    norm_num
    omega
  exact h.trans hs

theorem empty_zero_limit_spec : Spec.Admission.referenceCells 18446744073709551615 0
    0 0 = .error .cellLimit := by decide

theorem empty_zero_limit_rust : vdiff_kernel.admission.reference_cells 0#usize 0#usize 0#usize
    ⦃ r => absWorkspaceResult (·.val) r = .error .cellLimit ⦄ := by
  apply spec_mono (reference_cells_refines 0#usize 0#usize 0#usize)
  intro r h
  have hs : Spec.Admission.referenceCells Usize.max 0 0 0 = .error .cellLimit := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    unfold Spec.Admission.referenceCells Spec.cells
    norm_num
    omega
  exact h.trans hs

theorem nonempty_exact_spec : Spec.Admission.referenceCells 18446744073709551615 12
    2 3 = .ok 12 := by decide

theorem nonempty_exact_rust : vdiff_kernel.admission.reference_cells 2#usize 3#usize 12#usize
    ⦃ r => absWorkspaceResult (·.val) r = .ok 12 ⦄ := by
  apply spec_mono (reference_cells_refines 2#usize 3#usize 12#usize)
  intro r h
  have hs : Spec.Admission.referenceCells Usize.max 12 2 3 = .ok 12 := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    unfold Spec.Admission.referenceCells Spec.cells
    norm_num
    omega
  exact h.trans hs

theorem nonempty_below_spec : Spec.Admission.referenceCells 18446744073709551615 11
    2 3 = .error .cellLimit := by decide

theorem nonempty_below_rust : vdiff_kernel.admission.reference_cells 2#usize 3#usize 11#usize
    ⦃ r => absWorkspaceResult (·.val) r = .error .cellLimit ⦄ := by
  apply spec_mono (reference_cells_refines 2#usize 3#usize 11#usize)
  intro r h
  have hs : Spec.Admission.referenceCells Usize.max 11 2 3 = .error .cellLimit := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    unfold Spec.Admission.referenceCells Spec.cells
    norm_num
    omega
  exact h.trans hs

theorem nonempty_above_spec : Spec.Admission.referenceCells 18446744073709551615 13
    2 3 = .ok 12 := by decide

theorem nonempty_above_rust : vdiff_kernel.admission.reference_cells 2#usize 3#usize 13#usize
    ⦃ r => absWorkspaceResult (·.val) r = .ok 12 ⦄ := by
  apply spec_mono (reference_cells_refines 2#usize 3#usize 13#usize)
  intro r h
  have hs : Spec.Admission.referenceCells Usize.max 13 2 3 = .ok 12 := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    unfold Spec.Admission.referenceCells Spec.cells
    norm_num
    omega
  exact h.trans hs

theorem insert_only_spec : Spec.Admission.referenceCells 18446744073709551615 8
    0 7 = .ok 8 := by decide

theorem insert_only_rust : vdiff_kernel.admission.reference_cells 0#usize 7#usize 8#usize
    ⦃ r => absWorkspaceResult (·.val) r = .ok 8 ⦄ := by
  apply spec_mono (reference_cells_refines 0#usize 7#usize 8#usize)
  intro r h
  have hs : Spec.Admission.referenceCells Usize.max 8 0 7 = .ok 8 := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    unfold Spec.Admission.referenceCells Spec.cells
    norm_num
    omega
  exact h.trans hs

theorem delete_only_spec : Spec.Admission.referenceCells 18446744073709551615 8
    7 0 = .ok 8 := by decide

theorem delete_only_rust : vdiff_kernel.admission.reference_cells 7#usize 0#usize 8#usize
    ⦃ r => absWorkspaceResult (·.val) r = .ok 8 ⦄ := by
  apply spec_mono (reference_cells_refines 7#usize 0#usize 8#usize)
  intro r h
  have hs : Spec.Admission.referenceCells Usize.max 8 7 0 = .ok 8 := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    unfold Spec.Admission.referenceCells Spec.cells
    norm_num
    omega
  exact h.trans hs

theorem insert_limit_spec : Spec.Admission.referenceCells 18446744073709551615 7
    0 7 = .error .cellLimit := by decide

theorem insert_limit_rust : vdiff_kernel.admission.reference_cells 0#usize 7#usize 7#usize
    ⦃ r => absWorkspaceResult (·.val) r = .error .cellLimit ⦄ := by
  apply spec_mono (reference_cells_refines 0#usize 7#usize 7#usize)
  intro r h
  have hs : Spec.Admission.referenceCells Usize.max 7 0 7 = .error .cellLimit := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    unfold Spec.Admission.referenceCells Spec.cells
    norm_num
    omega
  exact h.trans hs

theorem asymmetric_spec : Spec.Admission.referenceCells 18446744073709551615 28
    3 6 = .ok 28 := by decide

theorem asymmetric_rust : vdiff_kernel.admission.reference_cells 3#usize 6#usize 28#usize
    ⦃ r => absWorkspaceResult (·.val) r = .ok 28 ⦄ := by
  apply spec_mono (reference_cells_refines 3#usize 6#usize 28#usize)
  intro r h
  have hs : Spec.Admission.referenceCells Usize.max 28 3 6 = .ok 28 := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    unfold Spec.Admission.referenceCells Spec.cells
    norm_num
    omega
  exact h.trans hs

theorem zero_limit_spec : Spec.Admission.referenceCells 18446744073709551615 0
    5 9 = .error .cellLimit := by decide

theorem zero_limit_rust : vdiff_kernel.admission.reference_cells 5#usize 9#usize 0#usize
    ⦃ r => absWorkspaceResult (·.val) r = .error .cellLimit ⦄ := by
  apply spec_mono (reference_cells_refines 5#usize 9#usize 0#usize)
  intro r h
  have hs : Spec.Admission.referenceCells Usize.max 0 5 9 = .error .cellLimit := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    unfold Spec.Admission.referenceCells Spec.cells
    norm_num
    omega
  exact h.trans hs

theorem maximum_count_spec : Spec.Admission.referenceCells 18446744073709551615 18446744073709551615
    18446744073709551614 0 = .ok 18446744073709551615 := by decide

theorem maximum_count_short_spec : Spec.Admission.referenceCells 18446744073709551615 18446744073709551614
    18446744073709551614 0 = .error .cellLimit := by decide

theorem maximum_count_transposed_spec : Spec.Admission.referenceCells 18446744073709551615 18446744073709551615
    0 18446744073709551614 = .ok 18446744073709551615 := by decide

theorem successor_source_spec : Spec.Admission.referenceCells 18446744073709551615 18446744073709551615
    18446744073709551615 0 = .error .sizeOverflow := by decide

theorem successor_target_spec : Spec.Admission.referenceCells 18446744073709551615 18446744073709551615
    0 18446744073709551615 = .error .sizeOverflow := by decide

theorem product_overflow_spec : Spec.Admission.referenceCells 18446744073709551615 18446744073709551615
    18446744073709551614 1 = .error .sizeOverflow := by decide

theorem product_overflow_transposed_spec : Spec.Admission.referenceCells 18446744073709551615 18446744073709551615
    1 18446744073709551614 = .error .sizeOverflow := by decide

theorem overflow_before_limit_spec : Spec.Admission.referenceCells 18446744073709551615 0
    18446744073709551615 0 = .error .sizeOverflow := by decide

theorem product_before_limit_spec : Spec.Admission.referenceCells 18446744073709551615 0
    18446744073709551614 1 = .error .sizeOverflow := by decide

theorem both_max_spec : Spec.Admission.referenceCells 18446744073709551615 18446744073709551615
    18446744073709551615 18446744073709551615 = .error .sizeOverflow := by decide

end VerifiedDiff.AdmissionFixtures
