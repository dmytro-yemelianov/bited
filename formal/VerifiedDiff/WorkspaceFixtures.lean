-- Generated from conformance/workspace.tsv by tools/fixtures.py.
import VerifiedDiff.Public

open Aeneas Aeneas.Std Result WP VerifiedDiffRust
open VerifiedDiff VerifiedDiff.Refinement

namespace VerifiedDiff.WorkspaceFixtures

theorem empty_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨8, 16, 8⟩ ⟨1, 0, 8⟩ 0 0 = .ok ⟨1, 0, 8⟩ := by decide

theorem empty_rust : vdiff_kernel.workspace.reference_storage 0#usize 0#usize
    ⟨8#usize, 16#usize, 8#usize⟩ ⟨1#usize, 0#usize, 8#usize⟩ ⦃ r => absStorageResult absReferenceStorage r = .ok ⟨1, 0, 8⟩ ⦄ := by
  apply spec_mono (reference_storage_refines 0#usize 0#usize ⟨8#usize, 16#usize, 8#usize⟩ ⟨1#usize, 0#usize, 8#usize⟩)
  intro r h
  have hs : Spec.Workspace.referenceStorage Usize.max ⟨8, 16, 8⟩ ⟨1, 0, 8⟩ 0 0 = .ok ⟨1, 0, 8⟩ := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    norm_num [Spec.Workspace.referenceStorage, Spec.Workspace.bufferBytes,
      Spec.Workspace.required, Spec.cells, Bind.bind, Except.bind, show ¬Usize.max < 0 by omega, show ¬Usize.max < 1 by omega, show ¬Usize.max < 8 by omega]
  exact h.trans hs

theorem empty_byte_limit_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨8, 16, 8⟩ ⟨1, 0, 7⟩ 0 0 = .error .byteLimit := by decide

theorem empty_byte_limit_rust : vdiff_kernel.workspace.reference_storage 0#usize 0#usize
    ⟨8#usize, 16#usize, 8#usize⟩ ⟨1#usize, 0#usize, 7#usize⟩ ⦃ r => absStorageResult absReferenceStorage r = .error .byteLimit ⦄ := by
  apply spec_mono (reference_storage_refines 0#usize 0#usize ⟨8#usize, 16#usize, 8#usize⟩ ⟨1#usize, 0#usize, 7#usize⟩)
  intro r h
  have hs : Spec.Workspace.referenceStorage Usize.max ⟨8, 16, 8⟩ ⟨1, 0, 7⟩ 0 0 = .error .byteLimit := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    norm_num [Spec.Workspace.referenceStorage, Spec.Workspace.bufferBytes,
      Spec.Workspace.required, Spec.cells, Bind.bind, Except.bind, show ¬Usize.max < 0 by omega, show ¬Usize.max < 1 by omega, show ¬Usize.max < 8 by omega]
  exact h.trans hs

theorem exact_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨8, 16, 1024⟩ ⟨12, 5, 176⟩ 2 3 = .ok ⟨12, 5, 176⟩ := by decide

theorem exact_rust : vdiff_kernel.workspace.reference_storage 2#usize 3#usize
    ⟨8#usize, 16#usize, 1024#usize⟩ ⟨12#usize, 5#usize, 176#usize⟩ ⦃ r => absStorageResult absReferenceStorage r = .ok ⟨12, 5, 176⟩ ⦄ := by
  apply spec_mono (reference_storage_refines 2#usize 3#usize ⟨8#usize, 16#usize, 1024#usize⟩ ⟨12#usize, 5#usize, 176#usize⟩)
  intro r h
  have hs : Spec.Workspace.referenceStorage Usize.max ⟨8, 16, 1024⟩ ⟨12, 5, 176⟩ 2 3 = .ok ⟨12, 5, 176⟩ := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    norm_num [Spec.Workspace.referenceStorage, Spec.Workspace.bufferBytes,
      Spec.Workspace.required, Spec.cells, Bind.bind, Except.bind, show ¬Usize.max < 5 by omega, show ¬Usize.max < 12 by omega, show ¬Usize.max < 80 by omega, show ¬Usize.max < 96 by omega, show ¬Usize.max < 176 by omega]
  exact h.trans hs

theorem below_bytes_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨8, 16, 1024⟩ ⟨12, 5, 175⟩ 2 3 = .error .byteLimit := by decide

theorem below_bytes_rust : vdiff_kernel.workspace.reference_storage 2#usize 3#usize
    ⟨8#usize, 16#usize, 1024#usize⟩ ⟨12#usize, 5#usize, 175#usize⟩ ⦃ r => absStorageResult absReferenceStorage r = .error .byteLimit ⦄ := by
  apply spec_mono (reference_storage_refines 2#usize 3#usize ⟨8#usize, 16#usize, 1024#usize⟩ ⟨12#usize, 5#usize, 175#usize⟩)
  intro r h
  have hs : Spec.Workspace.referenceStorage Usize.max ⟨8, 16, 1024⟩ ⟨12, 5, 175⟩ 2 3 = .error .byteLimit := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    norm_num [Spec.Workspace.referenceStorage, Spec.Workspace.bufferBytes,
      Spec.Workspace.required, Spec.cells, Bind.bind, Except.bind, show ¬Usize.max < 5 by omega, show ¬Usize.max < 12 by omega, show ¬Usize.max < 80 by omega, show ¬Usize.max < 96 by omega, show ¬Usize.max < 176 by omega]
  exact h.trans hs

theorem above_bytes_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨8, 16, 1024⟩ ⟨12, 5, 177⟩ 2 3 = .ok ⟨12, 5, 176⟩ := by decide

theorem above_bytes_rust : vdiff_kernel.workspace.reference_storage 2#usize 3#usize
    ⟨8#usize, 16#usize, 1024#usize⟩ ⟨12#usize, 5#usize, 177#usize⟩ ⦃ r => absStorageResult absReferenceStorage r = .ok ⟨12, 5, 176⟩ ⦄ := by
  apply spec_mono (reference_storage_refines 2#usize 3#usize ⟨8#usize, 16#usize, 1024#usize⟩ ⟨12#usize, 5#usize, 177#usize⟩)
  intro r h
  have hs : Spec.Workspace.referenceStorage Usize.max ⟨8, 16, 1024⟩ ⟨12, 5, 177⟩ 2 3 = .ok ⟨12, 5, 176⟩ := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    norm_num [Spec.Workspace.referenceStorage, Spec.Workspace.bufferBytes,
      Spec.Workspace.required, Spec.cells, Bind.bind, Except.bind, show ¬Usize.max < 5 by omega, show ¬Usize.max < 12 by omega, show ¬Usize.max < 80 by omega, show ¬Usize.max < 96 by omega, show ¬Usize.max < 176 by omega]
  exact h.trans hs

theorem cell_limit_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨8, 16, 1024⟩ ⟨11, 5, 176⟩ 2 3 = .error .cellLimit := by decide

theorem cell_limit_rust : vdiff_kernel.workspace.reference_storage 2#usize 3#usize
    ⟨8#usize, 16#usize, 1024#usize⟩ ⟨11#usize, 5#usize, 176#usize⟩ ⦃ r => absStorageResult absReferenceStorage r = .error .cellLimit ⦄ := by
  apply spec_mono (reference_storage_refines 2#usize 3#usize ⟨8#usize, 16#usize, 1024#usize⟩ ⟨11#usize, 5#usize, 176#usize⟩)
  intro r h
  have hs : Spec.Workspace.referenceStorage Usize.max ⟨8, 16, 1024⟩ ⟨11, 5, 176⟩ 2 3 = .error .cellLimit := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    norm_num [Spec.Workspace.referenceStorage, Spec.Workspace.bufferBytes,
      Spec.Workspace.required, Spec.cells, Bind.bind, Except.bind, show ¬Usize.max < 5 by omega, show ¬Usize.max < 12 by omega, show ¬Usize.max < 80 by omega, show ¬Usize.max < 96 by omega, show ¬Usize.max < 176 by omega]
  exact h.trans hs

theorem span_limit_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨8, 16, 1024⟩ ⟨12, 4, 176⟩ 2 3 = .error .spanLimit := by decide

theorem span_limit_rust : vdiff_kernel.workspace.reference_storage 2#usize 3#usize
    ⟨8#usize, 16#usize, 1024#usize⟩ ⟨12#usize, 4#usize, 176#usize⟩ ⦃ r => absStorageResult absReferenceStorage r = .error .spanLimit ⦄ := by
  apply spec_mono (reference_storage_refines 2#usize 3#usize ⟨8#usize, 16#usize, 1024#usize⟩ ⟨12#usize, 4#usize, 176#usize⟩)
  intro r h
  have hs : Spec.Workspace.referenceStorage Usize.max ⟨8, 16, 1024⟩ ⟨12, 4, 176⟩ 2 3 = .error .spanLimit := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    norm_num [Spec.Workspace.referenceStorage, Spec.Workspace.bufferBytes,
      Spec.Workspace.required, Spec.cells, Bind.bind, Except.bind, show ¬Usize.max < 5 by omega, show ¬Usize.max < 12 by omega, show ¬Usize.max < 80 by omega, show ¬Usize.max < 96 by omega, show ¬Usize.max < 176 by omega]
  exact h.trans hs

theorem table_allocation_exact_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨8, 16, 96⟩ ⟨12, 5, 176⟩ 2 3 = .ok ⟨12, 5, 176⟩ := by decide

theorem table_allocation_exact_rust : vdiff_kernel.workspace.reference_storage 2#usize 3#usize
    ⟨8#usize, 16#usize, 96#usize⟩ ⟨12#usize, 5#usize, 176#usize⟩ ⦃ r => absStorageResult absReferenceStorage r = .ok ⟨12, 5, 176⟩ ⦄ := by
  apply spec_mono (reference_storage_refines 2#usize 3#usize ⟨8#usize, 16#usize, 96#usize⟩ ⟨12#usize, 5#usize, 176#usize⟩)
  intro r h
  have hs : Spec.Workspace.referenceStorage Usize.max ⟨8, 16, 96⟩ ⟨12, 5, 176⟩ 2 3 = .ok ⟨12, 5, 176⟩ := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    norm_num [Spec.Workspace.referenceStorage, Spec.Workspace.bufferBytes,
      Spec.Workspace.required, Spec.cells, Bind.bind, Except.bind, show ¬Usize.max < 5 by omega, show ¬Usize.max < 12 by omega, show ¬Usize.max < 80 by omega, show ¬Usize.max < 96 by omega, show ¬Usize.max < 176 by omega]
  exact h.trans hs

theorem table_allocation_short_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨8, 16, 95⟩ ⟨12, 5, 176⟩ 2 3 = .error .allocationLimit := by decide

theorem table_allocation_short_rust : vdiff_kernel.workspace.reference_storage 2#usize 3#usize
    ⟨8#usize, 16#usize, 95#usize⟩ ⟨12#usize, 5#usize, 176#usize⟩ ⦃ r => absStorageResult absReferenceStorage r = .error .allocationLimit ⦄ := by
  apply spec_mono (reference_storage_refines 2#usize 3#usize ⟨8#usize, 16#usize, 95#usize⟩ ⟨12#usize, 5#usize, 176#usize⟩)
  intro r h
  have hs : Spec.Workspace.referenceStorage Usize.max ⟨8, 16, 95⟩ ⟨12, 5, 176⟩ 2 3 = .error .allocationLimit := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    norm_num [Spec.Workspace.referenceStorage, Spec.Workspace.bufferBytes,
      Spec.Workspace.required, Spec.cells, Bind.bind, Except.bind, show ¬Usize.max < 5 by omega, show ¬Usize.max < 12 by omega, show ¬Usize.max < 80 by omega, show ¬Usize.max < 96 by omega, show ¬Usize.max < 176 by omega]
  exact h.trans hs

theorem span_allocation_exact_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨1, 20, 100⟩ ⟨12, 5, 112⟩ 2 3 = .ok ⟨12, 5, 112⟩ := by decide

theorem span_allocation_exact_rust : vdiff_kernel.workspace.reference_storage 2#usize 3#usize
    ⟨1#usize, 20#usize, 100#usize⟩ ⟨12#usize, 5#usize, 112#usize⟩ ⦃ r => absStorageResult absReferenceStorage r = .ok ⟨12, 5, 112⟩ ⦄ := by
  apply spec_mono (reference_storage_refines 2#usize 3#usize ⟨1#usize, 20#usize, 100#usize⟩ ⟨12#usize, 5#usize, 112#usize⟩)
  intro r h
  have hs : Spec.Workspace.referenceStorage Usize.max ⟨1, 20, 100⟩ ⟨12, 5, 112⟩ 2 3 = .ok ⟨12, 5, 112⟩ := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    norm_num [Spec.Workspace.referenceStorage, Spec.Workspace.bufferBytes,
      Spec.Workspace.required, Spec.cells, Bind.bind, Except.bind, show ¬Usize.max < 5 by omega, show ¬Usize.max < 12 by omega, show ¬Usize.max < 100 by omega, show ¬Usize.max < 112 by omega]
  exact h.trans hs

theorem span_allocation_short_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨1, 20, 99⟩ ⟨12, 5, 112⟩ 2 3 = .error .allocationLimit := by decide

theorem span_allocation_short_rust : vdiff_kernel.workspace.reference_storage 2#usize 3#usize
    ⟨1#usize, 20#usize, 99#usize⟩ ⟨12#usize, 5#usize, 112#usize⟩ ⦃ r => absStorageResult absReferenceStorage r = .error .allocationLimit ⦄ := by
  apply spec_mono (reference_storage_refines 2#usize 3#usize ⟨1#usize, 20#usize, 99#usize⟩ ⟨12#usize, 5#usize, 112#usize⟩)
  intro r h
  have hs : Spec.Workspace.referenceStorage Usize.max ⟨1, 20, 99⟩ ⟨12, 5, 112⟩ 2 3 = .error .allocationLimit := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    norm_num [Spec.Workspace.referenceStorage, Spec.Workspace.bufferBytes,
      Spec.Workspace.required, Spec.cells, Bind.bind, Except.bind, show ¬Usize.max < 5 by omega, show ¬Usize.max < 12 by omega, show ¬Usize.max < 100 by omega, show ¬Usize.max < 112 by omega]
  exact h.trans hs

theorem zero_layout_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨0, 0, 0⟩ ⟨12, 5, 0⟩ 2 3 = .ok ⟨12, 5, 0⟩ := by decide

theorem zero_layout_rust : vdiff_kernel.workspace.reference_storage 2#usize 3#usize
    ⟨0#usize, 0#usize, 0#usize⟩ ⟨12#usize, 5#usize, 0#usize⟩ ⦃ r => absStorageResult absReferenceStorage r = .ok ⟨12, 5, 0⟩ ⦄ := by
  apply spec_mono (reference_storage_refines 2#usize 3#usize ⟨0#usize, 0#usize, 0#usize⟩ ⟨12#usize, 5#usize, 0#usize⟩)
  intro r h
  have hs : Spec.Workspace.referenceStorage Usize.max ⟨0, 0, 0⟩ ⟨12, 5, 0⟩ 2 3 = .ok ⟨12, 5, 0⟩ := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    norm_num [Spec.Workspace.referenceStorage, Spec.Workspace.bufferBytes,
      Spec.Workspace.required, Spec.cells, Bind.bind, Except.bind, show ¬Usize.max < 0 by omega, show ¬Usize.max < 5 by omega, show ¬Usize.max < 12 by omega]
  exact h.trans hs

theorem zero_cell_size_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨0, 16, 80⟩ ⟨12, 5, 80⟩ 2 3 = .ok ⟨12, 5, 80⟩ := by decide

theorem zero_cell_size_rust : vdiff_kernel.workspace.reference_storage 2#usize 3#usize
    ⟨0#usize, 16#usize, 80#usize⟩ ⟨12#usize, 5#usize, 80#usize⟩ ⦃ r => absStorageResult absReferenceStorage r = .ok ⟨12, 5, 80⟩ ⦄ := by
  apply spec_mono (reference_storage_refines 2#usize 3#usize ⟨0#usize, 16#usize, 80#usize⟩ ⟨12#usize, 5#usize, 80#usize⟩)
  intro r h
  have hs : Spec.Workspace.referenceStorage Usize.max ⟨0, 16, 80⟩ ⟨12, 5, 80⟩ 2 3 = .ok ⟨12, 5, 80⟩ := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    norm_num [Spec.Workspace.referenceStorage, Spec.Workspace.bufferBytes,
      Spec.Workspace.required, Spec.cells, Bind.bind, Except.bind, show ¬Usize.max < 0 by omega, show ¬Usize.max < 5 by omega, show ¬Usize.max < 12 by omega, show ¬Usize.max < 80 by omega]
  exact h.trans hs

theorem zero_span_size_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨8, 0, 96⟩ ⟨12, 5, 96⟩ 2 3 = .ok ⟨12, 5, 96⟩ := by decide

theorem zero_span_size_rust : vdiff_kernel.workspace.reference_storage 2#usize 3#usize
    ⟨8#usize, 0#usize, 96#usize⟩ ⟨12#usize, 5#usize, 96#usize⟩ ⦃ r => absStorageResult absReferenceStorage r = .ok ⟨12, 5, 96⟩ ⦄ := by
  apply spec_mono (reference_storage_refines 2#usize 3#usize ⟨8#usize, 0#usize, 96#usize⟩ ⟨12#usize, 5#usize, 96#usize⟩)
  intro r h
  have hs : Spec.Workspace.referenceStorage Usize.max ⟨8, 0, 96⟩ ⟨12, 5, 96⟩ 2 3 = .ok ⟨12, 5, 96⟩ := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    norm_num [Spec.Workspace.referenceStorage, Spec.Workspace.bufferBytes,
      Spec.Workspace.required, Spec.cells, Bind.bind, Except.bind, show ¬Usize.max < 0 by omega, show ¬Usize.max < 5 by omega, show ¬Usize.max < 12 by omega, show ¬Usize.max < 96 by omega]
  exact h.trans hs

theorem overflow_before_quotas_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ 18446744073709551615 0 = .error .sizeOverflow := by decide

theorem cell_before_span_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨8, 16, 0⟩ ⟨11, 0, 0⟩ 2 3 = .error .cellLimit := by decide

theorem cell_before_span_rust : vdiff_kernel.workspace.reference_storage 2#usize 3#usize
    ⟨8#usize, 16#usize, 0#usize⟩ ⟨11#usize, 0#usize, 0#usize⟩ ⦃ r => absStorageResult absReferenceStorage r = .error .cellLimit ⦄ := by
  apply spec_mono (reference_storage_refines 2#usize 3#usize ⟨8#usize, 16#usize, 0#usize⟩ ⟨11#usize, 0#usize, 0#usize⟩)
  intro r h
  have hs : Spec.Workspace.referenceStorage Usize.max ⟨8, 16, 0⟩ ⟨11, 0, 0⟩ 2 3 = .error .cellLimit := by
    have hm : 65535 ≤ Usize.max := by scalar_tac
    norm_num [Spec.Workspace.referenceStorage, Spec.Workspace.bufferBytes,
      Spec.Workspace.required, Spec.cells, Bind.bind, Except.bind, show ¬Usize.max < 5 by omega, show ¬Usize.max < 12 by omega, show ¬Usize.max < 80 by omega, show ¬Usize.max < 96 by omega, show ¬Usize.max < 176 by omega]
  exact h.trans hs

theorem span_before_bytes_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨18446744073709551615, 18446744073709551615, 0⟩ ⟨12, 4, 0⟩ 2 3 = .error .spanLimit := by decide

theorem table_byte_overflow_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨2, 0, 18446744073709551615⟩ ⟨18446744073709551615, 18446744073709551615, 18446744073709551615⟩ 18446744073709551614 0 = .error .sizeOverflow := by decide

theorem span_byte_overflow_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨0, 2, 18446744073709551615⟩ ⟨18446744073709551615, 18446744073709551615, 18446744073709551615⟩ 18446744073709551614 0 = .error .sizeOverflow := by decide

theorem table_allocation_before_span_overflow_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨1, 18446744073709551615, 3⟩ ⟨4, 2, 18446744073709551615⟩ 1 1 = .error .allocationLimit := by decide

theorem single_max_bytes_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨18446744073709551615, 0, 18446744073709551615⟩ ⟨1, 0, 18446744073709551615⟩ 0 0 = .ok ⟨1, 0, 18446744073709551615⟩ := by decide

theorem single_allocation_limit_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨18446744073709551615, 0, 9223372036854775807⟩ ⟨1, 0, 18446744073709551615⟩ 0 0 = .error .allocationLimit := by decide

theorem sum_max_bytes_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨9223372036854775807, 1, 18446744073709551615⟩ ⟨2, 1, 18446744073709551615⟩ 1 0 = .ok ⟨2, 1, 18446744073709551615⟩ := by decide

theorem sum_overflow_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨9223372036854775807, 2, 18446744073709551615⟩ ⟨2, 1, 18446744073709551615⟩ 1 0 = .error .sizeOverflow := by decide

theorem sum_overflow_before_quota_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨9223372036854775807, 2, 18446744073709551615⟩ ⟨2, 1, 0⟩ 1 0 = .error .sizeOverflow := by decide

theorem maximum_zero_storage_spec : Spec.Workspace.referenceStorage 18446744073709551615
    ⟨0, 0, 0⟩ ⟨18446744073709551615, 18446744073709551614, 0⟩ 18446744073709551614 0 = .ok ⟨18446744073709551615, 18446744073709551614, 0⟩ := by decide

end VerifiedDiff.WorkspaceFixtures
