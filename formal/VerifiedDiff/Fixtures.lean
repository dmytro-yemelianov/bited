-- Generated from conformance/apply.tsv by tools/fixtures.py.
import VerifiedDiff.Spec.Patch

namespace VerifiedDiff.Fixtures

theorem empty_outcome : Spec.apply ([] : List Nat) [] [] (List.replicate 0 204) = (.ok 0, []) := by decide
theorem empty_valid : Spec.ProgramValid ([] : List Nat) [] [] [] := by
  simp [Spec.ProgramValid, Spec.LiteralRanges, Spec.meaning]
theorem empty_capacity : ([] : List Nat).length ≤ 0 := by decide

theorem empty_spare_outcome : Spec.apply ([] : List Nat) [] [] (List.replicate 3 204) = (.ok 0, [204, 204, 204]) := by decide
theorem empty_spare_valid : Spec.ProgramValid ([] : List Nat) [] [] [] := by
  simp [Spec.ProgramValid, Spec.LiteralRanges, Spec.meaning]
theorem empty_spare_capacity : ([] : List Nat).length ≤ 3 := by decide

theorem identity_outcome : Spec.apply ([65, 66, 67] : List Nat) [] [.keep 3] (List.replicate 5 204) = (.ok 3, [65, 66, 67, 204, 204]) := by decide
theorem identity_valid : Spec.ProgramValid ([65, 66, 67] : List Nat) [] [.keep 3] [65, 66, 67] := by
  simp [Spec.ProgramValid, Spec.LiteralRanges, Spec.meaning, Spec.toEdit]
theorem identity_capacity : ([65, 66, 67] : List Nat).length ≤ 5 := by decide

theorem insert_only_outcome : Spec.apply ([] : List Nat) [65, 66, 67] [.insert 0 3] (List.replicate 4 204) = (.ok 3, [65, 66, 67, 204]) := by decide
theorem insert_only_valid : Spec.ProgramValid ([] : List Nat) [65, 66, 67] [.insert 0 3] [65, 66, 67] := by
  simp [Spec.ProgramValid, Spec.LiteralRanges, Spec.meaning, Spec.toEdit]
theorem insert_only_capacity : ([65, 66, 67] : List Nat).length ≤ 4 := by decide

theorem delete_only_outcome : Spec.apply ([65, 66, 67] : List Nat) [] [.delete 3] (List.replicate 0 204) = (.ok 0, []) := by decide
theorem delete_only_valid : Spec.ProgramValid ([65, 66, 67] : List Nat) [] [.delete 3] [] := by
  simp [Spec.ProgramValid, Spec.LiteralRanges, Spec.meaning, Spec.toEdit]
theorem delete_only_capacity : ([] : List Nat).length ≤ 0 := by decide

theorem replace_middle_outcome : Spec.apply ([65, 66, 67] : List Nat) [88] [.keep 1, .delete 1, .insert 0 1, .keep 1] (List.replicate 5 204) = (.ok 3, [65, 88, 67, 204, 204]) := by decide
theorem replace_middle_valid : Spec.ProgramValid ([65, 66, 67] : List Nat) [88] [.keep 1, .delete 1, .insert 0 1, .keep 1] [65, 88, 67] := by
  simp [Spec.ProgramValid, Spec.LiteralRanges, Spec.meaning, Spec.toEdit]
theorem replace_middle_capacity : ([65, 88, 67] : List Nat).length ≤ 5 := by decide

theorem literal_offset_outcome : Spec.apply ([] : List Nat) [255, 65, 0] [.insert 1 2] (List.replicate 3 204) = (.ok 2, [65, 0, 204]) := by decide
theorem literal_offset_valid : Spec.ProgramValid ([] : List Nat) [255, 65, 0] [.insert 1 2] [65, 0] := by
  simp [Spec.ProgramValid, Spec.LiteralRanges, Spec.meaning, Spec.toEdit]
theorem literal_offset_capacity : ([65, 0] : List Nat).length ≤ 3 := by decide

theorem zero_keep_outcome : (Spec.apply ([65] : List Nat) [] [.keep 0] (List.replicate 1 204)).1 = .error .zeroLength := by decide

theorem zero_delete_outcome : (Spec.apply ([65] : List Nat) [] [.delete 0] (List.replicate 1 204)).1 = .error .zeroLength := by decide

theorem zero_insert_outcome : (Spec.apply ([] : List Nat) [] [.insert 999 0] (List.replicate 0 204)).1 = .error .zeroLength := by decide

theorem source_range_outcome : (Spec.apply ([65] : List Nat) [] [.keep 2] (List.replicate 0 204)).1 = .error .sourceRange := by decide

theorem delete_range_outcome : (Spec.apply ([65] : List Nat) [] [.delete 2] (List.replicate 0 204)).1 = .error .sourceRange := by decide

theorem literal_range_outcome : (Spec.apply ([] : List Nat) [65] [.insert 1 1] (List.replicate 0 204)).1 = .error .literalRange := by decide

theorem output_capacity_outcome : (Spec.apply ([65] : List Nat) [] [.keep 1] (List.replicate 0 204)).1 = .error .outputCapacity := by decide

theorem insert_capacity_outcome : (Spec.apply ([] : List Nat) [65] [.insert 0 1] (List.replicate 0 204)).1 = .error .outputCapacity := by decide

theorem incomplete_outcome : (Spec.apply ([65, 66] : List Nat) [] [.keep 1] (List.replicate 3 204)).1 = .error .incompleteSource := by decide

theorem empty_incomplete_outcome : (Spec.apply ([65] : List Nat) [] [] (List.replicate 0 204)).1 = .error .incompleteSource := by decide

theorem partial_error_outcome : (Spec.apply ([65, 66] : List Nat) [] [.keep 1, .keep 2] (List.replicate 4 204)).1 = .error .sourceRange := by decide

theorem first_error_capacity_outcome : (Spec.apply ([65] : List Nat) [] [.keep 1, .delete 0] (List.replicate 0 204)).1 = .error .outputCapacity := by decide

theorem first_error_zero_outcome : (Spec.apply ([65] : List Nat) [] [.keep 1, .delete 0] (List.replicate 1 204)).1 = .error .zeroLength := by decide

theorem max_count_outcome : (Spec.apply ([65] : List Nat) [] [.keep 18446744073709551615] (List.replicate 1 204)).1 = .error .sourceRange := by decide

theorem max_offset_outcome : (Spec.apply ([] : List Nat) [65] [.insert 18446744073709551615 1] (List.replicate 1 204)).1 = .error .literalRange := by decide
end VerifiedDiff.Fixtures
