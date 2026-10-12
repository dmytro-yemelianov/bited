-- Generated from conformance/apply.tsv by tools/fixtures.py.
import VerifiedDiff.Public

open Aeneas Aeneas.Std Result WP VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust
open VerifiedDiff VerifiedDiff.Refinement

namespace VerifiedDiff.PublicFixtures.empty
def source : Slice U8 := Slice.from [] (by scalar_tac)
def program : vdiff_contracts.patch.PatchProgram :=
  ⟨Slice.from [] (by scalar_tac), Slice.from [] (by scalar_tac)⟩
def out : Slice U8 := Slice.from (List.replicate 0 204#u8) (by scalar_tac)
theorem success : apply.apply source program out
    ⦃ result buffer => absResult (fun n => n.val) result = .ok 0 ∧
      buffer.val = [] ⦄ := by
  simpa [out] using apply_success source program out []
    (by simp [source, program, Spec.ProgramValid, Spec.LiteralRanges, Spec.meaning])
    (by simp [out])
end VerifiedDiff.PublicFixtures.empty

namespace VerifiedDiff.PublicFixtures.empty_spare
def source : Slice U8 := Slice.from [] (by scalar_tac)
def program : vdiff_contracts.patch.PatchProgram :=
  ⟨Slice.from [] (by scalar_tac), Slice.from [] (by scalar_tac)⟩
def out : Slice U8 := Slice.from (List.replicate 3 204#u8) (by scalar_tac)
theorem success : apply.apply source program out
    ⦃ result buffer => absResult (fun n => n.val) result = .ok 0 ∧
      buffer.val = [204#u8, 204#u8, 204#u8] ⦄ := by
  simpa [out] using apply_success source program out []
    (by simp [source, program, Spec.ProgramValid, Spec.LiteralRanges, Spec.meaning])
    (by simp [out])
end VerifiedDiff.PublicFixtures.empty_spare

namespace VerifiedDiff.PublicFixtures.identity
def source : Slice U8 := Slice.from [65#u8, 66#u8, 67#u8] (by scalar_tac)
def program : vdiff_contracts.patch.PatchProgram :=
  ⟨Slice.from [.Keep 3#usize] (by scalar_tac), Slice.from [] (by scalar_tac)⟩
def out : Slice U8 := Slice.from (List.replicate 5 204#u8) (by scalar_tac)
theorem success : apply.apply source program out
    ⦃ result buffer => absResult (fun n => n.val) result = .ok 3 ∧
      buffer.val = [65#u8, 66#u8, 67#u8, 204#u8, 204#u8] ⦄ := by
  simpa [out] using apply_success source program out [65#u8, 66#u8, 67#u8]
    (by simp [source, program, Spec.ProgramValid, Spec.LiteralRanges, Spec.meaning, Spec.toEdit, absOp])
    (by simp [out])
end VerifiedDiff.PublicFixtures.identity

namespace VerifiedDiff.PublicFixtures.insert_only
def source : Slice U8 := Slice.from [] (by scalar_tac)
def program : vdiff_contracts.patch.PatchProgram :=
  ⟨Slice.from [.Insert 0#usize 3#usize] (by scalar_tac), Slice.from [65#u8, 66#u8, 67#u8] (by scalar_tac)⟩
def out : Slice U8 := Slice.from (List.replicate 4 204#u8) (by scalar_tac)
theorem success : apply.apply source program out
    ⦃ result buffer => absResult (fun n => n.val) result = .ok 3 ∧
      buffer.val = [65#u8, 66#u8, 67#u8, 204#u8] ⦄ := by
  simpa [out] using apply_success source program out [65#u8, 66#u8, 67#u8]
    (by simp [source, program, Spec.ProgramValid, Spec.LiteralRanges, Spec.meaning, Spec.toEdit, absOp])
    (by simp [out])
end VerifiedDiff.PublicFixtures.insert_only

namespace VerifiedDiff.PublicFixtures.delete_only
def source : Slice U8 := Slice.from [65#u8, 66#u8, 67#u8] (by scalar_tac)
def program : vdiff_contracts.patch.PatchProgram :=
  ⟨Slice.from [.Delete 3#usize] (by scalar_tac), Slice.from [] (by scalar_tac)⟩
def out : Slice U8 := Slice.from (List.replicate 0 204#u8) (by scalar_tac)
theorem success : apply.apply source program out
    ⦃ result buffer => absResult (fun n => n.val) result = .ok 0 ∧
      buffer.val = [] ⦄ := by
  simpa [out] using apply_success source program out []
    (by simp [source, program, Spec.ProgramValid, Spec.LiteralRanges, Spec.meaning, Spec.toEdit, absOp])
    (by simp [out])
end VerifiedDiff.PublicFixtures.delete_only

namespace VerifiedDiff.PublicFixtures.replace_middle
def source : Slice U8 := Slice.from [65#u8, 66#u8, 67#u8] (by scalar_tac)
def program : vdiff_contracts.patch.PatchProgram :=
  ⟨Slice.from [.Keep 1#usize, .Delete 1#usize, .Insert 0#usize 1#usize, .Keep 1#usize] (by scalar_tac), Slice.from [88#u8] (by scalar_tac)⟩
def out : Slice U8 := Slice.from (List.replicate 5 204#u8) (by scalar_tac)
theorem success : apply.apply source program out
    ⦃ result buffer => absResult (fun n => n.val) result = .ok 3 ∧
      buffer.val = [65#u8, 88#u8, 67#u8, 204#u8, 204#u8] ⦄ := by
  simpa [out] using apply_success source program out [65#u8, 88#u8, 67#u8]
    (by simp [source, program, Spec.ProgramValid, Spec.LiteralRanges, Spec.meaning, Spec.toEdit, absOp])
    (by simp [out])
end VerifiedDiff.PublicFixtures.replace_middle

namespace VerifiedDiff.PublicFixtures.literal_offset
def source : Slice U8 := Slice.from [] (by scalar_tac)
def program : vdiff_contracts.patch.PatchProgram :=
  ⟨Slice.from [.Insert 1#usize 2#usize] (by scalar_tac), Slice.from [255#u8, 65#u8, 0#u8] (by scalar_tac)⟩
def out : Slice U8 := Slice.from (List.replicate 3 204#u8) (by scalar_tac)
theorem success : apply.apply source program out
    ⦃ result buffer => absResult (fun n => n.val) result = .ok 2 ∧
      buffer.val = [65#u8, 0#u8, 204#u8] ⦄ := by
  simpa [out] using apply_success source program out [65#u8, 0#u8]
    (by simp [source, program, Spec.ProgramValid, Spec.LiteralRanges, Spec.meaning, Spec.toEdit, absOp])
    (by simp [out])
end VerifiedDiff.PublicFixtures.literal_offset
