import VerifiedDiff.Refinement.Apply
import VerifiedDiff.Spec.Cost

open Aeneas Aeneas.Std Result WP VerifiedDiffRust
open VerifiedDiff.Refinement

namespace VerifiedDiff

/-- Every represented program terminates with either success or a typed Rust
    error. There is no model-level panic, failed check, or divergence. -/
theorem apply_terminates (source : Slice U8)
    (program : vdiff_contracts.patch.PatchProgram) (out : Slice U8) :
    apply.apply source program out ⦃ _ _ => True ⦄ := by
  apply spec_mono (apply_refines source program out)
  simp

/-- Nonvacuous success: semantic validity and enough capacity imply success,
    the exact target bytes, and preservation of the unused output region. -/
theorem apply_success (source : Slice U8)
    (program : vdiff_contracts.patch.PatchProgram) (out : Slice U8) (target : List U8)
    (valid : Spec.ProgramValid source.val program.literals.val
      (program.operations.val.map absOp) target)
    (capacity : target.length ≤ out.length) :
    apply.apply source program out
      ⦃ result buffer => absResult (fun n => n.val) result = .ok target.length ∧
        buffer.val = target ++ out.val.drop target.length ⦄ := by
  apply spec_mono (apply_refines source program out)
  rintro ⟨result, buffer⟩ h
  have hs := Spec.run_success source.val program.literals.val
    (program.operations.val.map absOp) 0 0 out.val target (by omega)
    (by simpa using valid) (by simpa using capacity)
  simp only [Spec.apply] at h
  rw [hs] at h
  simpa [Spec.write] using h

/-- Success is sound even without a validity assumption. The returned prefix
    has the unbounded edit meaning, which requires complete source consumption. -/
theorem apply_sound (source : Slice U8)
    (program : vdiff_contracts.patch.PatchProgram) (out : Slice U8) :
    apply.apply source program out
      ⦃ result buffer => ∀ n, result = .Ok n →
        Spec.ProgramValid source.val program.literals.val (program.operations.val.map absOp)
          (buffer.val.take n.val) ∧
        n.val ≤ out.length ∧ buffer.length = out.length ∧
        buffer.val.drop n.val = out.val.drop n.val ⦄ := by
  apply spec_mono (apply_refines source program out)
  rintro ⟨result, buffer⟩ h n he
  have hs := Spec.run_sound source.val program.literals.val
    (program.operations.val.map absOp) 0 0 out.val buffer.val n.val (by omega) (by omega)
    (by simpa [Spec.apply, he, absResult] using h.symm)
  obtain ⟨target, valid, hlen, hout, hcap⟩ := hs
  simp only [Nat.zero_add, List.drop_zero] at valid hlen
  have hwrite := Spec.write_length out.val target 0 (by omega)
  simp only [Slice.length]
  rw [hout]
  simp only [Spec.write, List.take_zero, List.nil_append, Nat.zero_add] at *
  simpa [← hlen, Slice.length] using And.intro valid (And.intro hcap hwrite)

end VerifiedDiff
