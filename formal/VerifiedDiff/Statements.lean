import VerifiedDiff.Refinement.Abstraction

/-! The reviewed M0 claims as propositions. This module imports only the
    generated model, the specification and the abstraction functions, so
    later project modules cannot change how these statements elaborate. -/

open Aeneas Aeneas.Std Result WP VerifiedDiffRust
open VerifiedDiff.Refinement

namespace VerifiedDiff.Statements

def Refines : Prop :=
  ∀ (source : Slice U8) (program : vdiff_contracts.patch.PatchProgram) (out : Slice U8),
    apply.apply source program out
      ⦃ result buffer => (absResult (fun n => n.val) result, buffer.val) =
        VerifiedDiff.Spec.apply source.val program.literals.val
          (program.operations.val.map absOp) out.val ⦄

def Terminates : Prop :=
  ∀ (source : Slice U8) (program : vdiff_contracts.patch.PatchProgram) (out : Slice U8),
    apply.apply source program out ⦃ _ _ => True ⦄

def Success : Prop :=
  ∀ (source : Slice U8) (program : vdiff_contracts.patch.PatchProgram) (out : Slice U8)
    (target : List U8),
    VerifiedDiff.Spec.ProgramValid source.val program.literals.val
      (program.operations.val.map absOp) target →
    target.length ≤ out.length →
    apply.apply source program out
      ⦃ result buffer => absResult (fun n => n.val) result = .ok target.length ∧
        buffer.val = target ++ out.val.drop target.length ⦄

def Sound : Prop :=
  ∀ (source : Slice U8) (program : vdiff_contracts.patch.PatchProgram) (out : Slice U8),
    apply.apply source program out
      ⦃ result buffer => ∀ n, result = .Ok n →
        VerifiedDiff.Spec.ProgramValid source.val program.literals.val
          (program.operations.val.map absOp) (buffer.val.take n.val) ∧
        n.val ≤ out.length ∧ buffer.length = out.length ∧
        buffer.val.drop n.val = out.val.drop n.val ⦄

end VerifiedDiff.Statements
