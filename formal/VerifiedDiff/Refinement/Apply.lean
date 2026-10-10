import VerifiedDiff.Generated.VdiffCheck
import VerifiedDiff.Proofs.Apply

open Aeneas Aeneas.Std Result WP
open VerifiedDiffRust

namespace VerifiedDiff.Refinement

@[step] theorem fits_spec (start count limit : Usize) :
    apply.fits start count limit
      ⦃ b => b = decide (start.val + count.val ≤ limit.val) ⦄ := by
  unfold apply.fits
  step*

theorem write_nil {α} (buffer : List α) (d : Nat) : Spec.write buffer d [] = buffer := by
  simp [Spec.write]

theorem write_cons {α} (buffer : List α) (d : Nat) (b : α) (bs : List α)
    (hd : d < buffer.length) :
    Spec.write (buffer.set d b) (d+1) bs = Spec.write buffer d (b::bs) := by
  induction d generalizing buffer with
  | zero => cases buffer <;> simp_all [Spec.write]
  | succ d ih =>
    cases buffer with
    | nil => simp_all
    | cons x xs =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hd
      simpa only [Spec.write, List.set_cons_succ, Nat.succ_add, List.take_succ_cons,
        List.length_cons, List.drop_succ_cons, List.cons_append] using congrArg (x :: ·) (ih xs hd)

@[step] theorem copy_loop_spec (input : Slice U8) (start count : Usize)
    (out : Slice U8) (dest i : Usize)
    (hs : start.val + count.val ≤ input.length)
    (hd : dest.val + count.val ≤ out.length) (hi : i.val ≤ count.val) :
    apply.copy_bytes_loop input start count out dest i
      ⦃ result => result.val = Spec.write out.val (dest.val+i.val)
          ((input.val.drop (start.val+i.val)).take (count.val-i.val)) ⦄ := by
  unfold apply.copy_bytes_loop
  split
  · step*
    rw [result_post, s_post]
    simp only [Slice.set_val_eq, i3_post, i4_post, i2_post, i1_post]
    have hindex : start.val + i.val < input.val.length := by scalar_tac
    have hdest : dest.val + i.val < out.val.length := by scalar_tac
    have hcount : count.val - i.val = (count.val - (i.val+1)) + 1 := by scalar_tac
    conv_rhs => rw [List.drop_eq_getElem_cons hindex, hcount, List.take_succ_cons]
    simpa only [Nat.add_assoc] using
      write_cons out.val (dest.val+i.val) input.val[start.val+i.val]
        ((input.val.drop (start.val+i.val+1)).take (count.val-(i.val+1))) hdest
  · simp_all [write_nil]
termination_by count.val - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem copy_spec (input : Slice U8) (start count : Usize)
    (out : Slice U8) (dest : Usize)
    (hs : start.val + count.val ≤ input.length)
    (hd : dest.val + count.val ≤ out.length) :
    apply.copy_bytes input start count out dest
      ⦃ result => result.val = Spec.write out.val dest.val
          ((input.val.drop start.val).take count.val) ⦄ := by
  unfold apply.copy_bytes
  step*

def absOp : vdiff_contracts.patch.Op → Spec.Op
  | .Keep n => .keep n.val
  | .Delete n => .delete n.val
  | .Insert offset n => .insert offset.val n.val

def absError : vdiff_contracts.patch.ApplyError → Spec.Error
  | .ZeroLength => .zeroLength
  | .SourceRange => .sourceRange
  | .LiteralRange => .literalRange
  | .OutputCapacity => .outputCapacity
  | .IncompleteSource => .incompleteSource

def absResult {α β} (f : α → β) : core.result.Result α vdiff_contracts.patch.ApplyError → Except Spec.Error β
  | .Ok x => .ok (f x)
  | .Err e => .error (absError e)

theorem operation_eq (source literals : Slice U8)
    (op : vdiff_contracts.patch.Op) (s d : Usize) (out : Slice U8) :
    apply.apply_op source literals op s d out
      ⦃ result buffer =>
        (absResult (fun (s,d) => (s.val,d.val)) result, buffer.val) =
          Spec.step source.val literals.val (absOp op) s.val d.val out.val ⦄ := by
  unfold apply.apply_op
  cases op <;> step* <;>
    simp_all [Spec.step, absOp, absResult, absError, Slice.len]
  all_goals split_ifs <;> first | rfl | omega

@[step] theorem operation_spec (source literals : Slice U8)
    (op : vdiff_contracts.patch.Op) (s d : Usize) (out : Slice U8)
    (hs : s.val ≤ source.length) (hd : d.val ≤ out.length) :
    apply.apply_op source literals op s d out
      ⦃ result buffer =>
        (absResult (fun (s,d) => (s.val,d.val)) result, buffer.val) =
          Spec.step source.val literals.val (absOp op) s.val d.val out.val ∧
        buffer.length = out.length ∧
        ∀ s' d', result = .Ok (s',d') →
          s'.val ≤ source.length ∧ d'.val ≤ buffer.length ⦄ := by
  apply spec_mono (operation_eq source literals op s d out)
  rintro ⟨r, buffer⟩ h
  have hb := Spec.step_bounds source.val literals.val out.val (absOp op) s.val d.val hs hd
  rw [← h] at hb
  refine ⟨h, hb.1, ?_⟩
  intro s' d' he
  have := hb.2 s'.val d'.val (by simp [he, absResult])
  simpa [Slice.length, hb.1] using this

@[step] theorem apply_loop_spec (source : Slice U8)
    (ops : Slice vdiff_contracts.patch.Op) (literals out : Slice U8) (s d i : Usize)
    (hs : s.val ≤ source.length) (hd : d.val ≤ out.length) (hi : i.val ≤ ops.length) :
    apply.apply_loop source ops literals out s d i
      ⦃ result buffer => (absResult (fun n => n.val) result, buffer.val) =
        Spec.run source.val literals.val ((ops.val.drop i.val).map absOp) s.val d.val out.val ⦄ := by
  unfold apply.apply_loop
  dsimp only
  split
  · have hindex : i.val < ops.val.length := by scalar_tac
    step*
    · rename_i p hp
      rcases p with ⟨ns, nd⟩
      have hb := r_post2 ns nd hp
      step*
      have peel : (ops.val.drop i.val).map absOp =
          absOp o :: (ops.val.drop (i.val+1)).map absOp := by
        rw [List.drop_eq_getElem_cons hindex]
        simp only [List.map_cons, o_post]
      rw [peel, Spec.run, ← r_post, hp]
      simpa [absResult, i2_post] using result_post
    · rename_i e he
      rw [List.drop_eq_getElem_cons hindex, List.map_cons, Spec.run, ← o_post,
        ← r_post, he]
      rfl
  · have hempty : (ops.val.drop i.val).map absOp = [] := by
      simp [List.drop_eq_nil_of_le (show ops.val.length ≤ i.val by scalar_tac)]
    step* <;> simp_all [Spec.run, absResult, absError, Slice.len]
termination_by ops.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- Total correspondence: the outer Aeneas result terminates normally, including
    when the inner Rust result is a typed error. No admission precondition. -/
@[step] theorem apply_refines (source : Slice U8)
    (program : vdiff_contracts.patch.PatchProgram) (out : Slice U8) :
    apply.apply source program out
      ⦃ result buffer => (absResult (fun n => n.val) result, buffer.val) =
        Spec.apply source.val program.literals.val (program.operations.val.map absOp) out.val ⦄ := by
  unfold apply.apply
  step*
  simpa [Spec.apply] using result_post

end VerifiedDiff.Refinement
