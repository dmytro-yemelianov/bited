import VerifiedDiff.Refinement.Encoding
import VerifiedDiff.Refinement.Vdp1Apply

open Aeneas Aeneas.Std Result WP
open VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust

namespace VerifiedDiff.Refinement

@[step] theorem write_u64_loop_spec (out : Slice U8) (dest : Usize) (value : U64) (i : Usize)
    (hd : dest.val + 8 ≤ out.length) (hi : i.val ≤ 8) :
    encoding.write_u64_loop out dest value i ⦃ result =>
      result.val.map (·.val) = Spec.write (out.val.map (·.val)) (dest.val+i.val)
        (Spec.Vdp1.digits (8-i.val) value.val) ∧ result.length = out.length ⦄ := by
  unfold encoding.write_u64_loop
  split
  · step*
    constructor
    · rw [result_post, s_post]
      have hdiv : value1.val = value.val / 256 := by scalar_tac
      simp only [Slice.set_val_eq, List.map_set, i2_post, i4_post, hdiv]
      have he : 8-i.val = (8-(i.val+1))+1 := by scalar_tac
      rw [he, Spec.Vdp1.digits_succ]
      have hv : i3.val = value.val % 256 := by
        simp only [i3_post, UScalar.cast_val_eq, i1_post, UScalarTy.numBits]
        omega
      rw [hv]
      simpa only [Nat.add_assoc] using write_cons (out.val.map (·.val))
        (dest.val+i.val) (value.val%256) (Spec.Vdp1.digits (8-(i.val+1)) (value.val/256))
        (by simp; scalar_tac)
    · scalar_tac
  · step*
    have he : i.val = 8 := by scalar_tac
    simp [he, Spec.Vdp1.digits, write_nil]
termination_by 8-i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem write_u64_spec (out : Slice U8) (dest : Usize) (value : U64)
    (hd : dest.val + 8 ≤ out.length) :
    encoding.write_u64 out dest value ⦃ result =>
      result.val.map (·.val) = Spec.write (out.val.map (·.val)) dest.val
        (Spec.Vdp1.u64 value.val) ∧ result.length = out.length ⦄ := by
  unfold encoding.write_u64
  step*
  simpa [Spec.Vdp1.u64_eq_digits] using And.intro result_post result_post1

@[step] theorem opcode_spec (kind : vdiff_contracts.span.Kind) :
    encoding.opcode kind ⦃ b => b.val = Spec.Vdp1.opcode (absKind kind) ⦄ := by
  cases kind <;> simp [encoding.opcode, absKind, Spec.Vdp1.opcode]

@[step] theorem write_span_spec (target : Slice U8) (span : vdiff_contracts.span.Span)
    (t : Usize) (out : Slice U8) (dest : Usize)
    (ht : t.val + Spec.Encoding.advance (absSpan span) ≤ target.length)
    (hd : dest.val + 9 + (if (absSpan span).kind = .insert then (absSpan span).count else 0) ≤ out.length) :
    encoding.write_span target span t out dest ⦃ pos result =>
      pos.1.val = t.val + Spec.Encoding.advance (absSpan span) ∧
      pos.2.val = dest.val + (Spec.Encoding.chunk ((target.val.map (·.val)).drop t.val)
        (absSpan span)).length ∧
      result.val.map (·.val) = Spec.write (out.val.map (·.val)) dest.val
        (Spec.Encoding.chunk ((target.val.map (·.val)).drop t.val) (absSpan span)) ∧
      result.length = out.length ⦄ := by
  obtain ⟨kind, n⟩ := span
  cases kind <;> simp [absSpan, absKind, Spec.Encoding.advance] at ht hd
  all_goals unfold encoding.write_span
  all_goals step
  all_goals step
  all_goals step
  all_goals have hlength_offset : i1.val = dest.val + 1 := by scalar_tac
  all_goals step*
  all_goals
    have hframe : out2.val.map (·.val) = Spec.write (out.val.map (·.val)) dest.val
        (i.val :: Spec.Vdp1.u64 n.val) := by
      rw [out2_post, out1_post]
      simp only [Slice.set_val_eq, List.map_set, i1_post, i2_post, usize_cast_u64_val]
      exact write_cons _ _ _ _ (by simp; scalar_tac)
  all_goals refine ⟨by simp [Spec.Encoding.advance, absSpan, absKind] <;> scalar_tac, ?_, ?_, ?_⟩
  all_goals try simp only [absSpan, absKind, Spec.Encoding.advance, Spec.Encoding.chunk,
    Spec.Vdp1.opcode, reduceCtorEq, ↓reduceIte, Nat.add_zero, List.append_nil,
    List.length_cons, List.length_append, Spec.Vdp1.u64_length,
    List.length_take, List.length_drop, List.length_map]
  all_goals try scalar_tac
  all_goals try (simpa only [i_post, absKind, Spec.Vdp1.opcode] using hframe)
  · rw [out3_post, write_map, hframe]
    simp only [List.map_take, List.map_drop, next_post, i_post, absKind, Spec.Vdp1.opcode]
    have hw := Spec.write_append (out.val.map (·.val)) (2 :: Spec.Vdp1.u64 n.val)
      (((target.val.map (·.val)).drop t.val).take n.val) dest.val
      (by simp [Spec.Vdp1.u64_length]; scalar_tac)
    try simpa [Spec.Vdp1.u64_length] using hw
  · have hw := Spec.write_length out2.val ((target.val.drop t.val).take n.val) next.val
      (by simp; scalar_tac)
    simp only [Slice.length, out3_post]
    rw [hw]
    scalar_tac

@[step] theorem write_payload_loop_spec (target : Slice U8)
    (spans : Slice vdiff_contracts.span.Span) (out : Slice U8) (t dest i : Usize)
    (hi : i.val ≤ spans.length)
    (ht : t.val + Spec.Vdp1.targetCount ((spans.val.drop i.val).map absSpan) ≤ target.length)
    (hd : dest.val + Spec.Plan.payloadSize ((spans.val.drop i.val).map absSpan) ≤ out.length) :
    encoding.write_payload_loop target spans out t dest i ⦃ result =>
      result.val.map (·.val) = Spec.write (out.val.map (·.val)) dest.val
        (Spec.Encoding.payloadFrom ((target.val.map (·.val)).drop t.val)
          ((spans.val.drop i.val).map absSpan)) ∧ result.length = out.length ⦄ := by
  unfold encoding.write_payload_loop
  dsimp only
  split
  · have hindex : i.val < spans.val.length := by scalar_tac
    have peel := List.drop_eq_getElem_cons hindex
    rw [peel, List.map_cons, Spec.Encoding.targetCount_cons] at ht
    rw [peel, List.map_cons, Spec.Encoding.payloadSize_cons] at hd
    have hchunk := Spec.Encoding.chunk_length ((target.val.map (·.val)).drop t.val)
      (absSpan spans.val[i.val]) (by simp; scalar_tac)
    step*
    all_goals try scalar_tac
    constructor
    · rw [result_post, t1_post2]
      simp only [i2_post, t1_post1, t1_post, s_post]
      rw [peel, List.map_cons, Spec.Encoding.payloadFrom]
      simp only [List.drop_drop]
      exact Spec.write_append _ _ _ _ (by scalar_tac)
    · scalar_tac
  · have he : (spans.val.drop i.val).map absSpan = [] := by
      simp [List.drop_eq_nil_of_le (show spans.val.length ≤ i.val by scalar_tac)]
    step*
    simp [he, Spec.Encoding.payloadFrom, write_nil]
termination_by spans.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem write_payload_spec (target : Slice U8)
    (spans : Slice vdiff_contracts.span.Span) (out : Slice U8)
    (ht : Spec.Vdp1.targetCount (spans.val.map absSpan) ≤ target.length)
    (hd : 144 + Spec.Plan.payloadSize (spans.val.map absSpan) ≤ out.length) :
    encoding.write_payload target spans out ⦃ result =>
      result.val.map (·.val) = Spec.write (out.val.map (·.val)) 144
        (Spec.Vdp1.payload (Spec.Plan.literals (target.val.map (·.val)) (spans.val.map absSpan))
          (spans.val.map absSpan)) ∧ result.length = out.length ⦄ := by
  unfold encoding.write_payload
  apply spec_mono (write_payload_loop_spec target spans out 0#usize 144#usize 0#usize
    (by scalar_tac) (by simpa using ht) (by simpa using hd))
  intro result ⟨hr, hl⟩
  refine ⟨?_, hl⟩
  have he := Spec.Encoding.payloadFrom_eq (target.val.map (·.val)) (spans.val.map absSpan)
    (by simpa using ht)
  simpa [he] using hr

-- Comparing a malformed 143-byte clear with the full header also needs to
-- reach the semantic byte equality, rather than hit the elaborator depth cap.
set_option maxRecDepth 4096 in
@[step] theorem spool_refines (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits)
    (out : Slice U8) (wf : PlanWf p) :
    encoding.spool p limits out ⦃ r buffer =>
      (absEncodeResult absStorage r, buffer.val.map (·.val)) =
        Spec.Encoding.spool Usize.max (absLimits limits) p.source.length
          (p.target.val.map (·.val)) (p.spans.val.map absSpan) (out.val.map (·.val)) ∧
      buffer.length = out.length ⦄ := by
  have ht : Spec.Vdp1.targetCount (p.spans.val.map absSpan) ≤ p.target.length :=
    Nat.le_of_eq wf.2.sound.2.1
  unfold encoding.spool
  step
  step
  split
  · rename_i sizes
    cases r with
    | Err e => simp at cf_post
    | Ok actual =>
      have he : sizes = actual := by simpa using cf_post
      subst actual
      have hflight : Spec.Encoding.preflight Usize.max (absLimits limits) p.source.length
          p.target.length (p.spans.val.map absSpan) out.length = .ok (absStorage sizes) := by
        simpa [absEncodeResult, Slice.len] using buffer.symm
      obtain ⟨hs, hc⟩ := (Spec.Encoding.preflight_ok_iff _ _ _ _ _ _ _).mp hflight
      have heq := ((Spec.Encoding.storage_ok_iff _ _ _ _ _ _).mp hs).2.2.2.2.2
      have hd : 144 + Spec.Plan.payloadSize (p.spans.val.map absSpan) ≤ out.length := by
        rw [heq] at hc
        exact hc
      step
      step
      have hl : out1.length = out.length := by
        simp only [Slice.length, out1_post]
        apply Spec.write_length
        simp
        scalar_tac
      unfold plan.ValidatedPlan.impl.target plan.ValidatedPlan.impl.spans
      step*
      refine ⟨?_, by scalar_tac⟩
      have hf : Spec.Encoding.preflight Usize.max (absLimits limits) p.source.length
          (p.target.val.map (·.val)).length (p.spans.val.map absSpan)
          (out.val.map (·.val)).length = .ok (absStorage sizes) := by simpa using hflight
      simp only [Spec.Encoding.spool, hf, absEncodeResult, Prod.mk.injEq, true_and]
      rw [out2_post, out1_post, write_map, s_post]
      simp only [Array.val_to_slice, Array.repeat_val, List.drop_zero,
        List.take_replicate, List.map_replicate, Nat.min_self]
      have hw := Spec.write_append (out.val.map (·.val)) (List.replicate 144 0)
        (Spec.Vdp1.payload (Spec.Plan.literals (p.target.val.map (·.val)) (p.spans.val.map absSpan))
          (p.spans.val.map absSpan)) 0 (by simp; scalar_tac)
      try simpa [Spec.Encoding.staged] using hw
  · rename_i residual
    cases r with
    | Ok sizes => simp at cf_post
    | Err e =>
      have he : residual = .Err e := by simpa using cf_post
      subst residual
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame]
      step*
      have hf : Spec.Encoding.preflight Usize.max (absLimits limits) p.source.length
          (p.target.val.map (·.val)).length (p.spans.val.map absSpan)
          (out.val.map (·.val)).length = .error (absEncodeError e) := by
        simpa [absEncodeResult, Slice.len] using buffer.symm
      simp only [Spec.Encoding.spool, hf, absEncodeResult, and_self, WP.spec_ok]

end VerifiedDiff.Refinement
