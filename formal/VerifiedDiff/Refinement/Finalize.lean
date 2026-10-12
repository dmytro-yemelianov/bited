import VerifiedDiff.Refinement.Spool

open Aeneas Aeneas.Std Result WP
open VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust

namespace VerifiedDiff.Refinement

theorem copy_bytes_nat_spec (input : Slice U8) (start count : Usize)
    (out : Slice U8) (dest : Usize)
    (hs : start.val + count.val ≤ input.length)
    (hd : dest.val + count.val ≤ out.length) :
    apply.copy_bytes input start count out dest ⦃ result =>
      result.val.map (·.val) = Spec.write (out.val.map (·.val)) dest.val
        (((input.val.map (·.val)).drop start.val).take count.val) ∧
      result.length = out.length ⦄ := by
  apply spec_mono (copy_spec input start count out dest hs hd)
  intro result hr
  constructor
  · simp only [hr, write_map, List.map_take, List.map_drop]
  · simp only [Slice.length, hr]
    apply Spec.write_length
    simp only [List.length_take, List.length_drop]
    scalar_tac

attribute [local step] copy_bytes_nat_spec

theorem write_follow (out a b : List Nat) (n : Nat)
    (hn : n = a.length) (hd : n ≤ out.length) :
    Spec.write (Spec.write out 0 a) n b = Spec.write out 0 (a ++ b) := by
  subst n
  simpa using Spec.write_append out a b 0 (by simpa using hd)

def encodedHeader (header : vdiff_contracts.vdp1.Header)
    (sd td pd : Array U8 32#usize) : Spec.Vdp1.Header :=
  ⟨header.source_length.val, header.target_length.val, header.operations.val,
    header.payload_length.val, sd.val.map (·.val), td.val.map (·.val), pd.val.map (·.val)⟩

@[step] theorem write_header_spec (out : Slice U8) (header : vdiff_contracts.vdp1.Header)
    (sd td pd : Array U8 32#usize) (hd : 144 ≤ out.length) :
    encoding.write_header out header sd td pd ⦃ result =>
      result.val.map (·.val) = Spec.write (out.val.map (·.val)) 0
        (encodedHeader header sd td pd).encode ∧ result.length = out.length ⦄ := by
  unfold encoding.write_header
  step*
  constructor
  · rw [result_post, out7_post, out6_post, out5_post, out4_post, out3_post, out2_post, out1_post]
    simp only [s_post, s1_post, s2_post, s3_post, Array.val_to_slice, List.drop_zero]
    simp only [Array.make, List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero,
      List.take_of_length_le (show (sd.val.map (·.val)).length ≤ 32 by simp),
      List.take_of_length_le (show (td.val.map (·.val)).length ≤ 32 by simp),
      List.take_of_length_le (show (pd.val.map (·.val)).length ≤ 32 by simp)]
    repeat' rw [write_follow _ _ _ _
      (by simp [Spec.Vdp1.u64_length]) (by simp; scalar_tac)]
    try rfl
  · scalar_tac

-- A shifted payload view must reach false byte/length obligations rather than
-- exhaust elaboration while comparing the cleared 144-byte header prefix.
set_option maxRecDepth 4096 in
@[step] theorem encode_refines {D : Type}
    (inst : vdiff_contracts.encoding.DigestProvider D) (provider : D)
    (digest : List Nat → List Nat) (hp : DigestProviderSpec inst provider digest)
    (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits)
    (out : Slice U8) (wf : PlanWf p) :
    encoding.encode inst p limits out provider ⦃ r buffer =>
      (absEncodeResult absEncoded r, buffer.val.map (·.val)) =
        Spec.Encoding.encode digest Usize.max (absLimits limits)
          (p.source.val.map (·.val)) (p.target.val.map (·.val)) (p.spans.val.map absSpan)
          (out.val.map (·.val)) ∧
      buffer.length = out.length ∧ EncodedPolicy p.policy r ⦄ := by
  unfold encoding.encode
  step
  step
  split
  · rename_i actual
    cases r with
    | Err e => simp at cf_post
    | Ok sizes =>
      have he : actual = sizes := by simpa using cf_post
      subst sizes
      simp only [Spec.Encoding.spool, List.length_map] at r_post
      cases hf : Spec.Encoding.preflight Usize.max (absLimits limits) p.source.length
          p.target.length (p.spans.val.map absSpan) out.length with
      | error e => simp [hf, absEncodeResult] at r_post
      | ok sizes =>
        simp only [hf, absEncodeResult, Prod.mk.injEq, Except.ok.injEq] at r_post
        obtain ⟨hs, hc⟩ := (Spec.Encoding.preflight_ok_iff _ _ _ _ _ _ _).mp hf
        have hsize := ((Spec.Encoding.storage_ok_iff _ _ _ _ _ _).mp hs).2.2.2.2.2
        have hpayload : actual.payload.val = Spec.Plan.payloadSize (p.spans.val.map absSpan) := by
          have he := r_post.1.trans hsize
          exact congrArg Spec.Encoding.Storage.payload he
        have htotal : actual.total.val = 144 + Spec.Plan.payloadSize (p.spans.val.map absSpan) := by
          have he := r_post.1.trans hsize
          exact congrArg Spec.Encoding.Storage.total he
        have hcapacity : actual.total.val ≤ out.length := by
          rw [← r_post.1] at hc
          exact hc
        unfold plan.ValidatedPlan.impl.source plan.ValidatedPlan.impl.target
        step with hp _
        step with hp _
        step
        have hslice_length : s2.length = actual.payload.val := by scalar_tac
        step with hp _
        unfold plan.ValidatedPlan.impl.spans
        try unfold plan.ValidatedPlan.impl.policy
        step*
        have ht : Spec.Vdp1.targetCount (p.spans.val.map absSpan) ≤
            (p.target.val.map (·.val)).length := by simpa using Nat.le_of_eq wf.2.sound.2.1
        have hpl := Spec.Plan.payload_length _ _
          (Nat.le_of_eq (Spec.Plan.literals_length _ _ ht).symm)
        have hexact : s2.val.map (·.val) = Spec.Vdp1.payload
            (Spec.Plan.literals (p.target.val.map (·.val)) (p.spans.val.map absSpan))
            (p.spans.val.map absSpan) := by
          rw [s2_post]
          simp only [List.slice, List.map_take, List.map_drop, r_post.2, htotal,
            Nat.add_sub_cancel_left, ← hpl, Spec.Encoding.staged]
          try exact Spec.Encoding.staged_payload _ _
        have hheader : encodedHeader
            ⟨i1, i3, i5, i6⟩ s target_digest payload_digest =
            (Spec.Plan.lower digest (p.source.val.map (·.val)) (p.target.val.map (·.val))
              (p.spans.val.map absSpan)).header := by
          simp only [encodedHeader, i1_post, i3_post, i5_post, i6_post, usize_cast_u64_val,
            s_post, target_digest_post, payload_digest_post, hexact, Spec.Plan.lower,
            List.length_map, hpayload, hpl, Slice.len, Slice.length]
          simp
        have hh : (Spec.Plan.lower digest (p.source.val.map (·.val))
            (p.target.val.map (·.val)) (p.spans.val.map absSpan)).header.encode.length = 144 := by
          rw [← hheader]
          apply Spec.Vdp1.Header.encode_length <;> simp [encodedHeader]
        refine ⟨?_, by scalar_tac, by try rfl⟩
        simp only [Spec.Encoding.encode, List.length_map, hf, absEncodeResult, absEncoded,
          r_post.1, Prod.mk.injEq, true_and]
        rw [out2_post]
        -- Apply the composition lemma only after matching the actual header.
        -- A swapped digest must leave false equality, not expensive defeq work.
        try
          rw [hheader, r_post.2]
          exact Spec.Encoding.finalize_staged _ _ _ hh
  · rename_i residual
    cases r with
    | Ok sizes => simp at cf_post
    | Err e =>
      have he : residual = .Err e := by simpa using cf_post
      subst residual
      simp only [Spec.Encoding.spool, List.length_map] at r_post
      cases hf : Spec.Encoding.preflight Usize.max (absLimits limits) p.source.length
          p.target.length (p.spans.val.map absSpan) out.length with
      | ok sizes => simp [hf, absEncodeResult] at r_post
      | error err =>
        simp only [hf, absEncodeResult, Prod.mk.injEq, Except.error.injEq] at r_post
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        step*
        simp only [Spec.Encoding.encode, List.length_map, hf, absEncodeResult,
          Prod.mk.injEq, EncodedPolicy]
        exact ⟨⟨congrArg Except.error r_post.1, r_post.2⟩, r_post1, trivial⟩

end VerifiedDiff.Refinement
