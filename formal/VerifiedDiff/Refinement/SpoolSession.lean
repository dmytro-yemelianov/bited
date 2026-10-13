import VerifiedDiff.Refinement.Spool
import VerifiedDiff.Refinement.Finalize
import VerifiedDiff.Proofs.SpoolSession

/-! The bounded spool session (ADR 0017): one record cost, the header plan, the
    record loop, and the session advance against the closed staging. -/

open Aeneas Aeneas.Std Result WP
open VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust

namespace VerifiedDiff.Refinement

@[step] theorem record_cost_spec (span : vdiff_contracts.span.Span)
    (hs : span.kind = vdiff_contracts.span.Kind.Insert → span.len.val + 9 ≤ Usize.max) :
    encoding.record_cost span ⦃ r => r.val = Spec.Plan.payloadSize [absSpan span] ⦄ := by
  unfold encoding.record_cost
  obtain ⟨k, n⟩ := span
  cases k <;> dsimp only <;> step* <;> simp_all [absSpan, absKind, Spec.Plan.payloadSize, Spec.insertLength]

@[step] theorem header_plan_spec (cleared : Bool) (grant : Usize) :
    encoding.header_plan cleared grant ⦃ r => match r with
      | (c, cl, b) => c = (cleared || decide (144 ≤ grant.val)) ∧
          cl.val = (if cleared then 0 else if 144 ≤ grant.val then 144 else 0) ∧
          b.val = (if cleared then grant.val else if 144 ≤ grant.val then grant.val - 144 else 0) ⦄ := by
  unfold encoding.header_plan
  split
  · simp_all
  · split
    · step*
      all_goals simp_all
    · simp_all

@[step] theorem finished_spec (cleared : Bool) (index len : Usize) :
    encoding.finished cleared index len ⦃ r => r = (cleared && decide (index.val = len.val)) ⦄ := by
  unfold encoding.finished
  split <;> simp_all [UScalar.eq_equiv]

set_option maxRecDepth 8192 in
/-- The record loop stages the records it can, in order, from the cursor: the
    bytes written are the specification's traversal of the staged records, the
    cursors and the budget move by exactly those records, and the loop stops
    only where the next record does not fit the budget or the spans end. -/
theorem stage_records_loop_spec (target : Slice U8) (spans : Slice vdiff_contracts.span.Span)
    (out : Slice U8) (t dest i left : Usize)
    (hi : i.val ≤ spans.length)
    (ht : t.val + Spec.Vdp1.targetCount ((spans.val.drop i.val).map absSpan) ≤ target.length)
    (hd : dest.val + Spec.Plan.payloadSize ((spans.val.drop i.val).map absSpan) ≤ out.length) :
    encoding.stage_records_loop target spans out t dest i left ⦃ x =>
      x.1.val.map (·.val) = Spec.write (out.val.map (·.val)) dest.val
        (Spec.Encoding.payloadFrom ((target.val.map (·.val)).drop t.val)
          (((spans.val.drop i.val).map absSpan).take (x.2.2.2.1.val - i.val))) ∧
      x.1.length = out.length ∧
      i.val ≤ x.2.2.2.1.val ∧ x.2.2.2.1.val ≤ spans.length ∧
      x.2.1.val = t.val + Spec.Vdp1.targetCount
        (((spans.val.drop i.val).map absSpan).take (x.2.2.2.1.val - i.val)) ∧
      x.2.2.1.val = dest.val + Spec.Plan.payloadSize
        (((spans.val.drop i.val).map absSpan).take (x.2.2.2.1.val - i.val)) ∧
      x.2.2.2.2.val + Spec.Plan.payloadSize
        (((spans.val.drop i.val).map absSpan).take (x.2.2.2.1.val - i.val)) = left.val ∧
      (x.2.2.2.1.val < spans.length →
        x.2.2.2.2.val < Spec.Plan.payloadSize (((spans.val.drop x.2.2.2.1.val).map absSpan).take 1)) ⦄ := by
  unfold encoding.stage_records_loop
  dsimp only
  split
  · rename_i hlt
    have hlt' : i.val < spans.length := by scalar_tac
    have htl : target.length = target.val.length := rfl
    have hol : out.length = out.val.length := rfl
    have hpeel : (spans.val.drop i.val).map absSpan =
        absSpan (spans.val[i.val]'hlt') :: (spans.val.drop (i.val + 1)).map absSpan := by
      rw [List.drop_eq_getElem_cons hlt', List.map_cons]
    rw [hpeel, Spec.Encoding.targetCount_cons] at ht
    rw [hpeel, Spec.Encoding.payloadSize_cons] at hd
    step as ⟨s, hs⟩
    have hsv : spans.val[i.val]'hlt' = s := by
      rw [← hs]
    have hcost_bound : s.kind = vdiff_contracts.span.Kind.Insert → s.len.val + 9 ≤ Usize.max := by
      intro hk
      have hl := Slice.length_ineq out
      rw [hsv] at hd
      simp [absSpan, absKind, hk, Spec.Plan.payloadSize, Spec.insertLength] at hd
      omega
    apply WP.spec_bind (record_cost_spec s hcost_bound)
    rintro c hc
    split
    · rename_i hfit
      apply WP.spec_bind (record_cost_spec s hcost_bound)
      rintro cost hcost2
      rw [hsv] at hd ht
      have ht1 : t.val + Spec.Encoding.advance (absSpan s) ≤ target.length := by
        simp only [Spec.Encoding.advance] at ht ⊢
        omega
      have hd1 : dest.val + 9 + (if (absSpan s).kind = .insert then (absSpan s).count else 0)
          ≤ out.length := by
        omega
      apply WP.spec_bind (write_span_spec target s t out dest ht1 hd1)
      rintro ⟨⟨t1, dest1⟩, out1⟩ ⟨h1, h2, h3, h4⟩
      dsimp only at h1 h2 h3 h4
      have hadv_le : Spec.Encoding.advance (absSpan s) ≤
          ((target.val.map (·.val)).drop t.val).length := by
        simp only [List.length_drop, List.length_map]
        simp only [Spec.Encoding.advance] at ht1 ⊢
        omega
      have hcl := Spec.Encoding.chunk_length ((target.val.map (·.val)).drop t.val) (absSpan s)
        hadv_le
      step as ⟨index1, hidx⟩
      have hidx1 : index1.val = i.val + 1 := by
        rw [hidx]
      step as ⟨left1, hleft⟩
      have hi1 : index1.val ≤ spans.length := by omega
      have ht2 : t1.val + Spec.Vdp1.targetCount ((spans.val.drop (i.val + 1)).map absSpan)
          ≤ target.length := by
        omega
      have hd2 : dest1.val + Spec.Plan.payloadSize ((spans.val.drop (i.val + 1)).map absSpan)
          ≤ out1.length := by
        rw [h4]
        omega
      have hL : (spans.val.drop i.val).map absSpan =
          absSpan s :: (spans.val.drop (i.val + 1)).map absSpan := by
        rw [hpeel, hsv]
      have ht3 : t1.val + Spec.Vdp1.targetCount ((spans.val.drop index1.val).map absSpan)
          ≤ target.length := by
        rw [hidx1]
        exact ht2
      have hd3 : dest1.val + Spec.Plan.payloadSize ((spans.val.drop index1.val).map absSpan)
          ≤ out1.length := by
        rw [hidx1]
        exact hd2
      apply spec_mono (stage_records_loop_spec target spans out1 t1 dest1 index1 left1 hi1 ht3 hd3)
      rintro x ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩
      rw [hidx1] at p1 p3 p5 p6 p7
      have hkey : ∀ k, i.val + 1 ≤ k →
          ((spans.val.drop i.val).map absSpan).take (k - i.val) =
            absSpan s :: ((spans.val.drop (i.val + 1)).map absSpan).take (k - (i.val + 1)) := by
        intro k hk
        rw [hL, show k - i.val = (k - (i.val + 1)) + 1 by omega, List.take_succ_cons]
      have hcostv : cost.val = 9 + (if (absSpan s).kind = .insert then (absSpan s).count else 0) := by
        rw [hcost2, Spec.Encoding.payloadSize_cons]
        simp [Spec.Plan.payloadSize, Spec.insertLength]
      have hdt : ((target.val.map (·.val)).drop t.val).drop (Spec.Encoding.advance (absSpan s)) =
          (target.val.map (·.val)).drop t1.val := by
        rw [h1, List.drop_drop]
      have hle : dest.val + (Spec.Encoding.chunk ((target.val.map (·.val)).drop t.val)
          (absSpan s)).length ≤ (out.val.map (·.val)).length := by
        simp only [List.length_map]
        omega
      refine ⟨?_, ?_, by omega, p4, ?_, ?_, ?_, p8⟩
      · rw [p1, h3, h2, hkey x.2.2.2.1.val p3, Spec.Encoding.payloadFrom, hdt]
        exact Spec.write_append _ _ _ _ hle
      · rw [p2, h4]
      · rw [p5, hkey x.2.2.2.1.val p3, Spec.Encoding.targetCount_cons, h1]
        omega
      · rw [p6, hkey x.2.2.2.1.val p3, Spec.Encoding.payloadSize_cons, h2, hcl]
        omega
      · rw [hkey x.2.2.2.1.val p3, Spec.Encoding.payloadSize_cons]
        omega
    · rename_i hnofit
      have hnofit' : left.val < c.val := by
        have hle := UScalar.le_equiv c left
        simp only [hnofit, false_iff, not_le] at hle
        omega
      have hc' : c.val = Spec.Plan.payloadSize [absSpan s] := hc
      have hone : ((spans.val.drop i.val).map absSpan).take 1 = [absSpan s] := by
        rw [hpeel, hsv]
        rfl
      simp only [WP.spec_ok]
      refine ⟨?_, ?_, le_refl _, hlt'.le, ?_, ?_, ?_, ?_⟩
      · simp [Spec.write, Spec.Encoding.payloadFrom]
      · simp
      · simp [Nat.sub_self, List.take_zero, Spec.Vdp1.targetCount]
      · simp [Nat.sub_self, List.take_zero, Spec.Plan.payloadSize, Spec.insertLength]
      · simp [Nat.sub_self, List.take_zero, Spec.Plan.payloadSize, Spec.insertLength]
      · intro _
        rw [hone, ← hc']
        exact hnofit'
  · rename_i hge
    have hge' : spans.length ≤ i.val := by scalar_tac
    have hnil : (spans.val.drop i.val) = [] := List.drop_eq_nil_of_le hge'
    have hi' : i.val = spans.length := by omega
    simp only [hnil, List.map_nil, List.take_nil, WP.spec_ok, Nat.sub_self, List.take_zero,
      Spec.Encoding.payloadFrom, Spec.Vdp1.targetCount, Spec.Plan.payloadSize,
      Spec.write, List.append_nil, List.take_append_drop, List.length_map, List.length_nil]
    refine ⟨?_, ?_, le_refl _, by omega, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp [Spec.insertLength]
    · simp [Spec.insertLength]
    · simp [Spec.insertLength]
    · intro h
      omega
termination_by spans.length - i.val
decreasing_by all_goals (first | omega | scalar_decr_tac)

/-- The record stage in the wrapper's result shape: positions first, then the buffer. -/
theorem stage_records_spec (target : Slice U8) (spans : Slice vdiff_contracts.span.Span)
    (out : Slice U8) (t dest i left : Usize)
    (hi : i.val ≤ spans.length)
    (ht : t.val + Spec.Vdp1.targetCount ((spans.val.drop i.val).map absSpan) ≤ target.length)
    (hd : dest.val + Spec.Plan.payloadSize ((spans.val.drop i.val).map absSpan) ≤ out.length) :
    encoding.stage_records target spans out t dest i left ⦃ x =>
      x.2.val.map (·.val) = Spec.write (out.val.map (·.val)) dest.val
        (Spec.Encoding.payloadFrom ((target.val.map (·.val)).drop t.val)
          (((spans.val.drop i.val).map absSpan).take (x.1.2.2.1.val - i.val))) ∧
      x.2.length = out.length ∧
      i.val ≤ x.1.2.2.1.val ∧ x.1.2.2.1.val ≤ spans.length ∧
      x.1.1.val = t.val + Spec.Vdp1.targetCount
        (((spans.val.drop i.val).map absSpan).take (x.1.2.2.1.val - i.val)) ∧
      x.1.2.1.val = dest.val + Spec.Plan.payloadSize
        (((spans.val.drop i.val).map absSpan).take (x.1.2.2.1.val - i.val)) ∧
      x.1.2.2.2.val + Spec.Plan.payloadSize
        (((spans.val.drop i.val).map absSpan).take (x.1.2.2.1.val - i.val)) = left.val ∧
      (x.1.2.2.1.val < spans.length →
        x.1.2.2.2.val < Spec.Plan.payloadSize (((spans.val.drop x.1.2.2.1.val).map absSpan).take 1)) ⦄ := by
  unfold encoding.stage_records
  apply WP.spec_bind (stage_records_loop_spec target spans out t dest i left hi ht hd)
  rintro ⟨o, t1, d1, i1, l1⟩ ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩
  step*

/-- One bounded advance refines the session: the invariant is kept, the buffer
    gains exactly the bytes between the cursors, the work is those bytes and at
    most the grant, and the spool is done exactly when every record is staged. -/
theorem spool_advance_spec (p : plan.ValidatedPlan) (st : encoding.SpoolState) (out : Slice U8)
    (grant : Usize)
    (hinv : SpoolInv p.target p.spans out st.cleared st.index st.t st.dest) :
    encoding.spool_advance p st out grant ⦃ x =>
      SpoolInv p.target p.spans x.2 x.1.2.cleared x.1.2.index x.1.2.t x.1.2.dest ∧
      x.2.length = out.length ∧
      (x.2.val.map (·.val)) =
        (Stage (p.target.val.map (·.val)) (p.spans.val.map absSpan)).take
            (if x.1.2.cleared then x.1.2.dest.val else 0) ++
          (out.val.map (·.val)).drop (if x.1.2.cleared then x.1.2.dest.val else 0) ∧
      x.1.1.work_used.val ≤ grant.val ∧
      x.1.1.work_used.val = (if x.1.2.cleared then x.1.2.dest.val else 0) -
        (if st.cleared then st.dest.val else 0) ∧
      (x.1.1.done = (x.1.2.cleared && decide (x.1.2.index.val = p.spans.val.length))) ⦄ := by
  obtain ⟨hidx, hnc, hcl0, hbuf, hcap, htc⟩ := hinv
  unfold encoding.spool_advance
  apply WP.spec_bind (header_plan_spec st.cleared grant)
  rintro ⟨c, cl, b⟩ ⟨hc1, hcl, hb⟩
  step as ⟨s, s_post⟩
  have hs144 : s.length = 144 := by
    rw [s_post]
    simp [Slice.length, Array.val_to_slice, Array.repeat_val]
  have hclb : cl.val ≤ out.length := by
    rw [hcl]
    split_ifs <;> omega
  have hcs : 0 + cl.val ≤ s.length := by
    rw [hs144, hcl]
    split_ifs <;> simp_all
  apply WP.spec_bind (copy_spec s 0#usize cl out 0#usize hcs (by simpa using hclb))
  rintro out1 out1_post
  have hol1 : out1.length = out.length := by
    have h0 : (0#usize : Usize).val = 0 := rfl
    have hsl : out.length = out.val.length := rfl
    have hw := VerifiedDiff.Spec.write_length out.val ((s.val.drop 0).take cl.val) 0
      (by simp only [Nat.zero_add, List.length_take, List.length_drop]; omega)
    show out1.val.length = out.val.length
    rw [out1_post]
    simp only [h0]
    exact hw
  have hmap : ∀ k, (p.spans.val.drop k).map absSpan = (p.spans.val.map absSpan).drop k :=
    fun k => List.map_drop
  have hsplit : st.t.val + Spec.Vdp1.targetCount ((p.spans.val.drop st.index.val).map absSpan) =
        Spec.Vdp1.targetCount (p.spans.val.map absSpan) ∧
      st.dest.val + Spec.Plan.payloadSize ((p.spans.val.drop st.index.val).map absSpan) =
        144 + Spec.Plan.payloadSize (p.spans.val.map absSpan) := by
    rw [hmap]
    cases hst : st.cleared
    · obtain ⟨h0, ht0, hd0⟩ := hnc hst
      rw [h0, ht0, hd0]
      simp
    · obtain ⟨ht1, hd1⟩ := hcl0 hst
      have hs1 := VerifiedDiff.Spec.Encoding.targetCount_take_add_drop (p.spans.val.map absSpan) st.index.val
      have hs2 := VerifiedDiff.Spec.Encoding.payloadSize_take_add_drop (p.spans.val.map absSpan) st.index.val
      rw [ht1, hd1]
      omega
  unfold plan.ValidatedPlan.impl.target plan.ValidatedPlan.impl.spans
  step*
  refine WP.spec_bind (stage_records_spec p.target p.spans out1 st.t st.dest st.index b hidx
    (by rw [hsplit.1]; exact htc) (by rw [hsplit.2, hol1]; exact hcap)) ?_
  rintro ⟨⟨t2, dest2, index2, left2⟩, out2⟩ ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩
  dsimp only at q1 q2 q3 q4 q5 q6 q7 q8
  have hlb : left2.val ≤ b.val := by omega
  have hcb : cl.val + b.val ≤ grant.val := by
    rw [hcl, hb]
    split_ifs <;> omega
  have hcm : cl.val + (b.val - left2.val) ≤ Usize.max := by
    have hgb : grant.val ≤ Usize.max := by scalar_tac
    omega
  step*
  have hsv : s.val = List.replicate 144 0#u8 := by
    rw [s_post]
    simp [Array.val_to_slice, Array.repeat_val]
  have hcl144 : cl.val ≤ 144 := by
    rw [hcl]
    split_ifs <;> omega
  have h0 : (0#usize : Usize).val = 0 := rfl
  have hZ : out1.val = List.replicate cl.val 0#u8 ++ out.val.drop cl.val := by
    rw [out1_post, hsv, h0]
    rw [List.drop_zero, List.take_replicate, Nat.min_eq_left hcl144]
    simp only [Spec.write, List.take_zero, List.nil_append, List.length_replicate, Nat.zero_add]
  simp only [hmap] at q1 q5 q6 q7 q8
  have hwork : work.val = cl.val + (b.val - left2.val) := by
    rw [work_post, i_post]
  have hkeyL : ((p.spans.val.map absSpan).take index2.val) =
      (p.spans.val.map absSpan).take st.index.val ++
        ((p.spans.val.map absSpan).drop st.index.val).take (index2.val - st.index.val) := by
    rw [← List.take_add]
    congr 1
    omega
  have hLr := VerifiedDiff.Spec.Encoding.targetCount_take_add_drop
    ((p.spans.val.map absSpan).drop st.index.val) (index2.val - st.index.val)
  have hLp := VerifiedDiff.Spec.Encoding.payloadSize_take_add_drop
    ((p.spans.val.map absSpan).drop st.index.val) (index2.val - st.index.val)
  have htL : Spec.Vdp1.targetCount (p.spans.val.map absSpan) ≤ p.target.length := htc
  have hPlen_ok : st.t.val + Spec.Vdp1.targetCount (((p.spans.val.map absSpan).drop st.index.val).take
      (index2.val - st.index.val)) ≤ (p.target.val.map (·.val)).length := by
    have h1 := hsplit.1
    rw [hmap] at h1
    have htl : p.target.length = (p.target.val.map (·.val)).length := by simp
    omega
  have hPlen : (Spec.Encoding.payloadFrom ((p.target.val.map (·.val)).drop st.t.val)
      (((p.spans.val.map absSpan).drop st.index.val).take (index2.val - st.index.val))).length =
      Spec.Plan.payloadSize (((p.spans.val.map absSpan).drop st.index.val).take
        (index2.val - st.index.val)) := by
    apply VerifiedDiff.Spec.Encoding.payloadFrom_length
    simp only [List.length_drop, List.length_map]
    simp only [List.length_map] at hPlen_ok
    omega
  cases hst : st.cleared
  · have hidx0 : st.index.val = 0 := (hnc hst).1
    have ht0 : st.t.val = 0 := (hnc hst).2.1
    have hd0 : st.dest.val = 144 := (hnc hst).2.2
    by_cases hgr : 144 ≤ grant.val
    · have hc' : c = true := by simp [hc1, hst, hgr]
      have hcl' : cl.val = 144 := by simp [hcl, hst, hgr]
      have hb' : b.val = grant.val - 144 := by simp [hb, hst, hgr]
      have hZ' : out1.val = List.replicate 144 0#u8 ++ out.val.drop 144 := by
        rw [hZ, hcl']
      have hq1 : out2.val.map (·.val) = Spec.write (out1.val.map (·.val)) 144
          (Spec.Encoding.payloadFrom (p.target.val.map (·.val)) ((p.spans.val.map absSpan).take index2.val)) := by
        rw [q1, hidx0, ht0, hd0]
        simp
      have hP : (Spec.Encoding.payloadFrom (p.target.val.map (·.val))
          ((p.spans.val.map absSpan).take index2.val)).length =
          Spec.Plan.payloadSize ((p.spans.val.map absSpan).take index2.val) := by
        apply VerifiedDiff.Spec.Encoding.payloadFrom_length
        have := VerifiedDiff.Spec.Encoding.targetCount_take_add_drop (p.spans.val.map absSpan) index2.val
        have htl : p.target.length = p.target.val.length := rfl
        simp only [List.length_map]
        omega
      have hdest2'' : dest2.val = 144 + Spec.Plan.payloadSize ((p.spans.val.map absSpan).take index2.val) := by
        rw [q6, hidx0, hd0]
        simp
      have hmapZ : out1.val.map (fun x => x.val) =
          List.replicate 144 (0 : ℕ) ++ (out.val.map (fun x => x.val)).drop 144 := by
        rw [hZ']
        simp [List.map_append, List.map_drop]
      have hStage2 : (Stage (p.target.val.map (·.val)) (p.spans.val.map absSpan)).take dest2.val =
          List.replicate 144 0 ++ Spec.Encoding.payloadFrom (p.target.val.map (·.val))
            ((p.spans.val.map absSpan).take index2.val) := by
        unfold Stage
        rw [hdest2'']
        exact VerifiedDiff.Spec.Encoding.stage_take_payload _ _ _ (by simpa using htc)
      have hbufeq : out2.val.map (·.val) =
          (Stage (p.target.val.map (·.val)) (p.spans.val.map absSpan)).take dest2.val ++
            (out.val.map (·.val)).drop dest2.val := by
        rw [hq1, hmapZ, hStage2]
        unfold Spec.write
        rw [hP, hdest2'']
        have htk : ∀ X : List ℕ, (List.replicate 144 (0 : ℕ) ++ X).take 144 =
            List.replicate 144 (0 : ℕ) := fun X => List.take_left' (by simp)
        have hdr : ∀ (X : List ℕ) (n : ℕ), (List.replicate 144 (0 : ℕ) ++ X).drop (144 + n) =
            X.drop n := by
          intro X n
          simp [List.drop_append]
        rw [htk, hdr, List.drop_drop]
      have hfin_len : out2.length = out.length := by
        rw [q2, hol1]
      have ht2 : t2.val = Spec.Vdp1.targetCount ((p.spans.val.map absSpan).take index2.val) := by
        rw [q5, ht0, hidx0]
        simp
      have hR7 : Spec.Plan.payloadSize (List.take (index2.val - st.index.val)
          (List.drop st.index.val (List.map absSpan p.spans.val))) =
          Spec.Plan.payloadSize (List.take index2.val (List.map absSpan p.spans.val)) := by
        rw [hidx0, Nat.sub_zero, List.drop_zero]
      have hStage_len : (Stage (p.target.val.map (·.val)) (p.spans.val.map absSpan)).length =
          144 + Spec.Plan.payloadSize (p.spans.val.map absSpan) := by
        unfold Stage
        rw [List.length_append, List.length_replicate,
          VerifiedDiff.Spec.Encoding.payloadFrom_length _ _ (by simpa using htc)]
      have hbuf_cur : (out2.val.map (·.val)).take dest2.val =
          (Stage (p.target.val.map (·.val)) (p.spans.val.map absSpan)).take dest2.val := by
        rw [hbufeq]
        apply List.take_left'
        rw [List.length_take, hStage_len]
        have := VerifiedDiff.Spec.Encoding.payloadSize_take_add_drop (p.spans.val.map absSpan) index2.val
        omega
      simp only [hc']
      refine ⟨⟨q4, fun h => absurd h (by decide), fun _ => ⟨ht2, hdest2''⟩, hbuf_cur,
          (by rw [hfin_len]; exact hcap), htc⟩,
        hfin_len, hbufeq, ?_, ?_, (by rw [done1_post, hc']; simp)⟩
      · omega
      · simp only [hst, Bool.false_eq_true, if_false, if_true, Nat.sub_zero]
        omega
    · have hc' : c = false := by simp [hc1, hst, hgr]
      have hcl' : cl.val = 0 := by simp [hcl, hst, hgr]
      have hb' : b.val = 0 := by simp [hb, hst, hgr]
      have hZ' : out1.val = out.val := by
        rw [hZ, hcl']
        simp
      have hge : ∀ l : List Spec.Span, 9 * l.length ≤ Spec.Plan.payloadSize l := by
        intro l
        unfold Spec.Plan.payloadSize
        omega
      have hi2 : index2.val = 0 := by
        have h0 := hge ((p.spans.val.map absSpan).take index2.val)
        have hl : ((p.spans.val.map absSpan).take index2.val).length = index2.val := by
          rw [List.length_take, List.length_map]
          have : index2.val ≤ p.spans.val.length := q4
          omega
        rw [hl] at h0
        have hz : Spec.Plan.payloadSize (List.take (index2.val - st.index.val)
            (List.drop st.index.val (List.map absSpan p.spans.val))) = 0 := by
          omega
        rw [hidx0, Nat.sub_zero, List.drop_zero] at hz
        omega
      have hdest2''' : dest2.val = 144 := by
        rw [q6, hidx0, hd0, hi2]
        simp [Spec.Plan.payloadSize, Spec.insertLength]
      have ht2 : t2.val = 0 := by
        rw [q5, ht0, hidx0, hi2]
        simp [Spec.Vdp1.targetCount]
      have hq1 : out2.val.map (·.val) = out.val.map (·.val) := by
        rw [q1, hidx0, hd0, hi2, hZ', ht0]
        simp [Spec.write, Spec.Encoding.payloadFrom]
      have hfin_len : out2.length = out.length := by
        rw [q2, hol1]
      simp only [hc', Bool.false_eq_true, if_false]
      refine ⟨⟨q4, fun _ => ⟨hi2, ht2, hdest2'''⟩, fun h => absurd h (by decide), ?_, ?_, htc⟩,
        hfin_len, ?_, ?_, ?_, (by rw [done1_post, hc']; simp)⟩
      · rw [if_neg (by decide)]
        simp
      · rw [hfin_len]
        exact hcap
      · rw [hq1]
        simp
      · omega
      · (try simp only [hst, Bool.false_eq_true, if_false, ↓reduceIte])
        omega
  · have hc' : c = true := by simp [hc1, hst]
    have hcl0' : cl.val = 0 := by simp [hcl, hst]
    have hb' : b.val = grant.val := by simp [hb, hst]
    obtain ⟨ht1, hd1⟩ := hcl0 hst
    have hout1 : out1.val = out.val := by
      rw [hZ, hcl0']
      simp
    have hbuf_take : (out.val.map (·.val)).take st.dest.val =
        (Stage (p.target.val.map (·.val)) (p.spans.val.map absSpan)).take st.dest.val := by
      have h := hbuf
      simp only [hst, if_true] at h
      exact h
    have hStage_dest : (Stage (p.target.val.map (·.val)) (p.spans.val.map absSpan)).take st.dest.val =
        List.replicate 144 0 ++ Spec.Encoding.payloadFrom (p.target.val.map (·.val))
          ((p.spans.val.map absSpan).take st.index.val) := by
      unfold Stage
      rw [hd1]
      exact VerifiedDiff.Spec.Encoding.stage_take_payload _ _ _ (by simpa using htc)
    have hdest2 : dest2.val = st.dest.val + Spec.Plan.payloadSize
        (((p.spans.val.map absSpan).drop st.index.val).take (index2.val - st.index.val)) := q6
    have hsplit_t : Spec.Encoding.payloadFrom (p.target.val.map (·.val))
        ((p.spans.val.map absSpan).take index2.val) =
        Spec.Encoding.payloadFrom (p.target.val.map (·.val)) ((p.spans.val.map absSpan).take st.index.val) ++
          Spec.Encoding.payloadFrom ((p.target.val.map (·.val)).drop st.t.val)
            (((p.spans.val.map absSpan).drop st.index.val).take (index2.val - st.index.val)) := by
      rw [hkeyL, VerifiedDiff.Spec.Encoding.payloadFrom_append, ← ht1]
    have hdest2' : dest2.val = 144 + Spec.Plan.payloadSize ((p.spans.val.map absSpan).take index2.val) := by
      rw [hdest2, hd1, hkeyL, VerifiedDiff.Spec.Encoding.payloadSize_append]
      omega
    have hStage_dest2 : (Stage (p.target.val.map (·.val)) (p.spans.val.map absSpan)).take dest2.val =
        List.replicate 144 0 ++ Spec.Encoding.payloadFrom (p.target.val.map (·.val))
          ((p.spans.val.map absSpan).take index2.val) := by
      unfold Stage
      rw [hdest2']
      exact VerifiedDiff.Spec.Encoding.stage_take_payload _ _ _ (by simpa using htc)
    have hbufeq : out2.val.map (·.val) =
        (Stage (p.target.val.map (·.val)) (p.spans.val.map absSpan)).take dest2.val ++
          (out.val.map (·.val)).drop dest2.val := by
      rw [q1, hout1, hStage_dest2, hsplit_t, ← List.append_assoc, ← hStage_dest, ← hbuf_take]
      unfold Spec.write
      rw [hPlen, ← hdest2]
    have hfin_len : out2.length = out.length := by
      rw [q2, hol1]
    have ht2 : t2.val = Spec.Vdp1.targetCount ((p.spans.val.map absSpan).take index2.val) := by
      rw [q5, ht1, hkeyL, VerifiedDiff.Spec.Encoding.targetCount_append]
    have hStage_len : (Stage (p.target.val.map (·.val)) (p.spans.val.map absSpan)).length =
        144 + Spec.Plan.payloadSize (p.spans.val.map absSpan) := by
      unfold Stage
      rw [List.length_append, List.length_replicate,
        VerifiedDiff.Spec.Encoding.payloadFrom_length _ _ (by simpa using htc)]
    have hdest2_le : dest2.val ≤ (Stage (p.target.val.map (·.val)) (p.spans.val.map absSpan)).length := by
      rw [hStage_len, hdest2']
      have := VerifiedDiff.Spec.Encoding.payloadSize_take_add_drop (p.spans.val.map absSpan) index2.val
      omega
    have hbuf_cur : (out2.val.map (·.val)).take dest2.val =
        (Stage (p.target.val.map (·.val)) (p.spans.val.map absSpan)).take dest2.val := by
      rw [hbufeq]
      apply List.take_left'
      rw [List.length_take, hStage_len]
      omega
    simp only [hc', if_true]
    refine ⟨⟨q4, fun h => absurd h (by decide), fun _ => ⟨ht2, hdest2'⟩, hbuf_cur,
        (by rw [hfin_len]; exact hcap), htc⟩,
      hfin_len, hbufeq, ?_, ?_, (by rw [done1_post, hc']; simp)⟩
    · omega
    · omega

/-- Starting a session admits the plan exactly as `spool` does: the cursor is
    at the header's end with nothing written, and the buffer holds room for the
    whole document. -/
theorem spool_start_spec (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits)
    (out : Slice U8) (wf : PlanWf p) :
    encoding.spool_start p limits out ⦃ r => match r with
      | .Ok st => st.cleared = false ∧ SpoolInv p.target p.spans out st.cleared st.index st.t st.dest
      | .Err _ => True ⦄ := by
  unfold encoding.spool_start
  have ht : Spec.Vdp1.targetCount (p.spans.val.map absSpan) ≤ p.target.length :=
    Nat.le_of_eq wf.2.sound.2.1
  apply WP.spec_bind (preflight_refines p limits (Slice.len out))
  rintro r hr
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
        simpa [absEncodeResult, Slice.len] using hr.symm
      obtain ⟨hs, hc⟩ := (Spec.Encoding.preflight_ok_iff _ _ _ _ _ _ _).mp hflight
      have heq := ((Spec.Encoding.storage_ok_iff _ _ _ _ _ _).mp hs).2.2.2.2.2
      have hd : 144 + Spec.Plan.payloadSize (p.spans.val.map absSpan) ≤ out.length := by
        rw [heq] at hc
        exact hc
      simp only [WP.spec_ok]
      exact ⟨trivial, Nat.zero_le _, fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd h (by decide),
        by simp, hd, ht⟩
  · rename_i residual
    cases r with
    | Ok sizes => simp at cf_post
    | Err e =>
      have he : residual = .Err e := by simpa using cf_post
      subst residual
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        bind_tc_ok]
      simp only [WP.spec_ok]

/-- The record at an in-range cursor: its one-element take is the record's
    specification, and its payload fits the word size when the whole payload does. -/
theorem next_record_fits (p : plan.ValidatedPlan) (idx : Usize) (hne : idx.val < p.spans.val.length)
    (hwin : Spec.Plan.payloadSize (p.spans.val.map absSpan) ≤ Usize.max) :
    List.take 1 (List.map absSpan (List.drop idx.val p.spans.val)) =
        [absSpan (p.spans.val[idx.val]'hne)] ∧
      Spec.Plan.payloadSize [absSpan (p.spans.val[idx.val]'hne)] ≤ Usize.max := by
  have hmlen : idx.val < (List.map absSpan p.spans.val).length := by simpa using hne
  have hone : List.take 1 (List.drop idx.val (List.map absSpan p.spans.val)) =
      [absSpan (p.spans.val[idx.val]'hne)] := by
    rw [List.drop_eq_getElem_cons hmlen]
    simp [List.getElem_map]
  have hone' : List.take 1 (List.map absSpan (List.drop idx.val p.spans.val)) =
      [absSpan (p.spans.val[idx.val]'hne)] := by
    rw [List.map_drop]
    exact hone
  refine ⟨hone', ?_⟩
  have hB := VerifiedDiff.Spec.Encoding.payloadSize_take_add_drop (p.spans.val.map absSpan) idx.val
  have hA := VerifiedDiff.Spec.Encoding.payloadSize_take_add_drop
    ((p.spans.val.map absSpan).drop idx.val) 1
  rw [← hone', List.map_drop]
  omega

/-- The next unit's cost is the header's 144 bytes before clearing, the record cost
    of the next span afterwards, and none once every record is staged. Admission
    bounds the payload by the word size, so the record arithmetic cannot wrap. -/
theorem spool_next_cost_spec (p : plan.ValidatedPlan) (st : encoding.SpoolState)
    (hidx : st.index.val ≤ p.spans.val.length)
    (hwin : Spec.Plan.payloadSize (p.spans.val.map absSpan) ≤ Usize.max) :
    encoding.spool_next_cost p st ⦃ r => match r with
      | none => st.cleared = true ∧ st.index.val = p.spans.val.length
      | some c => (st.cleared = false ∧ c.val = 144) ∨
          (st.cleared = true ∧ st.index.val < p.spans.val.length ∧
            c.val = Spec.Plan.payloadSize (((p.spans.val.drop st.index.val).map absSpan).take 1)) ⦄ := by
  unfold encoding.spool_next_cost
  cases hcl : st.cleared
  · simp only [WP.spec_ok]
    simp
  · unfold plan.ValidatedPlan.impl.spans
    step*
    case hs =>
      intro hk
      have hne : st.index.val < p.spans.val.length := by scalar_tac
      have hfit := next_record_fits p st.index hne hwin
      rw [s_post] at hk ⊢
      have hfit2 := hfit.2
      simp [Spec.Plan.payloadSize, Spec.insertLength, absSpan, absKind, hk] at hfit2
      omega
    · have hne : st.index.val < p.spans.val.length := by scalar_tac
      have hfit := next_record_fits p st.index hne hwin
      right
      refine ⟨hne, ?_⟩
      rw [i1_post, hfit.1, s_post]

/-- A step that completes the document writes exactly the bytes of the closed
    `spool`: the header cleared and the payload traversed span by span. -/
theorem spool_advance_done_matches (p : plan.ValidatedPlan) (st : encoding.SpoolState) (out : Slice U8)
    (grant : Usize)
    (hinv : SpoolInv p.target p.spans out st.cleared st.index st.t st.dest) :
    encoding.spool_advance p st out grant ⦃ x =>
      x.1.1.done = true →
        x.2.val.map (·.val) =
          Spec.write (out.val.map (·.val)) 0
            (Spec.Encoding.staged (p.target.val.map (·.val)) (p.spans.val.map absSpan)) ⦄ := by
  have htc := hinv.2.2.2.2.2
  apply spec_mono (spool_advance_spec p st out grant hinv)
  rintro x ⟨hinvx, -, hbuf, -, -, hdone⟩ hd
  have hdone' := hdone.symm.trans hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdone'
  obtain ⟨hcl, hidx⟩ := hdone'
  obtain ⟨-, -, hcl3, -, -, -⟩ := hinvx
  obtain ⟨-, hdest⟩ := hcl3 hcl
  have htake : (p.spans.val.map absSpan).take x.1.2.index.val = p.spans.val.map absSpan := by
    rw [hidx]
    apply List.take_of_length_le
    simp
  have hS : (Spec.Encoding.staged (p.target.val.map (·.val)) (p.spans.val.map absSpan)).length =
      144 + Spec.Plan.payloadSize (p.spans.val.map absSpan) := by
    rw [VerifiedDiff.Spec.Encoding.staged_eq_stage _ _ (by simpa using htc)]
    rw [List.length_append, List.length_replicate,
      VerifiedDiff.Spec.Encoding.payloadFrom_length _ _ (by simpa using htc)]
  rw [htake] at hdest
  simp only [hcl, if_true] at hbuf
  have hStg : Stage (p.target.val.map (·.val)) (p.spans.val.map absSpan) =
      Spec.Encoding.staged (p.target.val.map (·.val)) (p.spans.val.map absSpan) := by
    unfold Stage
    rw [VerifiedDiff.Spec.Encoding.staged_eq_stage _ _ (by simpa using htc)]
  rw [hStg] at hbuf
  rw [hbuf]
  unfold Spec.write
  rw [hdest, ← hS, List.take_length]
  simp

/-- A short output is refused, and the refusal writes nothing. -/
theorem finalize_short_spec (p : plan.ValidatedPlan) (payload : Usize) (out : Slice U8)
    (sd td pd : Array U8 32#usize) (hs : out.length < 144) :
    encoding.finalize p payload out sd td pd ⦃ r out' =>
      r = .Err vdiff_contracts.encoding.EncodeError.OutputCapacity ∧ out'.val = out.val ⦄ := by
  unfold encoding.finalize
  dsimp only
  split
  · simp only [WP.spec_ok]
    exact ⟨rfl, rfl⟩
  · rename_i hlt
    exfalso
    unfold encoding.FINALIZE_COST at hlt
    simp only [Slice.len, Slice.length] at hlt hs
    scalar_tac

/-- With room for the header, finalizing writes the header of the plan's lengths and
    the three digests at the start of the buffer, exactly as the closed encoder's
    header, and leaves the length unchanged. -/
theorem finalize_header_spec (p : plan.ValidatedPlan) (payload : Usize) (out : Slice U8)
    (sd td pd : Array U8 32#usize) (hd : 144 ≤ out.length) :
    encoding.finalize p payload out sd td pd ⦃ r out' =>
      r = .Ok () ∧ out'.length = out.length ∧
      ∃ h : vdiff_contracts.vdp1.Header,
        h.source_length.val = p.source.length ∧ h.target_length.val = p.target.length ∧
        h.operations.val = p.spans.length ∧ h.payload_length.val = payload.val ∧
        out'.val.map (·.val) = Spec.write (out.val.map (·.val)) 0 (encodedHeader h sd td pd).encode ⦄ := by
  unfold encoding.finalize
  dsimp only
  split
  · rename_i hlt
    exfalso
    unfold encoding.FINALIZE_COST at hlt
    simp only [Slice.len, Slice.length] at hlt hd
    scalar_tac
  unfold plan.ValidatedPlan.impl.source plan.ValidatedPlan.impl.target
    plan.ValidatedPlan.impl.spans
  step*
  refine ⟨?_, ⟨⟨i2, i4, i6, i7⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact out1_post1
  · show i2.val = p.source.length
    rw [i2_post, usize_cast_u64_val]
    rfl
  · show i4.val = p.target.length
    rw [i4_post, usize_cast_u64_val]
    rfl
  · show i6.val = p.spans.length
    rw [i6_post, usize_cast_u64_val]
    rfl
  · show i7.val = payload.val
    rw [i7_post, usize_cast_u64_val]
  · exact out1_post

/-- The same header claim over the specification's header of the plan's lengths and
    the given digests, without the existential witness. -/
theorem finalize_header_direct (p : plan.ValidatedPlan) (payload : Usize) (out : Slice U8)
    (sd td pd : Array U8 32#usize) (hd : 144 ≤ out.length) :
    encoding.finalize p payload out sd td pd ⦃ r out' =>
      r = .Ok () ∧ out'.length = out.length ∧
      out'.val.map (·.val) = Spec.write (out.val.map (·.val)) 0
        (Spec.Vdp1.Header.encode ⟨p.source.length, p.target.length, p.spans.length,
          payload.val, sd.val.map (·.val), td.val.map (·.val), pd.val.map (·.val)⟩) ⦄ := by
  apply spec_mono (finalize_header_spec p payload out sd td pd hd)
  rintro ⟨r, out'⟩ ⟨hr, hl, h, hs, ht, ho, hp, hw⟩
  refine ⟨hr, hl, ?_⟩
  rw [hw]
  simp only [encodedHeader, hs, ht, ho, hp]

end VerifiedDiff.Refinement
