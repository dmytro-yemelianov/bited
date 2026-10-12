import VerifiedDiff.Refinement.Abstraction
import VerifiedDiff.Refinement.Normalization
import VerifiedDiff.Proofs.Checking

/-! Refinement of the bounded checking session (ADR 0013). -/

open Aeneas Aeneas.Std Result WP
open VerifiedDiffRust.vdiff_check VerifiedDiffRust

namespace VerifiedDiff.Refinement


theorem checking_isEmpty_drop_of_le {α : Type} (l : List α) (k : ℕ) (h : l.length ≤ k) :
    (l.drop k).isEmpty = true := by
  simp [List.isEmpty_iff, List.drop_eq_nil_iff, h]

theorem checking_isEmpty_drop_of_lt {α : Type} (l : List α) (k : ℕ) (h : k < l.length) :
    (l.drop k).isEmpty = false := by
  cases he : (l.drop k).isEmpty with
  | false => rfl
  | true =>
    have := List.drop_eq_nil_iff.mp (List.isEmpty_iff.mp he)
    omega

theorem checking_usize_ne_val {a b : Usize} (h : a ≠ b) : a.val ≠ b.val :=
  fun hv => h (UScalar.eq_of_val_eq hv)

/-- The abstract head span is the image of the Rust span at the cursor. -/
theorem checking_head_span (spans : Slice vdiff_contracts.span.Span) (i : ℕ) (s : Spec.Span)
    (rest : List Spec.Span) (h : (spans.val.drop i).map absSpan = s :: rest) :
    ∃ a tail, spans.val.drop i = a :: tail ∧ absSpan a = s ∧ tail.map absSpan = rest := by
  cases hd : spans.val.drop i with
  | nil => simp [hd] at h
  | cons a tail =>
    refine ⟨a, tail, rfl, ?_, ?_⟩
    · simp [hd] at h
      exact h.1
    · simp [hd] at h
      exact h.2

@[step] theorem checking_terminal_spec (source target : Slice U8)
    (spans : Slice vdiff_contracts.span.Span) (c : plan.Cursor) :
    plan.terminal c ⦃ b => b = Spec.Checking.terminal (absCursor source target spans c) ⦄ := by
  unfold plan.terminal
  step*
  all_goals (rcases hcerr : c.error with _ | e <;> simp_all [absCursor, Spec.Checking.terminal])

/-- The session starts at the whole plan, with no cursor state yet. -/
@[step] theorem checking_start_spec (source target : Slice U8) (spans : Slice vdiff_contracts.span.Span)
    (policy : vdiff_contracts.plan.PolicyId) :
    plan.start source target spans policy ⦃ s =>
      s.source = source ∧ s.target = target ∧ s.spans = spans ∧ s.policy = policy ∧
      absSession s = Spec.Checking.initial (spans.val.map absSpan) source.val target.val ∧
      Good source target spans s.cursor ⦄ := by
  unfold plan.start
  step*
  simp [absSession, absCursor, Spec.Checking.initial, Good, Spec.Checking.Inv]

/-- Coverage: the source remainder and then the target remainder decide the
    outcome. Valid only when the head index is past every span. -/
@[step] theorem checking_finish_spec (source target : Slice U8)
    (spans : Slice vdiff_contracts.span.Span) (c : plan.Cursor)
    (hg : Good source target spans c) (hi : c.index.val = spans.val.length)
    (hc : c.comparing = false) (he : c.error = none) (hd : c.complete = false) :
    plan.finish source target c ⦃ c' =>
      absCursor source target spans c' =
        Spec.Checking.finishCoverage (absCursor source target spans c) ∧
      c'.index = c.index ∧ c'.s = c.s ∧ c'.t = c.t ∧ c'.comparing = c.comparing ⦄ := by
  have hk : spans.val.drop c.index.val = [] := List.drop_eq_nil_iff.mpr (by omega)
  have hb : c.s.val ≤ source.val.length ∧ c.t.val ≤ target.val.length := ⟨hg.2.1, hg.2.2.1⟩
  unfold plan.finish
  dsimp only
  split
  · rename_i h
    have hv : c.s.val < source.val.length :=
      Nat.lt_of_le_of_ne hg.2.1 (by simpa [bne_iff_ne] using h)
    simp only [WP.spec_ok]
    simp [absCursor, absPlanError, Spec.Checking.finishCoverage, checking_isEmpty_drop_of_lt _ _ hv, hk]
  · rename_i h
    have hsv : c.s.val = source.val.length := by simpa [bne_iff_ne] using h
    split
    · rename_i h2
      have htv : c.t.val < target.val.length :=
        Nat.lt_of_le_of_ne hg.2.2.1 (by simpa [bne_iff_ne] using h2)
      simp only [WP.spec_ok]
      simp [absCursor, absPlanError, Spec.Checking.finishCoverage, checking_isEmpty_drop_of_le _ _ hsv.symm.le,
        checking_isEmpty_drop_of_lt _ _ htv, hk]
    · rename_i h2
      have htv : c.t.val = target.val.length := by simpa [bne_iff_ne] using h2
      simp only [WP.spec_ok]
      simp [absCursor, absPlanError, Spec.Checking.finishCoverage, checking_isEmpty_drop_of_le _ _ hsv.symm.le,
        checking_isEmpty_drop_of_le _ _ htv.symm.le, hk]

/-- One KEEP byte: a mismatch latches, the last byte completes the span. -/
@[step] theorem checking_compare_spec (source target : Slice U8)
    (spans : Slice vdiff_contracts.span.Span) (c : plan.Cursor)
    (hg : Good source target spans c) (hc : c.comparing = true)
    (he : c.error = none) (hd : c.complete = false) :
    plan.compare source target spans c ⦃ c' =>
      absCursor source target spans c' =
        Spec.Checking.compareByte (absCursor source target spans c) ∧
      c'.index.val ≤ spans.val.length ∧ c'.s.val ≤ source.val.length ∧
        c'.t.val ≤ target.val.length ⦄ := by
  obtain ⟨s', rest, hs', hk, hpos, hoff, hal, hbl, hpre, hprev⟩ :=
    hg.2.2.2 hc (by simp [absCursor, he]) (by simp [absCursor, hd])
  obtain ⟨a, tail, hdrop, hsa, htail⟩ := checking_head_span spans c.index.val s' rest hs'
  have hget : spans.val[c.index.val]? = some a := by
    have := congrArg (fun l => l[0]?) hdrop
    simpa [List.getElem?_drop] using this
  have hidx : c.index.val < spans.val.length := (List.getElem?_eq_some_iff.mp hget).1
  have hlen : a.len.val = s'.count := by rw [← hsa]; rfl
  have hsrc : c.s.val + a.len.val ≤ source.val.length := by
    simp only [absCursor, List.length_drop] at hal
    omega
  have htgt : c.t.val + a.len.val ≤ target.val.length := by
    simp only [absCursor, List.length_drop] at hbl
    omega
  have hoffR : c.offset.val < a.len.val := by
    simp only [absCursor] at hoff
    omega
  have hsR : c.s.val + c.offset.val < source.val.length := by omega
  have htR : c.t.val + c.offset.val < target.val.length := by omega
  unfold plan.compare
  have hdrop1 : spans.val.drop (c.index.val + 1) = tail := by
    have := congrArg (List.drop 1) hdrop
    simpa [List.drop_drop] using this
  step*
  all_goals (try refine ⟨?_, ?_, ?_, ?_⟩)
  all_goals (try simp_all [absCursor, Spec.Checking.compareByte, absPlanError, absKind,
    List.getElem?_drop, List.drop_drop])
  all_goals (try omega)
  all_goals (try simp_all [absCursor, absPlanError, absKind])
  all_goals omega

set_option maxHeartbeats 1000000 in
/-- One span: the strict precedence, with KEEP entering byte mode. -/
@[step] theorem checking_inspect_spec (source target : Slice U8)
    (spans : Slice vdiff_contracts.span.Span) (c : plan.Cursor)
    (hg : Good source target spans c) (hidx : c.index.val < spans.val.length)
    (hc : c.comparing = false) (he : c.error = none) (hd : c.complete = false) :
    plan.inspect source target spans c ⦃ c' =>
      absCursor source target spans c' =
        Spec.Checking.inspectSpan (absCursor source target spans c) ∧
      c'.index.val ≤ spans.val.length ∧ c'.s.val ≤ source.val.length ∧
        c'.t.val ≤ target.val.length ⦄ := by
  have hdrop : spans.val.drop c.index.val =
      spans.val[c.index.val] :: spans.val.drop (c.index.val + 1) :=
    List.drop_eq_getElem_cons hidx
  have hs' : (absCursor source target spans c).spans =
      absSpan spans.val[c.index.val] :: (spans.val.drop (c.index.val + 1)).map absSpan := by
    simp only [absCursor]
    rw [hdrop, List.map_cons]
  clear hdrop
  have hsrc : c.s.val ≤ source.val.length := hg.2.1
  have htgt : c.t.val ≤ target.val.length := hg.2.2.1
  unfold plan.inspect
  step*
  all_goals (try refine ⟨?_, ?_, ?_, ?_⟩)
  all_goals (try simp_all [absCursor, Spec.Checking.inspectSpan, absPlanError, absKind, absSpan,
    hs', List.drop_drop, List.length_drop, UScalar.lt_equiv, UScalar.le_equiv, UScalar.eq_equiv])
  all_goals (try (split_ifs <;> first | (exfalso; omega) | simp_all [absCursor, absPlanError, absKind]))
  all_goals (try omega)
  all_goals (try simp_all [absCursor, absPlanError, absKind, List.length_drop])
  all_goals (try omega)

/-- Facts about a nonterminal abstract state, read back into the cursor. -/
theorem checking_nonterminal_cursor (source target : Slice U8) (spans : Slice vdiff_contracts.span.Span)
    (c : plan.Cursor) (hn : Spec.Checking.terminal (absCursor source target spans c) = false) :
    c.error = none ∧ c.complete = false := by
  have h := Spec.Checking.not_terminal_fields _ hn
  obtain ⟨he, hd⟩ := h
  constructor
  · cases hc : c.error with
    | none => rfl
    | some e => simp [absCursor, hc] at he
  · simpa [absCursor] using hd

theorem checking_good_inv (source target : Slice U8) (spans : Slice vdiff_contracts.span.Span)
    (c : plan.Cursor) (hg : Good source target spans c) : Spec.Checking.Inv (absCursor source target spans c) :=
  hg.2.2.2

theorem checking_abs_spans_cons (source target : Slice U8) (spans : Slice vdiff_contracts.span.Span)
    (c : plan.Cursor) (hidx : c.index.val < spans.val.length) :
    ∃ s rest, (absCursor source target spans c).spans = s :: rest := by
  refine ⟨absSpan spans.val[c.index.val], (spans.val.drop (c.index.val + 1)).map absSpan, ?_⟩
  simp only [absCursor]
  rw [List.drop_eq_getElem_cons hidx, List.map_cons]

theorem checking_abs_spans_nil (source target : Slice U8) (spans : Slice vdiff_contracts.span.Span)
    (c : plan.Cursor) (hidx : spans.val.length ≤ c.index.val) :
    (absCursor source target spans c).spans = [] := by
  simp only [absCursor]
  rw [List.drop_eq_nil_of_le hidx, List.map_nil]

/-- One unit of the session: the abstraction takes exactly one specification step,
    the inputs stay bound, and the cursor stays in its invariant. -/
theorem checking_unit_spec (s : plan.CheckSession) (hg : Good s.source s.target s.spans s.cursor) :
    plan.unit s ⦃ s' =>
      s'.source = s.source ∧ s'.target = s.target ∧ s'.spans = s.spans ∧
      s'.policy = s.policy ∧
      absSession s' = Spec.Checking.step (absSession s) ∧
      Good s'.source s'.target s'.spans s'.cursor ⦄ := by
  have hi := hg.2.2.2
  unfold plan.unit
  let* ⟨b, hb⟩ ← checking_terminal_spec s.source s.target s.spans s.cursor
  split
  · rename_i hb1
    simp only [WP.spec_ok]
    have ht : Spec.Checking.terminal (absCursor s.source s.target s.spans s.cursor) = true := by
      rw [← hb]; exact hb1
    exact ⟨trivial, trivial, trivial, trivial,
      (Spec.Checking.step_of_terminal _ ht).symm, hg⟩
  · rename_i hb1
    have hn : Spec.Checking.terminal (absCursor s.source s.target s.spans s.cursor) = false := by
      rw [← hb]; simpa using hb1
    obtain ⟨he, hd⟩ := checking_nonterminal_cursor s.source s.target s.spans s.cursor hn
    split
    · rename_i hcomp
      let* ⟨next, hnext, hbi, hbs, hbt⟩ ← checking_compare_spec s.source s.target s.spans s.cursor hg hcomp he hd
      have hstep := Spec.Checking.step_compare _ hn hcomp
      refine ⟨?_, hbi, hbs, hbt, ?_⟩
      · exact hnext.trans hstep.symm
      · rw [hnext]
        exact Spec.Checking.inv_compare _ hi hn hcomp
    · rename_i hcomp
      have hcf : s.cursor.comparing = false := by simpa using hcomp
      have hle : s.cursor.index.val ≤ s.spans.val.length := hg.1
      split
      · rename_i hlen
        have hlenv : s.cursor.index.val = s.spans.val.length := by
          have := congrArg UScalar.val hlen
          simpa [Slice.len_val] using this
        let* ⟨next, hnext, fidx, fs, ft, fcomp⟩ ← checking_finish_spec s.source s.target s.spans s.cursor
          hg hlenv hcf he hd
        have hsp : (absCursor s.source s.target s.spans s.cursor).spans = [] :=
          checking_abs_spans_nil _ _ _ _ (by omega)
        have hstep := Spec.Checking.step_finish _ hn hcf hsp
        have hcf' : (absCursor s.source s.target s.spans s.cursor).comparing = false := by
          simpa [absCursor] using hcf
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · exact hnext.trans hstep.symm
        · rw [fidx]; exact hg.1
        · rw [fs]; exact hg.2.1
        · rw [ft]; exact hg.2.2.1
        · rw [hnext]
          exact Spec.Checking.inv_finish _ hcf'
      · rename_i hlen
        have hlt : s.cursor.index.val < s.spans.val.length := by
          have : s.cursor.index.val ≠ s.spans.val.length := by
            intro h; apply hlen; exact UScalar.eq_of_val_eq (by simpa [Slice.len_val] using h)
          omega
        obtain ⟨s1, rest1, hsp⟩ := checking_abs_spans_cons _ _ _ _ hlt
        have hstep := Spec.Checking.step_inspect _ hn hcf s1 rest1 hsp
        let* ⟨next, hnext, hbi, hbs, hbt⟩ ← checking_inspect_spec s.source s.target s.spans s.cursor hg
          hlt hcf he hd
        refine ⟨?_, hbi, hbs, hbt, ?_⟩
        · exact hnext.trans hstep.symm
        · rw [hnext]
          exact Spec.Checking.inv_inspect _ hn hcf s1 rest1 hsp

/-- The reported outcome matches the specification's view of the cursor. -/
@[step] theorem checking_outcome_spec (source target : Slice U8)
    (spans : Slice vdiff_contracts.span.Span) (c : plan.Cursor) :
    plan.outcome c ⦃ o =>
      absOutcome o = if Spec.Checking.terminal (absCursor source target spans c) then
        some (Spec.Checking.meaning (absCursor source target spans c)) else none ⦄ := by
  unfold plan.outcome
  rcases hc : c.error with _ | e
  · cases hcomp : c.complete <;> simp_all [absCursor, absOutcome, Spec.Checking.terminal,
      Spec.Checking.meaning]
  · simp_all [absCursor, absOutcome, absPlanError, Spec.Checking.terminal, Spec.Checking.meaning]

/-- Concluding a terminal session yields exactly the specification's result. -/
@[step] theorem checking_conclude_spec (s : plan.CheckSession)
    (ht : Spec.Checking.terminal (absSession s) = true) :
    plan.conclude s ⦃ r => absPlanResult id r =
      (Spec.Checking.meaning (absSession s)).map (fun _ =>
        ({ source := s.source, target := s.target, spans := s.spans, policy := s.policy } :
          plan.ValidatedPlan)) ⦄ := by
  unfold plan.conclude
  rcases hc : s.cursor.error with _ | e
  · have hcomp : s.cursor.complete = true := by
      simp [absSession, absCursor, Spec.Checking.terminal, hc] at ht
      exact ht
    simp [absSession, absCursor, Spec.Checking.meaning, Spec.Checking.terminal, hc, hcomp,
      absPlanResult, Except.map]
  · simp [absSession, absCursor, Spec.Checking.meaning, Spec.Checking.terminal, hc,
      absPlanResult, absPlanError, Except.map]

/-- The validate loop runs units until a terminal state. Its termination is the
    specification rank, which every unit strictly decreases. -/
theorem checking_validate_loop_aux (n : ℕ) : ∀ (src tgt : Slice U8) (sp : Slice vdiff_contracts.span.Span)
    (pol : vdiff_contracts.plan.PolicyId) (c : plan.Cursor), Good src tgt sp c →
    Spec.Checking.rank (absCursor src tgt sp c) ≤ n →
    plan.validate_loop src tgt sp pol c ⦃ r =>
      r.1 = src ∧ r.2.1 = tgt ∧ r.2.2.1 = sp ∧ r.2.2.2.1 = pol ∧
      Spec.Checking.terminal (absCursor src tgt sp r.2.2.2.2) = true ∧
      Spec.Checking.meaning (absCursor src tgt sp r.2.2.2.2) =
        Spec.Checking.meaning (absCursor src tgt sp c) ∧
      Good src tgt sp r.2.2.2.2 ⦄ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro src tgt sp pol c hg hr
    unfold plan.validate_loop
    let* ⟨b, hb⟩ ← checking_terminal_spec src tgt sp c
    split
    · rename_i hb1
      have ht : Spec.Checking.terminal (absCursor src tgt sp c) = true := by
        rw [← hb]; exact hb1
      rw [WP.spec_ok]
      exact ⟨rfl, rfl, rfl, rfl, ht, rfl, hg⟩
    · rename_i hb1
      have hn : Spec.Checking.terminal (absCursor src tgt sp c) = false := by
        rw [← hb]; simpa using hb1
      have hpos := Spec.Checking.rank_pos _ hg.2.2.2 hn
      let* ⟨cs, hcs_src, hcs_tgt, hcs_sp, hcs_pol, hcs_abs, hcs_good⟩ ←
        checking_unit_spec ⟨src, tgt, sp, pol, c⟩ hg
      have hst := Spec.Checking.step_props _ hg.2.2.2 hn
      have hlt : Spec.Checking.rank (absCursor cs.source cs.target cs.spans cs.cursor) < n := by
        have h1 := hst.2.1
        have h2 : absCursor cs.source cs.target cs.spans cs.cursor =
            Spec.Checking.step (absCursor src tgt sp c) := hcs_abs
        rw [h2]
        omega
      let* ⟨r, hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩ ←
        ih _ hlt cs.source cs.target cs.spans cs.policy cs.cursor hcs_good le_rfl
      have h2 : absCursor cs.source cs.target cs.spans cs.cursor =
          Spec.Checking.step (absCursor src tgt sp c) := hcs_abs
      have hmean : Spec.Checking.meaning (absCursor cs.source cs.target cs.spans cs.cursor) =
          Spec.Checking.meaning (absCursor src tgt sp c) := by
        rw [h2, hst.2.2]
      rw [hcs_src, hcs_tgt, hcs_sp] at hr5 hr6 hr7 hmean
      exact ⟨hr1.trans hcs_src, hr2.trans hcs_tgt, hr3.trans hcs_sp, hr4.trans hcs_pol,
        hr5, hr6.trans hmean, hr7⟩

/-- The grant-bounded loop performs exactly `drive` on the specification, charging one
    unit per step, and stops at a terminal state or when the grant is exhausted. -/
theorem checking_advance_loop_aux (k : ℕ) : ∀ (grant used : Usize) (src tgt : Slice U8)
    (sp : Slice vdiff_contracts.span.Span) (pol : vdiff_contracts.plan.PolicyId) (c : plan.Cursor),
    Good src tgt sp c → grant.val - used.val = k → used.val ≤ grant.val →
    plan.advance_loop grant src tgt sp pol c used ⦃ r =>
      r.1 = src ∧ r.2.1 = tgt ∧ r.2.2.1 = sp ∧ r.2.2.2.1 = pol ∧
      r.2.2.2.2.2.val = used.val +
        (Spec.Slicing.drive Spec.Checking.step Spec.Checking.terminal k
          (absCursor src tgt sp c)).1 ∧
      absCursor src tgt sp r.2.2.2.2.1 =
        (Spec.Slicing.drive Spec.Checking.step Spec.Checking.terminal k
          (absCursor src tgt sp c)).2 ∧
      Good src tgt sp r.2.2.2.2.1 ⦄ := by
  induction k with
  | zero =>
    intro grant used src tgt sp pol c hg hk hu
    unfold plan.advance_loop
    have hge : ¬ used < grant := by
      intro h
      rw [UScalar.lt_equiv] at h
      omega
    split
    · rename_i h
      exact absurd h hge
    · rw [WP.spec_ok]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hg⟩ <;> simp [Spec.Slicing.drive]
  | succ k ih =>
    intro grant used src tgt sp pol c hg hk hu
    unfold plan.advance_loop
    split
    · rename_i hlt
      have hlt' : used.val < grant.val := by
        rw [UScalar.lt_equiv] at hlt
        exact hlt
      let* ⟨b, hb⟩ ← checking_terminal_spec src tgt sp c
      split
      · rename_i hb1
        have ht : Spec.Checking.terminal (absCursor src tgt sp c) = true := by
          rw [← hb]; exact hb1
        rw [WP.spec_ok]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hg⟩ <;> simp [Spec.Slicing.drive, ht]
      · rename_i hb1
        have hn : Spec.Checking.terminal (absCursor src tgt sp c) = false := by
          rw [← hb]; simpa using hb1
        let* ⟨cs, hcs_src, hcs_tgt, hcs_sp, hcs_pol, hcs_abs, hcs_good⟩ ←
          checking_unit_spec ⟨src, tgt, sp, pol, c⟩ hg
        obtain ⟨csrc, ctgt, csp, cpol, ccur⟩ := cs
        simp only at hcs_src hcs_tgt hcs_sp hcs_pol hcs_abs hcs_good
        subst csrc ctgt csp cpol
        let* ⟨used1, hused1⟩ ← Usize.add_spec
        let* ⟨r, h1, h2, h3, h4, h5, h6, h7⟩ ← ih grant used1 src tgt sp pol ccur hcs_good
          (by omega) (by omega)
        have h2' : absCursor src tgt sp ccur = Spec.Checking.step (absCursor src tgt sp c) :=
          hcs_abs
        have hdrive : Spec.Slicing.drive Spec.Checking.step Spec.Checking.terminal (k + 1)
            (absCursor src tgt sp c) =
            ((Spec.Slicing.drive Spec.Checking.step Spec.Checking.terminal k
                (Spec.Checking.step (absCursor src tgt sp c))).1 + 1,
             (Spec.Slicing.drive Spec.Checking.step Spec.Checking.terminal k
                (Spec.Checking.step (absCursor src tgt sp c))).2) := by
          simp only [Spec.Slicing.drive, hn, Bool.false_eq_true, if_false]
        rw [hdrive]
        rw [h2'] at h5 h6
        refine ⟨h1, h2, h3, h4, ?_, h6, h7⟩
        omega
    · rename_i hge
      exfalso
      simp only [UScalar.lt_equiv] at hge
      omega

/-- A grant-bounded call reports exactly the specification's `drive` work and state,
    and its outcome is the specification's view of the resulting cursor. -/
@[step] theorem checking_advance_spec (s : plan.CheckSession) (grant : Usize)
    (hg : Good s.source s.target s.spans s.cursor) :
    plan.advance s grant ⦃ (rep, s') =>
      rep.work_used.val = (Spec.Slicing.drive Spec.Checking.step Spec.Checking.terminal
        grant.val (absSession s)).1 ∧
      absSession s' = (Spec.Slicing.drive Spec.Checking.step Spec.Checking.terminal
        grant.val (absSession s)).2 ∧
      absOutcome rep.outcome = (if Spec.Checking.terminal (absSession s') then
        some (Spec.Checking.meaning (absSession s')) else none) ∧
      Good s'.source s'.target s'.spans s'.cursor ∧
      s'.source = s.source ∧ s'.target = s.target ∧ s'.spans = s.spans ∧ s'.policy = s.policy ⦄ := by
  unfold plan.advance
  apply WP.spec_bind (checking_advance_loop_aux (grant.val - (0#usize).val) grant 0#usize s.source
    s.target s.spans s.policy s.cursor hg rfl (by simp))
  rintro ⟨r0, r1, r2, r3, r4, r5⟩ ⟨h0, h1, h2, h3, h4, h5, h6⟩
  subst h0 h1 h2 h3
  let* ⟨po, hpo⟩ ← checking_outcome_spec s.source s.target s.spans r4
  have hw : r5.val = (Spec.Slicing.drive Spec.Checking.step Spec.Checking.terminal grant.val
      (absSession s)).1 := by simpa [absSession] using h4
  exact ⟨hw, h5, hpo, h6⟩

/-- Concluding a session that the specification deems terminal: the optional handle is
    present exactly when the session is terminal, and carries the strict result. -/
@[step] theorem checking_into_plan_spec (s : plan.CheckSession) :
    plan.into_plan s ⦃ r =>
      r.isSome = Spec.Checking.terminal (absSession s) ∧
      ∀ res, r = some res → absPlanResult id res =
        (Spec.Checking.meaning (absSession s)).map (fun _ =>
          ({ source := s.source, target := s.target, spans := s.spans, policy := s.policy } :
            plan.ValidatedPlan)) ⦄ := by
  unfold plan.into_plan
  let* ⟨b, hb⟩ ← checking_terminal_spec s.source s.target s.spans s.cursor
  split
  · rename_i hb1
    have ht : Spec.Checking.terminal (absCursor s.source s.target s.spans s.cursor) = true := by
      rw [← hb]; exact hb1
    let* ⟨res, hres⟩ ← checking_conclude_spec s ht
    refine ⟨?_, ?_⟩
    · simp [absSession, ht]
    · intro res' h
      cases h
      exact hres
  · rename_i hb1
    have hn : Spec.Checking.terminal (absCursor s.source s.target s.spans s.cursor) = false := by
      rw [← hb]; simpa using hb1
    rw [WP.spec_ok]
    exact ⟨by simp [absSession, hn], by intro res' h; cases h⟩

/-- Total correspondence, including typed errors and the exact input-bound
    handle. There is no admission or validity precondition. -/
@[step] theorem validate_refines (source target : Slice U8)
    (spans : Slice vdiff_contracts.span.Span) (policy : vdiff_contracts.plan.PolicyId) :
    plan.validate source target spans policy ⦃ r =>
      absPlanResult id r = (Spec.Plan.check source.val target.val (spans.val.map absSpan)).map
        (fun _ => ({ source, target, spans, policy } : plan.ValidatedPlan)) ⦄ := by
  unfold plan.validate
  apply WP.spec_bind (checking_start_spec source target spans policy)
  rintro ⟨sa, sb, sc, sd, se⟩ ⟨hs0s, hs0t, hs0p, hs0pol, hs0, hgood⟩
  dsimp only at hs0s hs0t hs0p hs0pol hs0 hgood
  subst hs0s hs0t hs0p hs0pol
  apply WP.spec_bind (checking_validate_loop_aux _ _ _ _ _ _ hgood le_rfl)
  rintro ⟨r0, r1, r2, r3, r4⟩ ⟨h0, h1, h2, h3, h4, h5, h6⟩
  dsimp only at h0 h1 h2 h3 h4 h5 h6
  subst h0 h1 h2 h3
  have ht : Spec.Checking.terminal (absSession
      { source := r0, target := r1, spans := r2, policy := r3, cursor := r4 }) = true := h4
  have hc := checking_conclude_spec { source := r0, target := r1, spans := r2, policy := r3, cursor := r4 } ht
  refine spec_mono hc ?_
  intro res hres
  have hmean : Spec.Checking.meaning (absSession
      { source := r0, target := r1, spans := r2, policy := r3, cursor := r4 }) =
      Spec.Plan.check r0.val r1.val (r2.val.map absSpan) := by
    change Spec.Checking.meaning (absCursor r0 r1 r2 r4) = _
    rw [h5]
    change Spec.Checking.meaning (absSession ⟨r0, r1, r2, r3, se⟩) = _
    rw [hs0, Spec.Checking.initial_meaning]
  rw [hmean] at hres
  exact hres

end VerifiedDiff.Refinement
