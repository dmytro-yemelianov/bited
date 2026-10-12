import VerifiedDiff.Refinement.Diff
import VerifiedDiff.Proofs.SlicedDiff

open Aeneas Aeneas.Std Result WP
open VerifiedDiffRust VerifiedDiffRust.vdiff_engine

namespace VerifiedDiff.Refinement

theorem trace_nil_iff (a b : List U8) : Spec.trace a b = [] ↔ a = [] ∧ b = [] := by
  constructor
  · intro h
    have hf := (Spec.trace_fits a b).1
    rw [h] at hf
    cases a <;> cases b <;> simp_all [Spec.Fits]
  · rintro ⟨rfl, rfl⟩; rfl

theorem SessionRel.done (s : sliced.Session) (a : Spec.SlicedDiff.State) (h : SessionRel s a) :
    Spec.SlicedDiff.done a =
      (s.cursor.failed || (!s.cursor.filling && s.cursor.i.val == s.source.length &&
        s.cursor.j.val == s.target.length)) := by
  have hp := h.phase
  by_cases hf : s.cursor.filling = true
  · simp only [hf, ↓reduceIte] at hp
    simp [Spec.SlicedDiff.done, hp.1, hp.2.2.1, ← h.failed, hf]
  · have hf' : s.cursor.filling = false := by simpa using hf
    simp only [hf', Bool.false_eq_true, ↓reduceIte] at hp
    have ht : a.todo = [] ↔ s.cursor.i.val = s.source.length ∧ s.cursor.j.val = s.target.length := by
      rw [hp.2.2, trace_nil_iff]
      simp only [List.drop_eq_nil_iff]
      constructor
      · intro hh; exact ⟨Nat.le_antisymm h.i hh.1, Nat.le_antisymm h.j hh.2⟩
      · rintro ⟨hi, hj⟩; simp [hi, hj]
    simp only [Spec.SlicedDiff.done, h.failed, hp.1, beq_self_eq_true, Bool.true_and, hf',
      Bool.not_false]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simpa using ht

@[step] theorem sliced_terminal_refines (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (h : SessionRel s a) :
    sliced.terminal s.cursor (Slice.len s.source) (Slice.len s.target) ⦃ b =>
      b = Spec.SlicedDiff.done a ⦄ := by
  rw [h.done]
  unfold sliced.terminal
  step* <;> simp_all
  all_goals scalar_tac

theorem initial_session_rel (source target : Slice U8) (table : Slice Usize)
    (out : Slice vdiff_contracts.span.Span) (row : Usize)
    (hc : Spec.cells source.length target.length ≤ table.length)
    (hr : row.val = source.length * (target.length + 1)) :
    SessionRel ⟨source, target, table, out,
      ⟨Slice.len source, Slice.len target, row, 0#usize, 0#usize, true, false⟩⟩
      (Spec.SlicedDiff.initial source.val target.val) := by
  have hsl : source.length = source.val.length := rfl
  have htl : target.length = target.val.length := rfl
  refine ⟨hc, ?_, ?_, hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp [Spec.SlicedDiff.initial]
  · rfl
  · rfl
  · simp only [Spec.SlicedDiff.initial, ↓reduceIte, Slice.len_val]
    refine ⟨?_, trivial, trivial, ?_, ?_⟩
    · simp only [Spec.cells, Nat.succ_mul, hr, Slice.length]; omega
    · intro i j hi hin hj; omega
    · intro j hj hjn; omega
  · simp [Spec.SlicedDiff.initial, Spec.runs]

@[step] theorem sliced_start_refines (source target : Slice U8) (table : Slice Usize)
    (out : Slice vdiff_contracts.span.Span) :
    sliced.start source target table out ⦃ r back => SlicedStartPost source target table out r back ⦄ := by
  have htmax : table.length ≤ Usize.max := by scalar_tac
  have hge := cells_ge source.length target.length
  unfold sliced.start
  let* ⟨r, hs, he⟩ ← cells_spec
  split
  · rename_i size
    have hsize := hs size rfl
    simp only [Slice.len_val] at hsize
    split
    · have hshort : table.length < Spec.cells source.length target.length := by scalar_tac
      simp [WP.spec_ok, SlicedStartPost, hshort]
    · have hc : Spec.cells source.length target.length ≤ table.length := by scalar_tac
      let* ⟨width, hw⟩ ← Usize.add_spec
      let* ⟨row, hr, _⟩ ← Usize.sub_spec
      have hrow : row.val = source.length * (target.length + 1) := by
        simp only [Slice.len_val] at hw
        rw [hsize, Spec.cells, Nat.succ_mul] at hr
        omega
      simp only [WP.spec_ok, SlicedStartPost]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp_all
      · simp_all
      · simp_all
      · simp_all
      · exact initial_session_rel _ _ _ _ row hc hrow
      · intro t; cases t <;> rfl
  · rename_i error
    obtain ⟨rfl, hover⟩ := he error rfl
    have hshort : table.length < Spec.cells source.length target.length := by simpa using lt_of_le_of_lt htmax hover
    simp [WP.spec_ok, SlicedStartPost, hshort]

theorem fill_column_rel (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (t : Slice Usize) (next : Usize) (h : SessionRel s a) (hf : s.cursor.filling = true)
    (hlen : t.length = s.table.length) (hj : next.val + 1 = s.cursor.j.val)
    (hrows : RowsDone s.source.val s.target.val t.val (s.cursor.i.val + 1))
    (hright : RowDone s.source.val s.target.val t.val s.cursor.i.val s.cursor.j.val) :
    SessionRel { s with table := t, cursor := { s.cursor with j := next } }
      { a with cellsLeft := a.cellsLeft - 1 } := by
  have hsl : s.source.length = s.source.val.length := rfl
  have htl : s.target.length = s.target.val.length := rfl
  have hp := h.phase
  simp only [hf, ↓reduceIte] at hp
  refine ⟨by simpa [hlen] using h.cells, h.i, ?_, h.row, h.spans, h.processed,
    h.word, h.failed, ?_, h.output⟩
  · change next.val ≤ s.target.length; have := h.j; omega
  · simp only [hf, ↓reduceIte]
    refine ⟨?_, hp.2.1, hp.2.2.1, hrows, ?_⟩
    · omega
    · simpa [hj] using hright

theorem fill_row_rel (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (t : Slice Usize) (ni nr : Usize) (h : SessionRel s a) (hf : s.cursor.filling = true)
    (hlen : t.length = s.table.length) (hj : s.cursor.j.val = 0)
    (hi : ni.val + 1 = s.cursor.i.val)
    (hr : nr.val + (s.target.length + 1) = s.cursor.row.val)
    (hrows : RowsDone s.source.val s.target.val t.val (s.cursor.i.val + 1))
    (hright : RowDone s.source.val s.target.val t.val s.cursor.i.val 0) :
    SessionRel { s with table := t, cursor :=
      { s.cursor with i := ni, j := Slice.len s.target, row := nr } }
      { a with cellsLeft := a.cellsLeft - 1 } := by
  have hsl : s.source.length = s.source.val.length := rfl
  have htl : s.target.length = s.target.val.length := rfl
  have hp := h.phase
  simp only [hf, ↓reduceIte] at hp
  have hnrow : nr.val = ni.val * (s.target.length + 1) := by
    have he := h.row
    rw [← hi, Nat.succ_mul] at he
    omega
  refine ⟨by simpa [hlen] using h.cells, ?_, ?_, hnrow, h.spans, h.processed,
    h.word, h.failed, ?_, h.output⟩
  · change ni.val ≤ s.source.length; have := h.i; omega
  · simp
  · simp only [hf, ↓reduceIte, Slice.len_val]
    refine ⟨?_, hp.2.1, hp.2.2.1, ?_, ?_⟩
    · omega
    · rw [hi]; exact rowsDone_of hrows hright
    · intro j h1 h2
      have ht : s.target.length = s.target.val.length := rfl
      omega

theorem fill_done_rel (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (t : Slice Usize) (h : SessionRel s a) (hf : s.cursor.filling = true)
    (hlen : t.length = s.table.length) (hi : s.cursor.i.val = 0) (hj : s.cursor.j.val = 0)
    (hrows : RowsDone s.source.val s.target.val t.val 0) :
    SessionRel { s with table := t, cursor :=
      { s.cursor with i := 0#usize, j := 0#usize, row := 0#usize, filling := false } }
      { a with cellsLeft := a.cellsLeft - 1 } := by
  have hp := h.phase
  simp only [hf, ↓reduceIte] at hp
  have hr : s.cursor.row.val = 0 := by simp [h.row, hi]
  have hw := h.word
  simp only [Spec.SlicedDiff.Word, hp.2.1, List.nil_append] at hw
  refine ⟨by simpa [hlen] using h.cells, by simp, by simp, by simp,
    h.spans, h.processed, h.word, h.failed, ?_, h.output⟩
  change a.cellsLeft - 1 = 0 ∧ RowsDone s.source.val s.target.val t.val 0 ∧
    a.todo = Spec.trace s.source.val s.target.val
  exact ⟨by omega, hrows, hw⟩

@[step] theorem sliced_step_fill_refines (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (h : SessionRel s a) (hf : s.cursor.filling = true) :
    sliced.step s ⦃ t back => SessionFrame s t ∧
      SessionRel t (Spec.SlicedDiff.step s.out.length a) ∧ SessionBack s back ⦄ := by
  have hp := h.phase
  simp only [hf, ↓reduceIte] at hp
  have hleft : a.cellsLeft > 0 := by omega
  have hs : Spec.SlicedDiff.step s.out.length a = { a with cellsLeft := a.cellsLeft - 1 } := by
    simp [Spec.SlicedDiff.step, hp.2.2.1, hleft]
  rw [hs]
  have hidx := idx_lt (n := s.source.length) (m := s.target.length) h.i h.j
  have hc := h.cells
  have hirow := h.row
  have hmax : s.table.length ≤ Usize.max := by scalar_tac
  have hsl : s.source.length = s.source.val.length := rfl
  have htl : s.target.length = s.target.val.length := rfl
  unfold sliced.step
  rw [if_pos hf]
  let* ⟨value, hv⟩ ← cell_spec s.source s.target s.table s.cursor.i s.cursor.j s.cursor.row
    h.cells h.i h.j h.row hp.2.2.2.1 hp.2.2.2.2
  let* ⟨index, hi⟩ ← Usize.add_spec
  let* ⟨old, back, hold, hb⟩ ← Slice.index_mut_usize_spec
  subst back
  let t := Slice.set s.table index value
  have htlen : t.length = s.table.length := by simp [t]
  have hk : index.val = s.cursor.i.val * (s.target.length + 1) + s.cursor.j.val := by
    rw [hi, h.row]
  have hrows : RowsDone s.source.val s.target.val t.val (s.cursor.i.val + 1) := by
    rw [show t.val = s.table.val.set index.val value by simp [t], hk]
    exact rowsDone_set value (by simpa only [Slice.length] using Nat.lt_succ_of_le h.j)
      (Nat.lt_succ_self _) hp.2.2.2.1
  have hright : RowDone s.source.val s.target.val t.val s.cursor.i.val s.cursor.j.val := by
    rw [show t.val = s.table.val.set index.val value by simp [t], hk]
    exact rowDone_set value (by simpa only [Slice.length] using Nat.lt_succ_of_le h.j)
      (by simpa only [Slice.length] using hidx.trans_le h.cells) hv hp.2.2.2.2
  split
  · have hjpos : s.cursor.j.val > 0 := by scalar_tac
    let* ⟨nj, hn, _⟩ ← Usize.sub_spec
    try simp only [WP.spec_ok]
    refine ⟨by simp [SessionFrame, htlen, t], ?_, fun _ => rfl⟩
    exact fill_column_rel s a t nj h hf htlen (by omega) hrows hright
  · have hj : s.cursor.j.val = 0 := by scalar_tac
    split
    · have hipos : s.cursor.i.val > 0 := by scalar_tac
      have hge := cells_ge s.source.length s.target.length
      have hrowmin : s.target.length + 1 ≤ s.cursor.row.val := by
        rw [h.row]; exact Nat.le_mul_of_pos_left _ hipos
      let* ⟨ni, hni, _⟩ ← Usize.sub_spec
      let* ⟨width, hw⟩ ← Usize.add_spec
      let* ⟨nr, hnr, _⟩ ← Usize.sub_spec
      try simp only [WP.spec_ok]
      refine ⟨by simp [SessionFrame, htlen, t], ?_, fun _ => rfl⟩
      exact fill_row_rel s a t ni nr h hf htlen hj (by omega) (by simp at hw; omega)
        hrows (by simpa [hj] using hright)
    · have hi : s.cursor.i.val = 0 := by scalar_tac
      try simp only [WP.spec_ok]
      refine ⟨by simp [SessionFrame, htlen, t], ?_, fun _ => rfl⟩
      have hd := rowsDone_of hrows (by simpa [hj] using hright)
      have hh := fill_done_rel s a t h hf htlen hi hj (by simpa [hi] using hd)
      refine ⟨hh.cells, hh.i, hh.j, hh.row, hh.spans, hh.processed, hh.word,
        hh.failed, ?_, hh.output⟩
      have hphase := hh.phase
      simp_all only [Bool.false_eq_true, ↓reduceIte, hf, t, and_self]

theorem trace_success_rel (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (out : Slice vdiff_contracts.span.Span) (ni nj nr nk np : Usize)
    (kind : Spec.Kind) (rest : List Spec.Kind) (h : SessionRel s a)
    (hf : s.cursor.filling = false) (ht : a.todo = kind :: rest)
    (hlen : out.length = s.out.length) (hi : ni.val ≤ s.source.length)
    (hj : nj.val ≤ s.target.length) (hr : nr.val = ni.val * (s.target.length + 1))
    (hk : nk.val ≤ out.length) (hp : np.val = a.past.length + 1)
    (hsuffix : rest = Spec.trace (s.source.val.drop ni.val) (s.target.val.drop nj.val))
    (hout : (out.val.take nk.val).map absSpan = Spec.runs (a.past ++ [kind])) :
    SessionRel { s with out, cursor :=
      { s.cursor with i := ni, j := nj, row := nr, spans := nk, processed := np } }
      { a with past := a.past ++ [kind], todo := rest } := by
  have hphase := h.phase
  simp only [hf, Bool.false_eq_true, ↓reduceIte] at hphase
  refine ⟨h.cells, hi, hj, hr, hk, ?_, ?_, h.failed, ?_, fun _ => hout⟩
  · simpa using hp
  · have hw := h.word
    simpa [Spec.SlicedDiff.Word, List.append_assoc, ht] using hw
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hphase.1, hphase.2.1, hsuffix⟩

theorem trace_error_rel (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (out : Slice vdiff_contracts.span.Span) (h : SessionRel s a)
    (hf : s.cursor.filling = false) (hlen : out.length = s.out.length) :
    SessionRel { s with out, cursor := { s.cursor with failed := true } }
      { a with failed := true } := by
  refine ⟨h.cells, h.i, h.j, h.row, ?_, h.processed, h.word, rfl, ?_, ?_⟩
  · simpa [hlen] using h.spans
  · have hp := h.phase
    simpa only [hf, Bool.false_eq_true, ↓reduceIte] using hp
  · simp

@[step] theorem sliced_step_trace_refines (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (h : SessionRel s a) (hf : s.cursor.filling = false) (hd : Spec.SlicedDiff.done a = false) :
    sliced.step s ⦃ t back => SessionFrame s t ∧
      SessionRel t (Spec.SlicedDiff.step s.out.length a) ∧ SessionBack s back ⦄ := by
  have hp := h.phase
  simp only [hf, Bool.false_eq_true, ↓reduceIte] at hp
  have haf : a.failed = false := by simpa [Spec.SlicedDiff.done, hp.1] using (Bool.or_eq_false_iff.mp hd).1
  have hterm := h.done
  rw [hd, ← h.failed, haf, hf] at hterm
  have hend : s.cursor.i.val < s.source.length ∨ s.cursor.j.val < s.target.length := by
    have hi := h.i
    have hj := h.j
    by_contra hn
    have hie : s.cursor.i.val = s.source.length := by omega
    have hje : s.cursor.j.val = s.target.length := by omega
    simp [hie, hje] at hterm
  have hge := cells_ge s.source.length s.target.length
  have hc := h.cells
  have hmax : s.table.length ≤ Usize.max := by scalar_tac
  have hword := congrArg List.length h.word
  simp only [Spec.SlicedDiff.Word, List.length_append] at hword
  have htrace := Spec.trace_length s.source.val s.target.val
  have hsl : s.source.length = s.source.val.length := rfl
  have htl : s.target.length = s.target.val.length := rfl
  have hpast : a.past.length < Usize.max := by omega
  have hprefix := h.output haf
  have hspan : ∀ span ∈ s.out.val.take s.cursor.spans.val, span.len.val < Usize.max := by
    intro span hmem
    have hin : absSpan span ∈ Spec.runs a.past := by
      rw [← hprefix]; exact List.mem_map_of_mem hmem
    have hl := Spec.runs_count_le hin
    simp only [absSpan] at hl
    omega
  unfold sliced.step
  rw [if_neg (by simp [hf])]
  let* ⟨kind, hni, hnj, hkind⟩ ← choose_spec s.source s.target s.table
    s.cursor.i s.cursor.j s.cursor.row h.cells hp.2.1 h.i h.j hend h.row
  let rest := Spec.trace
    (s.source.val.drop (Spec.succ (absKind kind) (s.cursor.i.val, s.cursor.j.val)).1)
    (s.target.val.drop (Spec.succ (absKind kind) (s.cursor.i.val, s.cursor.j.val)).2)
  have htodo : a.todo = absKind kind :: rest := hp.2.2.trans hkind
  let* ⟨r, out, hol, hok, herr⟩ ← push_spec s.out s.cursor.spans kind h.spans hspan
  split
  · rename_i nk
    obtain ⟨hkb, hko, hframe⟩ := hok nk rfl
    have hout : (out.val.take nk.val).map absSpan = Spec.runs (a.past ++ [absKind kind]) := by
      rw [Spec.runs_snoc, ← hprefix]; exact hko
    have hcap : (Spec.runs (a.past ++ [absKind kind])).length ≤ s.out.length := by
      rw [← hout, List.length_map, List.length_take]
      omega
    have hs : Spec.SlicedDiff.step s.out.length a =
        { a with past := a.past ++ [absKind kind], todo := rest } := by
      simp [Spec.SlicedDiff.step, haf, hp.1, htodo, Nat.not_lt.mpr hcap]
    rw [hs]
    let* ⟨width, hw⟩ ← Usize.add_spec
    have hwv : width.val = s.target.length + 1 := by simpa using hw
    have hrow : s.cursor.row.val = s.cursor.i.val * width.val := by rw [hwv]; exact h.row
    have hsucc : (Spec.succ (absKind kind) (s.cursor.i.val, s.cursor.j.val)).1 * width.val ≤ Usize.max := by
      rw [hwv]
      have hm := Nat.mul_le_mul_right (s.target.length + 1) hni
      have hfit := h.cells
      unfold Spec.cells at hfit
      nlinarith
    have hsj : (Spec.succ (absKind kind) (s.cursor.i.val, s.cursor.j.val)).2 ≤ Usize.max := by omega
    let* ⟨ni, nj, nr, hn, hr⟩ ← advance_spec s.cursor.i s.cursor.j s.cursor.row width kind
      hrow hsucc hsj (by omega)
    have hni' : ni.val = (Spec.succ (absKind kind) (s.cursor.i.val, s.cursor.j.val)).1 :=
      congrArg Prod.fst hn
    have hnj' : nj.val = (Spec.succ (absKind kind) (s.cursor.i.val, s.cursor.j.val)).2 :=
      congrArg Prod.snd hn
    have hprocessed := h.processed
    let* ⟨np, hnp⟩ ← Usize.add_spec
    try simp only [WP.spec_ok]
    refine ⟨by simp [SessionFrame, hol], ?_, fun _ => rfl⟩
    apply trace_success_rel s a out ni nj nr nk np (absKind kind) rest h hf htodo hol
    · simpa [hni'] using hni
    · simpa [hnj'] using hnj
    · simpa [hwv] using hr
    · simpa [hol] using hkb
    · omega
    · simp [rest, hni', hnj']
    · exact hout
  · rename_i error
    obtain ⟨he, hlen⟩ := herr error rfl
    have hcap : s.out.length < (Spec.runs (a.past ++ [absKind kind])).length := by
      rw [Spec.runs_snoc, ← hprefix, hlen]; omega
    have hs : Spec.SlicedDiff.step s.out.length a = { a with failed := true } := by
      simp [Spec.SlicedDiff.step, haf, hp.1, htodo, hcap]
    rw [hs]
    try simp only [WP.spec_ok]
    refine ⟨by simp [SessionFrame, hol], ?_, fun _ => rfl⟩
    have hh := trace_error_rel s a out h hf hol
    refine ⟨hh.cells, hh.i, hh.j, hh.row, hh.spans, hh.processed, hh.word,
      ?_, hh.phase, hh.output⟩
    have hcf : s.cursor.failed = false := h.failed.symm.trans haf
    simp [hcf]

@[step] theorem sliced_step_refines (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (h : SessionRel s a) (hd : Spec.SlicedDiff.done a = false) :
    sliced.step s ⦃ t back => SessionFrame s t ∧
      SessionRel t (Spec.SlicedDiff.step s.out.length a) ∧ SessionBack s back ⦄ := by
  cases hf : s.cursor.filling with
  | true => exact sliced_step_fill_refines s a h hf
  | false => exact sliced_step_trace_refines s a h hf hd

@[step] theorem sliced_outcome_refines (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (h : SessionRel s a) :
    sliced.outcome s.cursor (Slice.len s.source) (Slice.len s.target) ⦃ r =>
      absDiffOutcome r = Spec.SlicedDiff.outcome a ⦄ := by
  unfold sliced.outcome
  split
  · have haf : a.failed = true := by simpa [h.failed] using ‹s.cursor.failed = true›
    simp [WP.spec_ok, absDiffOutcome, absDiffError, Spec.SlicedDiff.outcome, haf]
  · have haf : a.failed = false := by cases he : a.failed <;> simp_all [h.failed]
    have hp := congrArg List.length (h.output haf)
    simp only [List.length_map, List.length_take] at hp
    have hk := h.spans
    have ho : s.out.length = s.out.val.length := rfl
    have hcount : s.cursor.spans.val = (Spec.runs a.past).length := by omega
    let* ⟨b, hb⟩ ← sliced_terminal_refines s a h
    split <;> simp_all [WP.spec_ok, absDiffOutcome, Spec.SlicedDiff.outcome, hcount]

theorem sliced_advance_loop_refines
    (back : Slice Usize → Slice vdiff_contracts.span.Span → Slice Usize × Slice vdiff_contracts.span.Span)
    (s : sliced.Session) (a : Spec.SlicedDiff.State) (grant used : Usize)
    (h : SessionRel s a) (hu : used.val ≤ grant.val) :
    sliced.advance_loop back s.source s.target s.table s.out s.cursor grant used
      ⦃ source target table out cursor finalUsed finalBack =>
        let t : sliced.Session := ⟨source, target, table, out, cursor⟩
        let expected := Spec.SlicedDiff.advance s.out.length (grant.val - used.val) a
        SessionFrame s t ∧ SessionRel t expected.2 ∧
          finalUsed.val = used.val + expected.1 ∧ finalUsed.val ≤ grant.val ∧ finalBack = back ⦄ := by
  unfold sliced.advance_loop
  split
  · have hlt : used.val < grant.val := by scalar_tac
    let* ⟨b, hb⟩ ← sliced_terminal_refines s a h
    split
    · have hd : Spec.SlicedDiff.done a = true := by simp_all
      have he := Spec.SlicedDiff.advance_terminal s.out.length (grant.val - used.val) a hd
      simp [WP.spec_ok, he, SessionFrame, h, hu]
    · have hd : Spec.SlicedDiff.done a = false := by simp_all
      let* ⟨t, stepBack, hframe, ht, hback⟩ ← sliced_step_refines s a h hd
      let* ⟨used1, hu1⟩ ← Usize.add_spec
      have hbound : used1.val ≤ grant.val := by omega
      have hfuel : grant.val - used.val = (grant.val - used1.val) + 1 := by omega
      have he : Spec.SlicedDiff.advance s.out.length (grant.val - used.val) a =
          let q := Spec.SlicedDiff.advance s.out.length (grant.val - used1.val)
            (Spec.SlicedDiff.step s.out.length a)
          (q.1 + 1, q.2) := by
        rw [hfuel]
        simp [Spec.SlicedDiff.advance, Spec.Slicing.drive, hd]
      have hbfun : (fun table out =>
          back (stepBack { t with table, out }).table (stepBack { t with table, out }).out) = back := by
        funext table out
        simp [SessionBack] at hback
        rw [hback]
      rw [hbfun]
      let* ⟨source, target, table, out, cursor, finalUsed, finalBack,
        hfr, hrel, hused, hfinal, hfinalBack⟩ ← sliced_advance_loop_refines back t
          (Spec.SlicedDiff.step s.out.length a) grant used1 ht hbound
      have hlen := hframe.2.2.2
      simp only [hlen] at hrel hused
      rw [he]
      refine ⟨?_, hrel, ?_, hfinal, hfinalBack⟩
      · rcases hframe with ⟨hs, ht, hl, ho⟩
        rcases hfr with ⟨hs', ht', hl', ho'⟩
        exact ⟨hs'.trans hs, ht'.trans ht, hl'.trans hl, ho'.trans ho⟩
      · dsimp only
        omega
  · have heq : used.val = grant.val := by scalar_tac
    simp [WP.spec_ok, heq, Spec.SlicedDiff.advance_zero, SessionFrame, h]
termination_by grant.val - used.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem sliced_advance_refines (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (grant : Usize) (h : SessionRel s a) :
    sliced.advance s grant ⦃ result back =>
      let expected := Spec.SlicedDiff.advance s.out.length grant.val a
      SessionFrame s result.2 ∧ SessionRel result.2 expected.2 ∧
        result.1.work_used.val = expected.1 ∧ result.1.work_used.val ≤ grant.val ∧
        absDiffOutcome result.1.outcome = Spec.SlicedDiff.outcome expected.2 ∧ SessionBack s back ⦄ := by
  unfold sliced.advance
  let* ⟨source, target, table, out, cursor, used, back, hframe, ht, hu, hbound, hb⟩ ←
    sliced_advance_loop_refines (fun table out => (table, out)) s a grant 0#usize h (by scalar_tac)
  simp only [UScalar.val, Nat.sub_zero, Nat.zero_add] at ht hu
  let* ⟨status, hs⟩ ← sliced_outcome_refines ⟨source, target, table, out, cursor⟩ _ ht
  change used.val = (Spec.SlicedDiff.advance s.out.length grant.val a).1 at hu
  exact ⟨hframe, ht, by omega, by omega, hs, by subst back; intro t; rfl⟩

@[step] theorem sliced_output_refines (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (h : SessionRel s a) :
    sliced.into_output s ⦃ result restored => restored = s ∧
      result.map (fun out => out.val.map absSpan) =
        (if a.failed = false ∧ Spec.SlicedDiff.done a = true then some (Spec.runs a.past) else none) ⦄ := by
  unfold sliced.into_output
  split
  · have haf : a.failed = true := by simp_all [h.failed]
    simp [WP.spec_ok, haf]
  · have haf : a.failed = false := by simp_all [h.failed]
    let* ⟨b, hb⟩ ← sliced_terminal_refines s a h
    split
    · have hd : Spec.SlicedDiff.done a = true := by simp_all
      step as ⟨out, hout⟩
      · exact h.spans
      · simp [WP.spec_ok, haf, hd, hout, List.slice, h.output haf]
    · have hd : Spec.SlicedDiff.done a = false := by simp_all
      simp [WP.spec_ok, haf, hd]

theorem sliced_run_refines (grants : List Usize) (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (h : SessionRel s a) :
    runSliced grants s ⦃ used status t =>
      let expected := Spec.SlicedDiff.advance s.out.length (grants.map (·.val)).sum a
      SessionFrame s t ∧ SessionRel t expected.2 ∧ used = expected.1 ∧
        absDiffOutcome status = Spec.SlicedDiff.outcome expected.2 ⦄ := by
  induction grants generalizing s a with
  | nil =>
    unfold runSliced
    let* ⟨report, t, back, hf, ht, hu, _, ho, _⟩ ← sliced_advance_refines s a 0#usize h
    exact ⟨hf, ht, hu, ho⟩
  | cons grant rest ih =>
    unfold runSliced
    let* ⟨report, t, back, hf, ht, hu, _, ho, _⟩ ← sliced_advance_refines s a grant h
    let* ⟨used, status, t, hf', ht', hu', ho'⟩ ← ih t _ ht
    have hlen := hf.2.2.2
    simp only [hlen] at ht' hu' ho'
    have he := Spec.Slicing.compose (Spec.SlicedDiff.step s.out.length) Spec.SlicedDiff.done
      grant.val (rest.map (·.val)).sum a
    change Spec.SlicedDiff.advance s.out.length _ a = _ at he
    simp only [List.map_cons, List.sum_cons, he]
    exact ⟨⟨hf'.1.trans hf.1, hf'.2.1.trans hf.2.1,
      hf'.2.2.1.trans hf.2.2.1, hf'.2.2.2.trans hf.2.2.2⟩, ht', by rw [hu, hu']; rfl, ho'⟩

theorem sliced_observe_refines (grants : List Usize) (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (h : SessionRel s a) :
    observeSliced grants s ⦃ observed =>
      let expected := Spec.SlicedDiff.advance s.out.length (grants.map (·.val)).sum a
      observed = (expected.1, Spec.SlicedDiff.outcome expected.2,
        if expected.2.failed = false ∧ Spec.SlicedDiff.done expected.2 = true
          then some (Spec.runs expected.2.past) else none) ⦄ := by
  unfold observeSliced
  let* ⟨used, status, t, hf, ht, hu, ho⟩ ← sliced_run_refines grants s a h
  let* ⟨out, restored, hr, hout⟩ ← sliced_output_refines t _ ht
  simp [hu, ho, hout]

theorem sliced_advance_zero (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (h : SessionRel s a) :
    sliced.advance s 0#usize ⦃ r back => r.2 = s ∧ r.1.work_used.val = 0 ∧
      absDiffOutcome r.1.outcome = Spec.SlicedDiff.outcome a ∧ SessionBack s back ⦄ := by
  unfold sliced.advance sliced.advance_loop
  split
  · scalar_tac
  · let* ⟨status, hs⟩ ← sliced_outcome_refines s a h
    exact ⟨by scalar_tac, hs, fun _ => rfl⟩

theorem sliced_advance_terminal (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (grant : Usize) (h : SessionRel s a) (hd : Spec.SlicedDiff.done a = true) :
    sliced.advance s grant ⦃ r back => r.2 = s ∧ r.1.work_used.val = 0 ∧
      absDiffOutcome r.1.outcome = Spec.SlicedDiff.outcome a ∧ SessionBack s back ⦄ := by
  unfold sliced.advance sliced.advance_loop
  split
  · let* ⟨b, hb⟩ ← sliced_terminal_refines s a h
    rw [hd] at hb
    subst b
    simp only [↓reduceIte]
    let* ⟨status, hs⟩ ← sliced_outcome_refines s a h
    exact ⟨by scalar_tac, hs, fun _ => rfl⟩
  · let* ⟨status, hs⟩ ← sliced_outcome_refines s a h
    exact ⟨by scalar_tac, hs, fun _ => rfl⟩

end VerifiedDiff.Refinement
