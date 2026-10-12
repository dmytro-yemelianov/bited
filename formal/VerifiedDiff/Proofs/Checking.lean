import VerifiedDiff.Spec.Checking
import VerifiedDiff.Proofs.Plan
import VerifiedDiff.Proofs.Slicing

/-! Specification theorems for the bounded checking machine (ADR 0013). -/

namespace VerifiedDiff.Spec.Checking

variable {α : Type} [DecidableEq α]

/-- Closed forms of the strict reading on one span. -/
theorem checkFrom_keep (prev : Option Kind) (a b : List α) (n : ℕ) (rest : List Span) :
    Plan.checkFrom prev a b (⟨.keep, n⟩ :: rest) =
      if n = 0 then .error .zeroLength
      else if prev = some .keep then .error .adjacentKind
      else if a.length < n then .error .sourceOverrun
      else if b.length < n then .error .targetOverrun
      else if a.take n ≠ b.take n then .error .unequalKeep
      else Plan.checkFrom (some .keep) (a.drop n) (b.drop n) rest := by
  simp [Plan.checkFrom]

theorem checkFrom_delete (prev : Option Kind) (a b : List α) (n : ℕ) (rest : List Span) :
    Plan.checkFrom prev a b (⟨.delete, n⟩ :: rest) =
      if n = 0 then .error .zeroLength
      else if prev = some .delete then .error .adjacentKind
      else if a.length < n then .error .sourceOverrun
      else Plan.checkFrom (some .delete) (a.drop n) b rest := by
  simp [Plan.checkFrom]

theorem checkFrom_insert (prev : Option Kind) (a b : List α) (n : ℕ) (rest : List Span) :
    Plan.checkFrom prev a b (⟨.insert, n⟩ :: rest) =
      if n = 0 then .error .zeroLength
      else if prev = some .insert then .error .adjacentKind
      else if b.length < n then .error .targetOverrun
      else Plan.checkFrom (some .insert) a (b.drop n) rest := by
  simp [Plan.checkFrom]

/-- Equal prefixes plus one more equal byte give equal prefixes of length k+1. -/
theorem take_succ_of_getElem? (a b : List α) (k : ℕ) (hp : a.take k = b.take k)
    (hb : a[k]? = b[k]?) : a.take (k + 1) = b.take (k + 1) := by
  rw [List.take_add_one, List.take_add_one, hp, hb]

/-- A byte mismatch inside the first `n` positions separates the `n`-prefixes. -/
theorem take_ne_of_getElem? (a b : List α) (k n : ℕ) (hk : k < n)
    (hb : a[k]? ≠ b[k]?) : a.take n ≠ b.take n := by
  intro h
  apply hb
  have h1 := congrArg (fun l => l[k]?) h
  simpa [List.getElem?_take, hk] using h1

theorem step_of_terminal (st : State α) (h : terminal st = true) : step st = st := by
  simp [step, h]

theorem step_compare (st : State α) (hn : terminal st = false) (hc : st.comparing = true) :
    step st = compareByte st := by
  simp [step, hn, hc]

theorem step_finish (st : State α) (hn : terminal st = false) (hc : st.comparing = false)
    (he : st.spans = []) : step st = finishCoverage st := by
  simp [step, hn, hc, he]

theorem step_inspect (st : State α) (hn : terminal st = false) (hc : st.comparing = false)
    (s : Span) (rest : List Span) (he : st.spans = s :: rest) :
    step st = inspectSpan st := by
  simp [step, hn, hc, he]

theorem finish_terminal (st : State α) : terminal (finishCoverage st) = true := by
  unfold finishCoverage
  split_ifs <;> simp [terminal]

/-! Compare unit: one KEEP byte of the head span. -/

theorem compareByte_mismatch (st : State α) (n : ℕ) (rest : List Span)
    (hs : st.spans = ⟨.keep, n⟩ :: rest) (h : st.a[st.offset]? ≠ st.b[st.offset]?) :
    compareByte st = { st with error := some .unequalKeep } := by
  simp [compareByte, hs, h]

theorem compareByte_done (st : State α) (n : ℕ) (rest : List Span)
    (hs : st.spans = ⟨.keep, n⟩ :: rest) (h : ¬ st.a[st.offset]? ≠ st.b[st.offset]?)
    (h2 : st.offset + 1 = n) :
    compareByte st = { st with spans := rest, a := st.a.drop n, b := st.b.drop n, previous := some .keep, offset := 0, comparing := false } := by
  simp [compareByte, hs, h, h2]

theorem compareByte_next (st : State α) (n : ℕ) (rest : List Span)
    (hs : st.spans = ⟨.keep, n⟩ :: rest) (h : ¬ st.a[st.offset]? ≠ st.b[st.offset]?)
    (h2 : ¬ st.offset + 1 = n) :
    compareByte st = { st with offset := st.offset + 1 } := by
  simp [compareByte, hs, h, h2]

theorem compare_head (st : State α) (hi : Inv st) (hn : terminal st = false)
    (hc : st.comparing = true) :
    ∃ n rest, st.spans = ⟨.keep, n⟩ :: rest ∧ 0 < n ∧ st.offset < n ∧ n ≤ st.a.length ∧
      n ≤ st.b.length ∧ st.a.take st.offset = st.b.take st.offset ∧ st.previous ≠ some .keep := by
  obtain ⟨he, hd⟩ := not_terminal_fields st hn
  obtain ⟨⟨k, n⟩, rest, hs, hk, hpos, hoff, hal, hbl, hpre, hprev⟩ := hi hc he hd
  simp only at hk
  subst hk
  exact ⟨n, rest, hs, hpos, hoff, hal, hbl, hpre, hprev⟩

theorem meaning_compare (st : State α) (hi : Inv st) (hn : terminal st = false)
    (hc : st.comparing = true) : meaning (compareByte st) = meaning st := by
  obtain ⟨n, rest, hs, hpos, hoff, hal, hbl, hpre, hprev⟩ := compare_head st hi hn hc
  obtain ⟨he, hd⟩ := not_terminal_fields st hn
  have hn0 : ¬ n = 0 := by omega
  have hal' : ¬ st.a.length < n := by omega
  have hbl' : ¬ st.b.length < n := by omega
  by_cases h1 : st.a[st.offset]? ≠ st.b[st.offset]?
  · have htk : st.a.take n ≠ st.b.take n := take_ne_of_getElem? _ _ _ _ hoff h1
    rw [compareByte_mismatch st n rest hs h1]
    simp [meaning, he, hd, hs, checkFrom_keep, hn0, hpre, hprev, hal', hbl', htk]
  · have hbyte : st.a[st.offset]? = st.b[st.offset]? := not_not.mp h1
    by_cases h2 : st.offset + 1 = n
    · have htake : st.a.take n = st.b.take n := by
        have := take_succ_of_getElem? st.a st.b st.offset hpre hbyte
        rwa [h2] at this
      rw [compareByte_done st n rest hs h1 h2]
      simp [meaning, he, hd, hs, checkFrom_keep, hn0, hprev, hal', hbl', htake]
    · rw [compareByte_next st n rest hs h1 h2]
      simp [meaning, he, hd, hs]

theorem inv_compare (st : State α) (hi : Inv st) (hn : terminal st = false)
    (hc : st.comparing = true) : Inv (compareByte st) := by
  obtain ⟨n, rest, hs, hpos, hoff, hal, hbl, hpre, hprev⟩ := compare_head st hi hn hc
  intro hc' he' hd'
  by_cases h1 : st.a[st.offset]? ≠ st.b[st.offset]?
  · rw [compareByte_mismatch st n rest hs h1] at he'
    simp at he'
  · have hbyte : st.a[st.offset]? = st.b[st.offset]? := not_not.mp h1
    by_cases h2 : st.offset + 1 = n
    · rw [compareByte_done st n rest hs h1 h2] at hc'
      simp at hc'
    · rw [compareByte_next st n rest hs h1 h2]
      refine ⟨⟨.keep, n⟩, rest, hs, rfl, hpos, (show st.offset + 1 < n by omega), hal, hbl, ?_, hprev⟩
      exact take_succ_of_getElem? st.a st.b st.offset hpre hbyte

theorem rank_compare_lt (st : State α) (hi : Inv st) (hn : terminal st = false)
    (hc : st.comparing = true) : rank (compareByte st) < rank st := by
  obtain ⟨n, rest, hs, hpos, hoff, hal, hbl, hpre, hprev⟩ := compare_head st hi hn hc
  obtain ⟨he, hd⟩ := not_terminal_fields st hn
  have hR := rankSpans_pos rest
  have hrank : rank st = (n - st.offset) + rankSpans rest := by
    simp [rank, hn, hc, hs]
  by_cases h1 : st.a[st.offset]? ≠ st.b[st.offset]?
  · rw [compareByte_mismatch st n rest hs h1]
    have hz : rank { st with error := some .unequalKeep } = 0 := by
      simp [rank, terminal]
    rw [hz, hrank]
    omega
  · by_cases h2 : st.offset + 1 = n
    · rw [compareByte_done st n rest hs h1 h2]
      have hr : rank { st with spans := rest, a := st.a.drop n, b := st.b.drop n, previous := some .keep, offset := 0, comparing := false } = rankSpans rest := by
        simp [rank, terminal, he, hd]
      rw [hr, hrank]
      omega
    · rw [compareByte_next st n rest hs h1 h2]
      have hr : rank { st with offset := st.offset + 1 } = (n - (st.offset + 1)) + rankSpans rest := by
        simp [rank, terminal, he, hd, hc, hs]
      rw [hr, hrank]
      omega

theorem terminal_of_error (st : State α) (e : Plan.Error) (h : st.error = some e) :
    terminal st = true := by
  simp [terminal, h]

theorem rank_terminal_zero (st : State α) (h : terminal st = true) : rank st = 0 := by
  simp [rank, h]

theorem finish_error_or_done (st : State α) : terminal (finishCoverage st) = true :=
  finish_terminal st

/-! Inspect unit: one span, without an active KEEP. -/

theorem inspect_keep_meaning (st : State α) (hn : terminal st = false) (n : ℕ) (rest : List Span)
    (hs : st.spans = ⟨.keep, n⟩ :: rest) : meaning (inspectSpan st) = meaning st := by
  obtain ⟨he, hd⟩ := not_terminal_fields st hn
  by_cases h0 : n = 0
  · simp [inspectSpan, meaning, hs, he, hd, checkFrom_keep, h0]
  · by_cases hadj : st.previous = some .keep
    · simp [inspectSpan, meaning, hs, he, hd, checkFrom_keep, h0, hadj]
    · by_cases hal : st.a.length < n
      · simp [inspectSpan, meaning, hs, he, hd, checkFrom_keep, h0, hadj, hal]
      · by_cases hbl : st.b.length < n
        · simp [inspectSpan, meaning, hs, he, hd, checkFrom_keep, h0, hadj, hal, hbl]
        · simp [inspectSpan, meaning, hs, he, hd, checkFrom_keep, h0, hadj, hal, hbl]

theorem inspect_delete_meaning (st : State α) (hn : terminal st = false) (n : ℕ) (rest : List Span)
    (hs : st.spans = ⟨.delete, n⟩ :: rest) : meaning (inspectSpan st) = meaning st := by
  obtain ⟨he, hd⟩ := not_terminal_fields st hn
  by_cases h0 : n = 0
  · simp [inspectSpan, meaning, hs, he, hd, checkFrom_delete, h0]
  · by_cases hadj : st.previous = some .delete
    · simp [inspectSpan, meaning, hs, he, hd, checkFrom_delete, h0, hadj]
    · by_cases hal : st.a.length < n
      · simp [inspectSpan, meaning, hs, he, hd, checkFrom_delete, h0, hadj, hal]
      · simp [inspectSpan, meaning, hs, he, hd, checkFrom_delete, h0, hadj, hal]

theorem inspect_insert_meaning (st : State α) (hn : terminal st = false) (n : ℕ) (rest : List Span)
    (hs : st.spans = ⟨.insert, n⟩ :: rest) : meaning (inspectSpan st) = meaning st := by
  obtain ⟨he, hd⟩ := not_terminal_fields st hn
  by_cases h0 : n = 0
  · simp [inspectSpan, meaning, hs, he, hd, checkFrom_insert, h0]
  · by_cases hadj : st.previous = some .insert
    · simp [inspectSpan, meaning, hs, he, hd, checkFrom_insert, h0, hadj]
    · by_cases hbl : st.b.length < n
      · simp [inspectSpan, meaning, hs, he, hd, checkFrom_insert, h0, hadj, hbl]
      · simp [inspectSpan, meaning, hs, he, hd, checkFrom_insert, h0, hadj, hbl]

theorem inspect_meaning (st : State α) (hn : terminal st = false) (hc : st.comparing = false)
    (s : Span) (rest : List Span) (hs : st.spans = s :: rest) :
    meaning (inspectSpan st) = meaning st := by
  obtain ⟨k, n⟩ := s
  cases k
  · exact inspect_keep_meaning st hn n rest hs
  · exact inspect_delete_meaning st hn n rest hs
  · exact inspect_insert_meaning st hn n rest hs

theorem rank_inspect_lt (st : State α) (hn : terminal st = false) (hc : st.comparing = false)
    (s : Span) (rest : List Span) (hs : st.spans = s :: rest) :
    rank (inspectSpan st) < rank st := by
  obtain ⟨he, hd⟩ := not_terminal_fields st hn
  obtain ⟨k, n⟩ := s
  have hR := rankSpans_pos rest
  have hrank : rank st = spanCost ⟨k, n⟩ + rankSpans rest := by
    simp [rank, hn, hc, hs, rankSpans]
  have hcost := spanCost_pos ⟨k, n⟩
  cases k
  · by_cases h0 : n = 0
    · have hz : rank (inspectSpan st) = 0 := by simp [inspectSpan, rank, terminal, hs, h0]
      omega
    · by_cases hadj : st.previous = some .keep
      · have hz : rank (inspectSpan st) = 0 := by simp [inspectSpan, rank, terminal, hs, h0, hadj]
        omega
      · by_cases hal : st.a.length < n
        · have hz : rank (inspectSpan st) = 0 := by simp [inspectSpan, rank, terminal, hs, h0, hadj, hal]
          omega
        · by_cases hbl : st.b.length < n
          · have hz : rank (inspectSpan st) = 0 := by simp [inspectSpan, rank, terminal, hs, h0, hadj, hal, hbl]
            omega
          · have hr : rank (inspectSpan st) = n + rankSpans rest := by
              simp [inspectSpan, rank, terminal, hs, h0, hadj, hal, hbl, he, hd]
            have hc1 : spanCost ⟨.keep, n⟩ = 1 + n := rfl
            rw [hr, hrank, hc1]
            omega
  · by_cases h0 : n = 0
    · have hz : rank (inspectSpan st) = 0 := by simp [inspectSpan, rank, terminal, hs, h0]
      omega
    · by_cases hadj : st.previous = some .delete
      · have hz : rank (inspectSpan st) = 0 := by simp [inspectSpan, rank, terminal, hs, h0, hadj]
        omega
      · by_cases hal : st.a.length < n
        · have hz : rank (inspectSpan st) = 0 := by simp [inspectSpan, rank, terminal, hs, h0, hadj, hal]
          omega
        · have hr : rank (inspectSpan st) = rankSpans rest := by
            simp [inspectSpan, rank, terminal, hs, h0, hadj, hal, he, hd, hc]
          have hc1 : spanCost ⟨.delete, n⟩ = 1 := rfl
          rw [hr, hrank, hc1]
          omega
  · by_cases h0 : n = 0
    · have hz : rank (inspectSpan st) = 0 := by simp [inspectSpan, rank, terminal, hs, h0]
      omega
    · by_cases hadj : st.previous = some .insert
      · have hz : rank (inspectSpan st) = 0 := by simp [inspectSpan, rank, terminal, hs, h0, hadj]
        omega
      · by_cases hbl : st.b.length < n
        · have hz : rank (inspectSpan st) = 0 := by simp [inspectSpan, rank, terminal, hs, h0, hadj, hbl]
          omega
        · have hr : rank (inspectSpan st) = rankSpans rest := by
            simp [inspectSpan, rank, terminal, hs, h0, hadj, hbl, he, hd, hc]
          have hc1 : spanCost ⟨.insert, n⟩ = 1 := rfl
          rw [hr, hrank, hc1]
          omega

theorem inv_inspect (st : State α) (hn : terminal st = false) (hc : st.comparing = false)
    (s : Span) (rest : List Span) (hs : st.spans = s :: rest) : Inv (inspectSpan st) := by
  obtain ⟨he, hd⟩ := not_terminal_fields st hn
  obtain ⟨k, n⟩ := s
  unfold Inv
  cases k
  · by_cases h0 : n = 0
    · intro hc' he' _
      simp [inspectSpan, hs, h0] at he'
    · by_cases hadj : st.previous = some .keep
      · intro hc' he' _
        simp [inspectSpan, hs, h0, hadj] at he'
      · by_cases hal : st.a.length < n
        · intro hc' he' _
          simp [inspectSpan, hs, h0, hadj, hal] at he'
        · by_cases hbl : st.b.length < n
          · intro hc' he' _
            simp [inspectSpan, hs, h0, hadj, hal, hbl] at he'
          · intro _ _ _
            have hsucc : inspectSpan st = { st with comparing := true, offset := 0 } := by
              simp [inspectSpan, hs, h0, hadj, hal, hbl]
            rw [hsucc]
            exact ⟨⟨.keep, n⟩, rest, hs, rfl, Nat.pos_of_ne_zero h0, Nat.pos_of_ne_zero h0,
              Nat.not_lt.mp hal, Nat.not_lt.mp hbl, rfl, hadj⟩
  · by_cases h0 : n = 0
    · intro hc' he' _
      simp [inspectSpan, hs, h0] at he'
    · by_cases hadj : st.previous = some .delete
      · intro hc' he' _
        simp [inspectSpan, hs, h0, hadj] at he'
      · by_cases hal : st.a.length < n
        · intro hc' he' _
          simp [inspectSpan, hs, h0, hadj, hal] at he'
        · intro hc' _ _
          simp [inspectSpan, hs, h0, hadj, hal, hc] at hc'
  · by_cases h0 : n = 0
    · intro hc' he' _
      simp [inspectSpan, hs, h0] at he'
    · by_cases hadj : st.previous = some .insert
      · intro hc' he' _
        simp [inspectSpan, hs, h0, hadj] at he'
      · by_cases hbl : st.b.length < n
        · intro hc' he' _
          simp [inspectSpan, hs, h0, hadj, hbl] at he'
        · intro hc' _ _
          simp [inspectSpan, hs, h0, hadj, hbl, hc] at hc'

/-! Finish unit: coverage after the final span. -/

theorem finish_meaning (st : State α) (hn : terminal st = false) (he0 : st.spans = []) :
    meaning (finishCoverage st) = meaning st := by
  obtain ⟨he, hd⟩ := not_terminal_fields st hn
  unfold finishCoverage meaning
  rw [he, hd, he0]
  simp only [Plan.checkFrom]
  split_ifs <;> simp_all

theorem rank_finish_lt (st : State α) (hn : terminal st = false) (hc : st.comparing = false)
    (he0 : st.spans = []) : rank (finishCoverage st) < rank st := by
  have hz := rank_terminal_zero _ (finish_terminal st)
  have hr : rank st = 1 := by simp [rank, hn, hc, he0, rankSpans]
  omega

theorem inv_finish (st : State α) (hc : st.comparing = false) : Inv (finishCoverage st) := by
  unfold Inv finishCoverage
  intro hc' _ _
  split_ifs at * <;> simp_all

/-! One unit, classified by the state. -/

theorem step_props (st : State α) (hi : Inv st) (hn : terminal st = false) :
    Inv (step st) ∧ rank (step st) < rank st ∧ meaning (step st) = meaning st := by
  by_cases hc : st.comparing = true
  · rw [step_compare st hn hc]
    exact ⟨inv_compare st hi hn hc, rank_compare_lt st hi hn hc, meaning_compare st hi hn hc⟩
  · have hc' : st.comparing = false := by simpa using hc
    cases hs : st.spans with
    | nil =>
      rw [step_finish st hn hc' hs]
      exact ⟨inv_finish st hc', rank_finish_lt st hn hc' hs, finish_meaning st hn hs⟩
    | cons s rest =>
      rw [step_inspect st hn hc' s rest hs]
      exact ⟨inv_inspect st hn hc' s rest hs, rank_inspect_lt st hn hc' s rest hs,
        inspect_meaning st hn hc' s rest hs⟩

/-! Driver: the unit machine run for a fuel budget, observed through `meaning`. -/

theorem drive_spec (fuel : ℕ) (st : State α) (hi : Inv st) (hf : rank st ≤ fuel) :
    terminal (Slicing.drive step terminal fuel st).2 = true ∧
    meaning (Slicing.drive step terminal fuel st).2 = meaning st ∧
    (Slicing.drive step terminal fuel st).1 ≤ rank st := by
  induction fuel generalizing st with
  | zero =>
    have ht : terminal st = true := rank_zero_terminal st hi (by omega)
    simp [Slicing.drive, ht]
  | succ n ih =>
    by_cases ht : terminal st = true
    · simp [Slicing.drive, ht]
    · have hn : terminal st = false := by simpa using ht
      obtain ⟨hi', hlt, hm⟩ := step_props st hi hn
      obtain ⟨h1, h2, h3⟩ := ih (step st) hi' (by omega)
      simp only [Slicing.drive, hn, Bool.false_eq_true, if_false]
      exact ⟨h1, by rw [h2, hm], by omega⟩

theorem initial_inv (spans : List Span) (a b : List α) : Inv (initial spans a b) := by
  unfold Inv initial
  intro h
  simp at h

theorem initial_meaning (spans : List Span) (a b : List α) :
    meaning (initial spans a b) = Plan.check a b spans := by
  simp [meaning, initial, Plan.check]

/-- Any budget covering the initial rank reaches a terminal state whose meaning is the
    strict checker's result on the whole plan, including every error and its precedence. -/
theorem run_check (spans : List Span) (a b : List α) (fuel : ℕ)
    (hf : rank (initial spans a b) ≤ fuel) :
    terminal (Slicing.drive step terminal fuel (initial spans a b)).2 = true ∧
    meaning (Slicing.drive step terminal fuel (initial spans a b)).2 = Plan.check a b spans := by
  obtain ⟨h1, h2, _⟩ := drive_spec fuel (initial spans a b) (initial_inv spans a b) hf
  exact ⟨h1, by rw [h2, initial_meaning]⟩

/-- Success is exactly strict validity, for every budget that covers the run. -/
theorem run_check_ok_iff (spans : List Span) (a b : List α) (fuel : ℕ)
    (hf : rank (initial spans a b) ≤ fuel) :
    meaning (Slicing.drive step terminal fuel (initial spans a b)).2 = .ok () ↔
      Plan.Valid a b spans := by
  rw [(run_check spans a b fuel hf).2, Plan.check_ok_iff]

/-- Equal total grants give identical work, status and final state, however they are split. -/
theorem partitions_eq (grants₁ grants₂ : List ℕ) (st : State α) (h : grants₁.sum = grants₂.sum) :
    Slicing.partition step terminal grants₁ st = Slicing.partition step terminal grants₂ st := by
  rw [Slicing.partition_eq, Slicing.partition_eq, h]

/-- A grant partition covering the rank reaches a terminal state with the same meaning. -/
theorem partition_run (grants : List ℕ) (st : State α) (hi : Inv st) (hf : rank st ≤ grants.sum) :
    terminal (Slicing.partition step terminal grants st).2 = true ∧
    meaning (Slicing.partition step terminal grants st).2 = meaning st ∧
    (Slicing.partition step terminal grants st).1 ≤ rank st := by
  rw [Slicing.partition_eq]
  exact drive_spec _ st hi hf

/-- A budget never buys more work than it grants. -/
theorem drive_bounded (fuel : ℕ) (st : State α) :
    (Slicing.drive step terminal fuel st).1 ≤ fuel :=
  Slicing.bounded step terminal fuel st

end VerifiedDiff.Spec.Checking
