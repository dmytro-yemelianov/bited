import VerifiedDiff.Spec.Patch

namespace VerifiedDiff.Spec

theorem write_length {α} (buffer bytes : List α) (d : Nat)
    (h : d + bytes.length ≤ buffer.length) :
    (write buffer d bytes).length = buffer.length := by
  simp only [write, List.length_append, List.length_take, List.length_drop]
  omega

theorem step_bounds {α} (source literals buffer : List α) (op : Op) (s d : Nat)
    (hs : s ≤ source.length) (hd : d ≤ buffer.length) :
    (step source literals op s d buffer).2.length = buffer.length ∧
    ∀ s' d', (step source literals op s d buffer).1 = .ok (s', d') →
      s' ≤ source.length ∧ d' ≤ buffer.length := by
  cases op <;> simp only [step] <;> split_ifs <;> simp_all
  all_goals try simp_all [write, List.length_take, List.length_drop]
  all_goals omega

theorem step_progress {α} (source literals buffer output : List α) (op : Op)
    (s d s' d' : Nat) (h : step source literals op s d buffer = (.ok (s', d'), output)) :
    s + d < s' + d' := by
  cases op <;> simp only [step] at h <;> split_ifs at h <;> simp_all <;> omega

theorem write_append {α} (buffer a b : List α) (d : Nat)
    (ha : d + a.length ≤ buffer.length) :
    write (write buffer d a) (d+a.length) b = write buffer d (a++b) := by
  have hd : d ≤ buffer.length := by omega
  simp [write, List.take_append, List.drop_append, List.take_take, List.drop_drop,
    Nat.min_eq_left hd, Nat.add_assoc]
  rw [List.drop_eq_nil_of_le (show (buffer.take d).length ≤ d+(a.length+b.length) by simp; omega),
    List.drop_eq_nil_of_le (show a.length ≤ a.length+b.length by omega)]
  rfl

theorem run_success {α} (source literals : List α) (ops : List Op)
    (s d : Nat) (buffer target : List α)
    (hs : s ≤ source.length)
    (valid : ProgramValid (source.drop s) literals ops target)
    (capacity : d + target.length ≤ buffer.length) :
    run source literals ops s d buffer = (.ok (d+target.length), write buffer d target) := by
  induction ops generalizing s d buffer target with
  | nil =>
    simp only [ProgramValid, List.map_nil, meaning] at valid
    split at valid
    · simp_all [run, write]; omega
    · simp_all
  | cons op rest ih =>
    rcases valid with ⟨ranges, hm⟩
    have tailRanges : LiteralRanges literals rest := by
      intro offset n h
      exact ranges offset n (List.mem_cons_of_mem op h)
    cases op with
    | keep n =>
      simp only [List.map_cons, toEdit, meaning] at hm
      split at hm
      · simp_all
      · rename_i hn
        simp only [Option.map_eq_some_iff] at hm
        obtain ⟨tail, ht, he⟩ := hm
        have hn0 : n ≠ 0 := by tauto
        have hsn : s+n ≤ source.length := by simp only [List.length_drop] at hn; omega
        have hlen : ((source.drop s).take n).length = n := by simp; omega
        have hdn : d+n ≤ buffer.length := by rw [← he, List.length_append, hlen] at capacity; omega
        have capTail : d+n+tail.length ≤ (write buffer d ((source.drop s).take n)).length := by
          rw [write_length buffer _ d (by rw [hlen]; exact hdn)]
          rw [← he, List.length_append, hlen] at capacity
          omega
        have hrec := ih (s+n) (d+n) (write buffer d ((source.drop s).take n)) tail hsn
          ⟨tailRanges, by simpa [List.drop_drop] using ht⟩ capTail
        simp only [run, step]
        rw [if_neg hn0, if_neg (by omega), if_neg (by omega)]
        simp only []
        rw [hrec, ← he]
        have hw := write_append buffer ((source.drop s).take n) tail d (by rw [hlen]; exact hdn)
        rw [hlen] at hw
        rw [hw]
        simp [hlen, Nat.add_assoc]
    | delete n =>
      simp only [List.map_cons, toEdit, meaning] at hm
      split at hm
      · simp_all
      · rename_i hn
        have hn0 : n ≠ 0 := by tauto
        have hsn : s+n ≤ source.length := by simp only [List.length_drop] at hn; omega
        simp only [run, step]
        rw [if_neg hn0, if_neg (by omega)]
        exact ih (s+n) d buffer target hsn ⟨tailRanges, by simpa [List.drop_drop] using hm⟩ capacity
    | insert offset n =>
      simp only [List.map_cons, toEdit, meaning] at hm
      split at hm
      · simp_all
      · rename_i hn
        have hr : offset+n ≤ literals.length := ranges offset n (by simp)
        have hn0 : n ≠ 0 := by intro h; simp [h] at hn
        have hlen : ((literals.drop offset).take n).length = n := by simp; omega
        simp only [Option.map_eq_some_iff] at hm
        obtain ⟨tail, ht, he⟩ := hm
        have hdn : d+n ≤ buffer.length := by rw [← he, List.length_append, hlen] at capacity; omega
        have capTail : d+n+tail.length ≤ (write buffer d ((literals.drop offset).take n)).length := by
          rw [write_length buffer _ d (by rw [hlen]; exact hdn)]
          rw [← he, List.length_append, hlen] at capacity
          omega
        have hrec := ih s (d+n) (write buffer d ((literals.drop offset).take n)) tail hs
          ⟨tailRanges, ht⟩ capTail
        simp only [run, step]
        rw [if_neg hn0, if_neg (by omega), if_neg (by omega)]
        simp only []
        rw [hrec, ← he]
        have hw := write_append buffer ((literals.drop offset).take n) tail d (by rw [hlen]; exact hdn)
        rw [hlen] at hw
        rw [hw]
        simp [hlen, Nat.add_assoc]

/-- Every successful bounded run has an unbounded byte meaning. -/
theorem run_sound {α} (source literals : List α) (ops : List Op)
    (s d : Nat) (buffer result : List α) (length : Nat)
    (hs : s ≤ source.length) (hd : d ≤ buffer.length)
    (h : run source literals ops s d buffer = (.ok length, result)) :
    ∃ target, ProgramValid (source.drop s) literals ops target ∧
      d+target.length = length ∧ result = write buffer d target ∧ length ≤ buffer.length := by
  induction ops generalizing s d buffer result length with
  | nil =>
    simp only [run] at h
    split at h
    · rename_i he
      simp only [Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨[], ?_, by simp, ?_, hd⟩
      · simp [ProgramValid, LiteralRanges, meaning, he]
      · simp [write]
    · simp at h
  | cons op rest ih =>
    cases op with
    | keep n =>
      simp only [run, step] at h
      split_ifs at h with hz hr hc <;> try simp at h
      have hsn : s+n ≤ source.length := by omega
      have hdn : d+n ≤ buffer.length := by omega
      have hlen : ((source.drop s).take n).length = n := by simp; omega
      have hb : (write buffer d ((source.drop s).take n)).length = buffer.length :=
        write_length _ _ _ (by rw [hlen]; exact hdn)
      obtain ⟨tail, hv, hlength, hout, hcap⟩ := ih (s+n) (d+n) _ result length hsn (by omega) h
      refine ⟨(source.drop s).take n ++ tail, ?_, ?_, ?_, by omega⟩
      · constructor
        · intro offset count hm
          simp at hm
          exact hv.1 offset count hm
        · have hmeaning := hv.2
          simp only [List.map_cons, toEdit, meaning]
          rw [if_neg (by simp only [List.length_drop]; omega)]
          simpa [List.drop_drop] using congrArg (Option.map (((source.drop s).take n) ++ ·)) hmeaning
      · simp only [List.length_append, hlen]; omega
      · rw [hout, ← write_append buffer ((source.drop s).take n) tail d (by rw [hlen]; exact hdn), hlen]
    | delete n =>
      simp only [run, step] at h
      split_ifs at h with hz hr <;> try simp at h
      have hsn : s+n ≤ source.length := by omega
      obtain ⟨target, hv, hlength, hout, hcap⟩ := ih (s+n) d buffer result length hsn hd h
      refine ⟨target, ?_, hlength, hout, hcap⟩
      constructor
      · intro offset count hm
        simp at hm
        exact hv.1 offset count hm
      · simp only [List.map_cons, toEdit, meaning]
        rw [if_neg (by simp only [List.length_drop]; omega)]
        simpa [List.drop_drop] using hv.2
    | insert offset n =>
      simp only [run, step] at h
      split_ifs at h with hz hr hc <;> try simp at h
      have hlit : offset+n ≤ literals.length := by omega
      have hdn : d+n ≤ buffer.length := by omega
      have hlen : ((literals.drop offset).take n).length = n := by simp; omega
      have hb : (write buffer d ((literals.drop offset).take n)).length = buffer.length :=
        write_length _ _ _ (by rw [hlen]; exact hdn)
      obtain ⟨tail, hv, hlength, hout, hcap⟩ := ih s (d+n) _ result length hs (by omega) h
      refine ⟨(literals.drop offset).take n ++ tail, ?_, ?_, ?_, by omega⟩
      · constructor
        · intro off count hm
          simp only [List.mem_cons, Op.insert.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩ | hm
          · exact hlit
          · exact hv.1 off count hm
        · simp only [List.map_cons, toEdit, meaning]
          rw [if_neg (by intro hempty; have := congrArg List.length hempty; simp [hlen] at this; contradiction), hv.2]
          rfl
      · simp only [List.length_append, hlen]; omega
      · rw [hout, ← write_append buffer ((literals.drop offset).take n) tail d (by rw [hlen]; exact hdn), hlen]

end VerifiedDiff.Spec
