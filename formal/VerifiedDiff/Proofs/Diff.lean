import VerifiedDiff.Proofs.Normalization
import VerifiedDiff.Spec.Diff

namespace VerifiedDiff.Spec

variable {α : Type} [DecidableEq α]

/-! The recurrence, as equations. -/

@[simp] theorem dist_nil_left (b : List α) : dist [] b = b.length := rfl

@[simp] theorem dist_cons_nil (x : α) (a : List α) : dist (x :: a) [] = a.length + 1 := rfl

theorem dist_cons_cons (x y : α) (a b : List α) :
    dist (x :: a) (y :: b) =
      if x = y then dist a b else min (dist a (y :: b)) (dist (x :: a) b) + 1 := rfl

@[simp] theorem dist_nil_right (a : List α) : dist a [] = a.length := by
  cases a <;> rfl

@[simp] theorem trace_nil_left (b : List α) : trace [] b = List.replicate b.length .insert := rfl

theorem trace_cons_nil (x : α) (a : List α) :
    trace (x :: a) [] = List.replicate (a.length + 1) .delete := rfl

theorem trace_cons_cons (x y : α) (a b : List α) :
    trace (x :: a) (y :: b) =
      if x = y then .keep :: trace a b
      else if dist a (y :: b) ≤ dist (x :: a) b then .delete :: trace a (y :: b)
      else .insert :: trace (x :: a) b := rfl

@[simp] theorem trace_nil_right (a : List α) :
    trace a [] = List.replicate a.length .delete := by
  cases a with
  | nil => rfl
  | cons x a => rfl

/-! Removing one symbol changes the distance by at most one. -/

theorem dist_cons_left_le_of {a : List α} (x : α)
    (h : ∀ b y, dist a b ≤ dist a (y :: b) + 1) :
    ∀ b, dist (x :: a) b ≤ dist a b + 1 := by
  intro b
  induction b with
  | nil => simp
  | cons y b _ =>
    rw [dist_cons_cons]
    split
    · subst_vars; exact h b _
    · omega

theorem dist_le_cons_right (a b : List α) (y : α) : dist a b ≤ dist a (y :: b) + 1 := by
  induction a generalizing b y with
  | nil => simp; omega
  | cons x a ih =>
    have h1 := dist_cons_left_le_of x ih b
    rw [dist_cons_cons]
    split
    · omega
    · have := ih b y
      omega

theorem dist_cons_left_le (x : α) (a b : List α) : dist (x :: a) b ≤ dist a b + 1 :=
  dist_cons_left_le_of x (dist_le_cons_right a) b

theorem dist_le_cons_left_of {a : List α} (x : α)
    (h : ∀ b y, dist a (y :: b) ≤ dist a b + 1) :
    ∀ b, dist a b ≤ dist (x :: a) b + 1 := by
  intro b
  induction b with
  | nil => simp; omega
  | cons y b ih =>
    rw [dist_cons_cons]
    split
    · subst_vars; exact h b _
    · have := h b y
      omega

theorem dist_cons_right_le (a b : List α) (y : α) : dist a (y :: b) ≤ dist a b + 1 := by
  induction a generalizing b y with
  | nil => simp
  | cons x a ih =>
    have h1 := dist_le_cons_left_of x ih b
    rw [dist_cons_cons]
    split
    · subst_vars; exact h1
    · omega

theorem dist_append_left (p a b : List α) : dist (p ++ a) b ≤ p.length + dist a b := by
  induction p with
  | nil => simp
  | cons x p ih =>
    have := dist_cons_left_le x (p ++ a) b
    simp only [List.cons_append, List.length_cons]
    omega

theorem dist_append_right (a p b : List α) : dist a (p ++ b) ≤ p.length + dist a b := by
  induction p with
  | nil => simp
  | cons y p ih =>
    have := dist_cons_right_le a (p ++ b) y
    simp only [List.cons_append, List.length_cons]
    omega

theorem dist_append_append (p a b : List α) : dist (p ++ a) (p ++ b) = dist a b := by
  induction p with
  | nil => rfl
  | cons x p ih => simp [dist_cons_cons, ih]

theorem dist_le_length (a b : List α) : dist a b ≤ a.length + b.length := by
  simpa using dist_append_left a [] b

/-! Optimality: no script reconstructing the target costs less. -/

omit [DecidableEq α] in
theorem cost_edit_cons (e : Edit α) (rest : List (Edit α)) : cost (e :: rest) = editCost e + cost rest := by
  simp [cost]

theorem dist_le_cost {Q : List (Edit α)} {a b : List α} (h : meaning a Q = some b) :
    dist a b ≤ cost Q := by
  induction Q generalizing a b with
  | nil =>
    simp only [meaning] at h
    split at h <;> simp_all
  | cons e Q ih =>
    rw [cost_edit_cons]
    cases e with
    | keep n =>
      simp only [meaning] at h
      split at h
      · simp at h
      · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
        have := ih hr
        have e := dist_append_append (a.take n) (a.drop n) r
        rw [List.take_append_drop] at e
        rw [e]
        simpa [editCost] using this
    | delete n =>
      simp only [meaning] at h
      split at h
      · simp at h
      · rename_i hn
        have := ih h
        have hl : (a.take n).length = n := by simp; omega
        rw [← List.take_append_drop n a]
        have := dist_append_left (a.take n) (a.drop n) b
        simp only [editCost]
        omega
    | insert bs =>
      simp only [meaning] at h
      split at h
      · simp at h
      · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
        have := ih hr
        have := dist_append_right a bs r
        simp only [editCost]
        omega

/-! The traceback reconstructs the target at cost `dist`. -/

/-- Per-symbol reconstruction: each transition reads the symbols it consumes. -/
def Fits : List α → List α → List Kind → Prop
  | [], [], [] => True
  | x :: a, y :: b, .keep :: ks => x = y ∧ Fits a b ks
  | _ :: a, b, .delete :: ks => Fits a b ks
  | a, _ :: b, .insert :: ks => Fits a b ks
  | _, _, _ => False

/-- Symbols deleted or inserted. -/
def kindCost : List Kind → Nat
  | [] => 0
  | .keep :: ks => kindCost ks
  | _ :: ks => kindCost ks + 1

omit [DecidableEq α] in
theorem fits_inserts (b : List α) : Fits [] b (List.replicate b.length .insert) := by
  induction b with
  | nil => trivial
  | cons y b ih => exact ih

omit [DecidableEq α] in
theorem fits_deletes (a : List α) : Fits a [] (List.replicate a.length .delete) := by
  induction a with
  | nil => trivial
  | cons x a ih => exact ih

theorem kindCost_replicate (k : Kind) (hk : k ≠ .keep) (n : Nat) :
    kindCost (List.replicate n k) = n := by
  induction n with
  | zero => rfl
  | succ n ih => cases k <;> simp_all [List.replicate_succ, kindCost]

theorem trace_fits (a b : List α) : Fits a b (trace a b) ∧ kindCost (trace a b) = dist a b := by
  induction a generalizing b with
  | nil => exact ⟨fits_inserts b, by simp [kindCost_replicate]⟩
  | cons x a ih =>
    induction b with
    | nil =>
      refine ⟨by simpa [trace_cons_nil] using fits_deletes (x :: a), ?_⟩
      rw [trace_cons_nil, kindCost_replicate _ (by decide)]
      simp
    | cons y b ihb =>
      rw [trace_cons_cons, dist_cons_cons]
      by_cases hxy : x = y
      · subst hxy
        simp only [if_true]
        exact ⟨⟨rfl, (ih b).1⟩, by simp [kindCost, (ih b).2]⟩
      · simp only [hxy, if_false]
        split
        · exact ⟨(ih (y :: b)).1, by simp [kindCost, (ih (y :: b)).2]; omega⟩
        · exact ⟨ihb.1, by simp [kindCost, ihb.2]; omega⟩

omit [DecidableEq α] in
theorem fits_keeps {a b : List α} {n : Nat} {ks : List Kind}
    (h : Fits a b (List.replicate n .keep ++ ks)) :
    n ≤ a.length ∧ a.take n = b.take n ∧ Fits (a.drop n) (b.drop n) ks := by
  induction n generalizing a b with
  | zero => simpa using h
  | succ n ih =>
    rcases a with _ | ⟨x, a⟩ <;> rcases b with _ | ⟨y, b⟩ <;>
      simp only [List.replicate_succ, List.cons_append, Fits] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2, h3⟩ := ih h
    simp_all

omit [DecidableEq α] in
theorem fits_deletes_inv {a b : List α} {n : Nat} {ks : List Kind}
    (h : Fits a b (List.replicate n .delete ++ ks)) :
    n ≤ a.length ∧ Fits (a.drop n) b ks := by
  induction n generalizing a with
  | zero => simpa using h
  | succ n ih =>
    rcases a with _ | ⟨x, a⟩
    · rcases b with _ | ⟨y, b⟩ <;> simp [List.replicate_succ, Fits] at h
    · simp only [List.replicate_succ, List.cons_append, Fits] at h
      obtain ⟨h1, h2⟩ := ih h
      simp_all

omit [DecidableEq α] in
theorem fits_inserts_inv {a b : List α} {n : Nat} {ks : List Kind}
    (h : Fits a b (List.replicate n .insert ++ ks)) :
    n ≤ b.length ∧ Fits a (b.drop n) ks := by
  induction n generalizing b with
  | zero => simpa using h
  | succ n ih =>
    rcases b with _ | ⟨y, b⟩
    · rcases a with _ | ⟨x, a⟩ <;> simp [List.replicate_succ, Fits] at h
    · have h' : Fits a b (List.replicate n .insert ++ ks) := by
        rcases a with _ | ⟨x, a⟩ <;> simpa [List.replicate_succ, Fits] using h
      obtain ⟨h1, h2⟩ := ih h'
      simp_all

theorem kindCost_append (ks ls : List Kind) : kindCost (ks ++ ls) = kindCost ks + kindCost ls := by
  induction ks with
  | nil => simp [kindCost]
  | cons k ks ih => cases k <;> simp [kindCost, ih] <;> omega

omit [DecidableEq α] in
/-- A plan of nonempty spans whose transitions fit reconstructs the target at
    the cost of its transitions. -/
theorem planEdits_fits (s : List Span) (hs : ∀ sp ∈ s, sp.count ≠ 0) {a b : List α}
    (h : Fits a b (expand s)) :
    meaning a (planEdits b s) = some b ∧ cost (planEdits b s) = kindCost (expand s) := by
  induction s generalizing a b with
  | nil =>
    rcases a with _ | ⟨x, a⟩ <;> rcases b with _ | ⟨y, b⟩ <;> simp_all [Fits, expand, planEdits, meaning, cost, kindCost]
  | cons sp rest ih =>
    obtain ⟨k, n⟩ := sp
    have hn : n ≠ 0 := hs ⟨k, n⟩ (by simp)
    have hrest : ∀ sp ∈ rest, sp.count ≠ 0 := fun sp h => hs sp (by simp [h])
    simp only [expand] at h
    cases k with
    | keep =>
      obtain ⟨h1, h2, h3⟩ := fits_keeps h
      obtain ⟨m, c⟩ := ih hrest h3
      refine ⟨?_, ?_⟩
      · simp only [planEdits, meaning, m, Option.map_some]
        rw [if_neg (by omega), h2, List.take_append_drop]
      · rw [planEdits, cost_edit_cons, c]
        simp only [expand]
        rw [kindCost_append, kindCost_replicate_keep n]
        simp [editCost]
    | delete =>
      obtain ⟨h1, h3⟩ := fits_deletes_inv h
      obtain ⟨m, c⟩ := ih hrest h3
      refine ⟨?_, ?_⟩
      · simp only [planEdits, meaning, m]
        rw [if_neg (by omega)]
      · rw [planEdits, cost_edit_cons, c]
        simp only [expand]
        rw [kindCost_append, kindCost_replicate _ (by decide)]
        simp [editCost]
    | insert =>
      obtain ⟨h1, h3⟩ := fits_inserts_inv h
      obtain ⟨m, c⟩ := ih hrest h3
      refine ⟨?_, ?_⟩
      · have hne : b.take n ≠ [] := by
          intro he
          have := congrArg List.length he
          rw [List.length_take, List.length_nil] at this
          omega
        simp only [planEdits, meaning, m, Option.map_some, List.take_append_drop, hne, if_false]
      · rw [planEdits, cost_edit_cons, c]
        simp only [expand]
        rw [kindCost_append, kindCost_replicate _ (by decide)]
        simp [editCost]; omega
where
  kindCost_replicate_keep (n : Nat) : kindCost (List.replicate n .keep) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ, kindCost] using ih

/-! Grouping into canonical spans. -/

theorem runs_canonical (ks : List Kind) : Canonical (runs ks) := by
  induction ks with
  | nil => trivial
  | cons k ks ih => exact cons_canonical _ _ (by simp) ih

theorem runs_counts (ks : List Kind) : ∀ sp ∈ runs ks, sp.count ≠ 0 :=
  (runs_canonical ks).counts

theorem expand_runs (ks : List Kind) : expand (runs ks) = ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [runs, expand_cons, expand, ih]

theorem cons_length (s : Span) (rest : List Span) : (cons s rest).length ≤ rest.length + 1 := by
  rcases rest with _ | ⟨t, ts⟩
  · simp [cons]
  · simp only [cons]; split <;> simp

theorem runs_length (ks : List Kind) : (runs ks).length ≤ ks.length := by
  induction ks with
  | nil => simp [runs]
  | cons k ks ih =>
    have := cons_length ⟨k, 1⟩ (runs ks)
    simp only [runs, List.length_cons]
    omega

theorem trace_length (a b : List α) : (trace a b).length ≤ a.length + b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    induction b with
    | nil => simp
    | cons y b ihb =>
      rw [trace_cons_cons]
      have h1 := ih b
      have h2 := ih (y :: b)
      split
      · simp; omega
      · split <;> simp at * <;> omega

/-! The reference diff's public properties. -/

/-- Reconstruction (section 3.3, `P-02`). -/
theorem diff_meaning (a b : List α) : meaning a (planEdits b (diff a b)) = some b :=
  (planEdits_fits _ (runs_counts _) (by rw [expand_runs]; exact (trace_fits a b).1)).1

theorem diff_cost (a b : List α) : cost (planEdits b (diff a b)) = dist a b := by
  unfold diff
  rw [(planEdits_fits _ (runs_counts _) (by rw [expand_runs]; exact (trace_fits a b).1)).2,
    expand_runs, (trace_fits a b).2]

/-- Minimum cost (section 3.3, `P-03`): competitors range over every script. -/
theorem diff_optimal {a b : List α} {Q : List (Edit α)} (h : meaning a Q = some b) :
    cost (planEdits b (diff a b)) ≤ cost Q := by
  rw [diff_cost]; exact dist_le_cost h

/-- `dist` is the minimum cost of a script reconstructing the target, so the
    policy compares true remaining costs. -/
theorem dist_minimal (a b : List α) :
    (∃ Q, meaning a Q = some b ∧ cost Q = dist a b) ∧
      ∀ Q, meaning a Q = some b → dist a b ≤ cost Q :=
  ⟨⟨_, diff_meaning a b, diff_cost a b⟩, fun _ h => dist_le_cost h⟩

theorem diff_canonical (a b : List α) : Canonical (diff a b) := runs_canonical _

/-- `n + m` spans always suffice. -/
theorem diff_length_le (a b : List α) : (diff a b).length ≤ a.length + b.length :=
  Nat.le_trans (runs_length _) (trace_length a b)

omit [DecidableEq α] in
/-- Fitting transitions consume exactly the source and produce exactly the target. -/
theorem fits_count {a b : List α} {ks : List Kind} (h : Fits a b ks) :
    ks.count .keep + ks.count .delete = a.length ∧ ks.count .keep + ks.count .insert = b.length := by
  induction ks generalizing a b with
  | nil =>
    rcases a with _ | ⟨x, a⟩ <;> rcases b with _ | ⟨y, b⟩ <;> simp_all [Fits]
  | cons k ks ih =>
    cases k with
    | keep =>
      rcases a with _ | ⟨x, a⟩ <;> rcases b with _ | ⟨y, b⟩ <;> simp only [Fits] at h
      obtain ⟨h1, h2⟩ := ih h.2
      simp only [List.count_cons, List.length_cons]
      simp; omega
    | delete =>
      rcases a with _ | ⟨x, a⟩
      · rcases b with _ | ⟨y, b⟩ <;> simp [Fits] at h
      · simp only [Fits] at h
        obtain ⟨h1, h2⟩ := ih h
        simp only [List.count_cons, List.length_cons]
        simp; omega
    | insert =>
      rcases b with _ | ⟨y, b⟩
      · rcases a with _ | ⟨x, a⟩ <;> simp [Fits] at h
      · have h' : Fits a b ks := by rcases a with _ | ⟨x, a⟩ <;> simpa [Fits] using h
        obtain ⟨h1, h2⟩ := ih h'
        simp only [List.count_cons, List.length_cons]
        simp; omega

/-- The spans consume exactly the source and produce exactly the target, so
    no INSERT or KEEP runs past the target. -/
theorem diff_covers (a b : List α) :
    (expand (diff a b)).count .keep + (expand (diff a b)).count .delete = a.length ∧
      (expand (diff a b)).count .keep + (expand (diff a b)).count .insert = b.length := by
  unfold diff
  rw [expand_runs]
  exact fits_count (trace_fits a b).1

/-! The longest-common-subsequence identity (section 3.3). -/

/-- Every common subsequence bounds the distance from above. -/
theorem dist_le_of_sublist (a b s : List α) (ha : List.Sublist s a) (hb : List.Sublist s b) :
    2 * s.length + dist a b ≤ a.length + b.length := by
  induction a generalizing b s with
  | nil => simp at ha; subst ha; simp
  | cons x a ih =>
    induction b generalizing s with
    | nil => simp at hb; subst hb; simp
    | cons y b ihb =>
      rcases List.sublist_cons_iff.mp ha with ha' | ⟨s', rfl, ha'⟩
      · have := ih (y :: b) s ha' hb
        have := dist_cons_left_le x a (y :: b)
        simp only [List.length_cons] at *
        omega
      · rcases List.sublist_cons_iff.mp hb with hb' | ⟨s'', hs, hb'⟩
        · have := ihb (x :: s') ha hb'
          have := dist_cons_right_le (x :: a) b y
          simp only [List.length_cons] at *
          omega
        · simp only [List.cons.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          have := ih b s' ha' hb'
          simp only [dist_cons_cons, if_true, List.length_cons]
          omega

omit [DecidableEq α] in
/-- The source symbols the transitions keep. -/
def kept : List α → List Kind → List α
  | x :: a, .keep :: ks => x :: kept a ks
  | _ :: a, .delete :: ks => kept a ks
  | a, .insert :: ks => kept a ks
  | _, _ => []

omit [DecidableEq α] in
theorem kept_fits {a b : List α} {ks : List Kind} (h : Fits a b ks) :
    List.Sublist (kept a ks) a ∧ List.Sublist (kept a ks) b ∧ 2 * (kept a ks).length + kindCost ks = a.length + b.length := by
  induction ks generalizing a b with
  | nil =>
    rcases a with _ | ⟨x, a⟩ <;> rcases b with _ | ⟨y, b⟩ <;> simp_all [Fits, kept, kindCost]
  | cons k ks ih =>
    cases k with
    | keep =>
      rcases a with _ | ⟨x, a⟩ <;> rcases b with _ | ⟨y, b⟩ <;> simp only [Fits] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨h1, h2, h3⟩ := ih h
      simp only [kept, kindCost, List.length_cons]
      exact ⟨h1.cons_cons x, h2.cons_cons x, by omega⟩
    | delete =>
      rcases a with _ | ⟨x, a⟩
      · rcases b with _ | ⟨y, b⟩ <;> simp [Fits] at h
      · simp only [Fits] at h
        obtain ⟨h1, h2, h3⟩ := ih h
        simp only [kept, kindCost, List.length_cons]
        exact ⟨h1.cons x, h2, by omega⟩
    | insert =>
      rcases b with _ | ⟨y, b⟩
      · rcases a with _ | ⟨x, a⟩ <;> simp [Fits] at h
      · have h' : Fits a b ks := by rcases a with _ | ⟨x, a⟩ <;> simpa [Fits] using h
        obtain ⟨h1, h2, h3⟩ := ih h'
        have hk : kept a (.insert :: ks) = kept a ks := by rcases a <;> rfl
        simp only [hk, kindCost, List.length_cons]
        exact ⟨h1, h2.cons y, by omega⟩

/-- `dist a b = n + m - 2 * LCS(a, b)`: every common subsequence bounds the
    distance, and the policy's kept symbols attain the bound. -/
theorem dist_lcs (a b : List α) :
    (∀ s, List.Sublist s a → List.Sublist s b → 2 * s.length + dist a b ≤ a.length + b.length) ∧
      ∃ s, List.Sublist s a ∧ List.Sublist s b ∧ 2 * s.length + dist a b = a.length + b.length := by
  refine ⟨fun s ha hb => dist_le_of_sublist a b s ha hb, ?_⟩
  obtain ⟨hf, hc⟩ := trace_fits a b
  obtain ⟨h1, h2, h3⟩ := kept_fits hf
  exact ⟨_, h1, h2, by rw [← hc]; exact h3⟩

/-! Appending transitions one at a time, as the Rust traceback does. -/

/-- Appends one transition, extending the last span when the kind repeats. -/
def pushBack : List Span → Kind → List Span
  | [], k => [⟨k, 1⟩]
  | [t], k => if t.kind = k then [⟨k, t.count + 1⟩] else [t, ⟨k, 1⟩]
  | t :: u :: rest, k => t :: pushBack (u :: rest) k

theorem pushBack_snoc (s : List Span) (t : Span) (k : Kind) :
    pushBack (s ++ [t]) k = s ++ (if t.kind = k then [⟨k, t.count + 1⟩] else [t, ⟨k, 1⟩]) := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    rcases s with _ | ⟨v, s⟩
    · rfl
    · simp only [List.cons_append] at ih ⊢
      rw [pushBack, ih]

theorem cons_pushBack (s : Span) (l : List Span) (k : Kind) :
    cons s (pushBack l k) = pushBack (cons s l) k := by
  rcases l with _ | ⟨t, _ | ⟨u, rest⟩⟩
  · simp only [pushBack, cons]
    split <;> simp_all
  · simp only [pushBack]
    by_cases htk : t.kind = k
    · simp only [htk, if_true, cons]
      by_cases hs : s.kind = k
      · simp [hs, pushBack, Nat.add_assoc]
      · simp [hs, htk, pushBack]
    · simp only [htk, if_false, cons]
      by_cases hs : s.kind = t.kind
      · simp [hs, htk, pushBack]
      · simp [hs, pushBack, htk]
  · simp only [pushBack, cons]
    split <;> simp [pushBack]

theorem runs_snoc (p : List Kind) (k : Kind) : runs (p ++ [k]) = pushBack (runs p) k := by
  induction p with
  | nil => rfl
  | cons x p ih => simp [runs, ih, cons_pushBack]

theorem pushBack_length (s : List Span) (k : Kind) : s.length ≤ (pushBack s k).length := by
  induction s with
  | nil => simp
  | cons t s ih =>
    rcases s with _ | ⟨u, s⟩
    · simp only [pushBack]; split <;> simp
    · simp only [pushBack, List.length_cons] at ih ⊢; omega

theorem runs_append_length (p q : List Kind) : (runs p).length ≤ (runs (p ++ q)).length := by
  induction q generalizing p with
  | nil => simp
  | cons x q ih =>
    have h1 := pushBack_length (runs p) x
    have h2 := ih (p ++ [x])
    rw [runs_snoc] at h2
    simp only [List.append_assoc, List.singleton_append] at h2
    omega

theorem count_le_expand {s : List Span} {sp : Span} (h : sp ∈ s) : sp.count ≤ (expand s).length := by
  induction s with
  | nil => simp at h
  | cons t s ih =>
    simp only [List.mem_cons] at h
    simp only [expand, List.length_append, List.length_replicate]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem runs_count_le {p : List Kind} {sp : Span} (h : sp ∈ runs p) : sp.count ≤ p.length := by
  simpa [expand_runs] using count_le_expand h

/-- The cursors after one transition. -/
def succ : Kind → Nat × Nat → Nat × Nat
  | .keep, (i, j) => (i + 1, j + 1)
  | .delete, (i, j) => (i + 1, j)
  | .insert, (i, j) => (i, j + 1)

end VerifiedDiff.Spec
