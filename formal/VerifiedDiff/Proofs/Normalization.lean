import VerifiedDiff.Spec.Normalization

namespace VerifiedDiff.Spec

theorem normalize_eq_none (spans : List Span) :
    normalize spans = none ↔ ∃ s ∈ spans, s.count = 0 := by
  induction spans with
  | nil => simp [normalize]
  | cons s rest ih =>
    by_cases h : s.count = 0
    · simp [normalize, h]
    · simp [normalize, h, ih]

theorem Canonical.counts {spans : List Span} (h : Canonical spans) :
    ∀ s ∈ spans, s.count ≠ 0 := by
  induction spans with
  | nil => simp
  | cons s rest ih =>
    rcases rest with _ | ⟨t, ts⟩
    · simpa [Canonical] using h
    · intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact h.1
      · exact ih h.2.2 u (by simpa using hu)

theorem Canonical.tail {s : Span} {rest : List Span} (h : Canonical (s :: rest)) :
    Canonical rest := by
  rcases rest with _ | ⟨t, ts⟩
  · trivial
  · exact h.2.2

theorem Canonical.cons {s : Span} {rest : List Span} (hs : s.count ≠ 0)
    (hk : ∀ t ∈ rest.head?, s.kind ≠ t.kind) (h : Canonical rest) : Canonical (s :: rest) := by
  rcases rest with _ | ⟨t, ts⟩
  · exact hs
  · exact ⟨hs, hk t (by simp), h⟩

theorem cons_canonical (s : Span) (rest : List Span) (hs : s.count ≠ 0)
    (h : Canonical rest) : Canonical (cons s rest) := by
  rcases rest with _ | ⟨t, ts⟩
  · exact hs
  · by_cases hk : s.kind = t.kind
    · simp only [cons, hk, if_true]
      have ht : t.count ≠ 0 := h.counts t (by simp)
      refine Canonical.cons (by simp; omega) ?_ h.tail
      intro u hu
      rcases ts with _ | ⟨v, vs⟩
      · simp at hu
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hu
        subst hu
        exact h.2.1
    · simp only [cons, hk, if_false]
      exact ⟨hs, hk, h⟩

theorem normalize_canonical {spans ns : List Span} (h : normalize spans = some ns) :
    Canonical ns := by
  induction spans generalizing ns with
  | nil => simp [normalize] at h; subst h; trivial
  | cons s rest ih =>
    simp only [normalize] at h
    split at h
    · simp at h
    · rename_i hs
      obtain ⟨ns', h', rfl⟩ := Option.map_eq_some_iff.mp h
      exact cons_canonical s ns' hs (ih h')

/-- Canonical programs are fixed points, so no information is removed. -/
theorem normalize_of_canonical {spans : List Span} (h : Canonical spans) :
    normalize spans = some spans := by
  induction spans with
  | nil => rfl
  | cons s rest ih =>
    have hs : s.count ≠ 0 := h.counts s (by simp)
    simp only [normalize, hs, if_false, ih h.tail, Option.map_some]
    rcases rest with _ | ⟨t, ts⟩
    · rfl
    · simp [cons, h.2.1]

theorem normalize_idempotent {spans ns : List Span} (h : normalize spans = some ns) :
    normalize ns = some ns :=
  normalize_of_canonical (normalize_canonical h)

theorem normalize_length {spans ns : List Span} (h : normalize spans = some ns) :
    ns.length ≤ spans.length := by
  induction spans generalizing ns with
  | nil => simp [normalize] at h; subst h; simp
  | cons s rest ih =>
    simp only [normalize] at h
    split at h
    · simp at h
    · obtain ⟨ns', h', rfl⟩ := Option.map_eq_some_iff.mp h
      have := ih h'
      rcases ns' with _ | ⟨t, ts⟩
      · simp [cons]
      · simp only [cons]; split <;> (simp at this ⊢; omega)

theorem expand_cons (s : Span) (rest : List Span) :
    expand (cons s rest) = expand (s :: rest) := by
  rcases rest with _ | ⟨t, ts⟩
  · rfl
  · simp only [cons]
    split
    · rename_i hk
      simp only [expand]
      rw [List.replicate_add, ← hk, List.append_assoc]
    · rfl

theorem normalize_expand {spans ns : List Span} (h : normalize spans = some ns) :
    expand ns = expand spans := by
  induction spans generalizing ns with
  | nil => simp [normalize] at h; subst h; rfl
  | cons s rest ih =>
    simp only [normalize] at h
    split at h
    · simp at h
    · obtain ⟨ns', h', rfl⟩ := Option.map_eq_some_iff.mp h
      rw [expand_cons]
      simp [expand, ih h']

theorem insertLength_cons (s : Span) (rest : List Span) :
    insertLength (cons s rest) = insertLength (s :: rest) := by
  rcases rest with _ | ⟨t, ts⟩
  · rfl
  · rcases s with ⟨k, a⟩
    rcases t with ⟨l, b⟩
    simp only [cons]
    split
    · rename_i hk
      obtain rfl : k = l := hk
      cases k <;> simp [insertLength, Nat.add_assoc]
    · rfl

theorem normalize_insertLength {spans ns : List Span} (h : normalize spans = some ns) :
    insertLength ns = insertLength spans := by
  induction spans generalizing ns with
  | nil => simp [normalize] at h; subst h; rfl
  | cons s rest ih =>
    simp only [normalize] at h
    split at h
    · simp at h
    · obtain ⟨ns', h', rfl⟩ := Option.map_eq_some_iff.mp h
      rw [insertLength_cons]
      rcases s with ⟨k, a⟩
      cases k <;> simp [insertLength, ih h']

/-- The leading run of one kind in an expansion. -/
theorem takeWhile_expand (k : Kind) (s : Span) (rest : List Span)
    (hk : s.kind = k) (hrest : ∀ t ∈ rest.head?, t.kind ≠ k) (hcount : ∀ t ∈ rest, t.count ≠ 0) :
    (expand (s :: rest)).takeWhile (fun x => x = k) = List.replicate s.count k := by
  simp only [expand, hk]
  rw [List.takeWhile_append_of_pos (by simp)]
  rcases rest with _ | ⟨t, ts⟩
  · simp [expand]
  · have ht : t.kind ≠ k := hrest t (by simp)
    have hc : t.count ≠ 0 := hcount t (by simp)
    obtain ⟨m, hm⟩ : ∃ m, t.count = m + 1 := ⟨t.count - 1, by omega⟩
    simp [expand, hm, List.replicate_succ, ht]

theorem head_kind {s : Span} {rest : List Span} (h : Canonical (s :: rest)) :
    ∀ t ∈ rest.head?, t.kind ≠ s.kind := by
  rcases rest with _ | ⟨t, ts⟩
  · simp
  · intro u hu
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hu
    subst hu
    exact fun e => h.2.1 e.symm

/-- Canonical forms are unique: the expansion determines them. -/
theorem canonical_unique {ns ms : List Span} (hn : Canonical ns) (hm : Canonical ms)
    (he : expand ns = expand ms) : ns = ms := by
  induction ns generalizing ms with
  | nil =>
    rcases ms with _ | ⟨t, ts⟩
    · rfl
    · have : t.count ≠ 0 := hm.counts t (by simp)
      obtain ⟨m, hm'⟩ : ∃ m, t.count = m + 1 := ⟨t.count - 1, by omega⟩
      simp [expand, hm', List.replicate_succ] at he
  | cons s rest ih =>
    rcases ms with _ | ⟨t, ts⟩
    · have : s.count ≠ 0 := hn.counts s (by simp)
      obtain ⟨m, hm'⟩ : ∃ m, s.count = m + 1 := ⟨s.count - 1, by omega⟩
      simp [expand, hm', List.replicate_succ] at he
    · have hs : s.count ≠ 0 := hn.counts s (by simp)
      have ht : t.count ≠ 0 := hm.counts t (by simp)
      have hnrest : Canonical rest := hn.tail
      have hmrest : Canonical ts := hm.tail
      have hkind : s.kind = t.kind := by
        obtain ⟨a, ha⟩ : ∃ a, s.count = a + 1 := ⟨s.count - 1, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, t.count = b + 1 := ⟨t.count - 1, by omega⟩
        simp [expand, ha, hb, List.replicate_succ] at he
        exact he.1
      have runs := congrArg (List.takeWhile (fun x => x = s.kind)) he
      rw [takeWhile_expand s.kind s rest rfl (head_kind hn) hnrest.counts,
        takeWhile_expand s.kind t ts hkind.symm (by rw [hkind]; exact head_kind hm)
          hmrest.counts] at runs
      have hcount : s.count = t.count := by
        simpa using congrArg List.length runs
      have hst : s = t := by
        rcases s with ⟨k, a⟩; rcases t with ⟨l, b⟩
        simp_all
      subst hst
      have hrest : expand rest = expand ts := by
        simpa [expand] using he
      rw [ih hnrest hmrest hrest]

/-- Normalization is exactly the canonical program with the same expansion. -/
theorem normalize_eq_some_iff (spans ns : List Span) :
    normalize spans = some ns ↔
      (∀ s ∈ spans, s.count ≠ 0) ∧ Canonical ns ∧ expand ns = expand spans := by
  constructor
  · intro h
    refine ⟨fun s hs hz => ?_, normalize_canonical h, normalize_expand h⟩
    have : normalize spans = none := (normalize_eq_none spans).mpr ⟨s, hs, hz⟩
    simp [this] at h
  · rintro ⟨counts, hc, he⟩
    cases h : normalize spans with
    | none =>
      obtain ⟨s, hs, hz⟩ := (normalize_eq_none spans).mp h
      exact absurd hz (counts s hs)
    | some ms =>
      rw [canonical_unique (normalize_canonical h) hc (by rw [normalize_expand h, he])]

theorem merge_meaning {Byte : Type} (source literals : List Byte) (k : Kind) (a b : Nat)
    (rest : List Span) (ha : a ≠ 0) (hb : b ≠ 0)
    (hlits : insertLength (⟨k, a⟩ :: ⟨k, b⟩ :: rest) ≤ literals.length) :
    meaning source (edits literals (⟨k, a + b⟩ :: rest)) =
      meaning source (edits literals (⟨k, a⟩ :: ⟨k, b⟩ :: rest)) := by
  cases k with
  | keep =>
    simp only [edits, meaning]
    by_cases hlen : source.length < a + b
    · rw [if_pos (Or.inr hlen)]
      by_cases ha' : source.length < a
      · rw [if_pos (Or.inr ha')]
      · rw [if_neg (by omega), if_pos (Or.inr (by simp; omega))]
        rfl
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by simp; omega)]
      simp only [Option.map_map, List.drop_drop]
      congr 1
      funext x
      simp [List.take_add, List.append_assoc]
  | delete =>
    simp only [edits, meaning]
    by_cases hlen : source.length < a + b
    · rw [if_pos (Or.inr hlen)]
      by_cases ha' : source.length < a
      · rw [if_pos (Or.inr ha')]
      · rw [if_neg (by omega), if_pos (Or.inr (by simp; omega))]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by simp; omega)]
      simp [List.drop_drop]
  | insert =>
    simp only [insertLength] at hlits
    simp only [edits, meaning]
    have hab : (literals.take (a + b)) ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
    have ha' : (literals.take a) ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
    have hb' : ((literals.drop a).take b) ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_take, List.length_drop]; omega)
    rw [if_neg hab, if_neg ha', if_neg hb']
    simp only [Option.map_map, List.drop_drop]
    congr 1
    funext x
    simp [List.take_add, List.append_assoc]

theorem meaning_cons {Byte : Type} (source literals : List Byte) (s : Span) (rest : List Span)
    (hs : s.count ≠ 0) (hrest : ∀ t ∈ rest, t.count ≠ 0)
    (hlits : insertLength (s :: rest) ≤ literals.length) :
    meaning source (edits literals (cons s rest)) = meaning source (edits literals (s :: rest)) := by
  rcases rest with _ | ⟨t, ts⟩
  · rfl
  · rcases s with ⟨k, a⟩
    rcases t with ⟨l, b⟩
    simp only [cons]
    split
    · rename_i hk
      obtain rfl : k = l := hk
      exact merge_meaning source literals k a b ts hs (hrest ⟨k, b⟩ (by simp)) hlits
    · rfl

/-- Edits of a span list depend on the rest only through its own meaning. -/
theorem meaning_head {Byte : Type} (literals : List Byte) (s : Span) (xs ys : List Span)
    (h : ∀ (source literals' : List Byte), insertLength xs ≤ literals'.length →
      meaning source (edits literals' xs) = meaning source (edits literals' ys))
    (hlits : insertLength (s :: xs) ≤ literals.length) (source : List Byte) :
    meaning source (edits literals (s :: xs)) = meaning source (edits literals (s :: ys)) := by
  rcases s with ⟨k, a⟩
  cases k with
  | keep =>
    simp only [edits, meaning]
    split
    · rfl
    · rw [h _ _ (by simpa [insertLength] using hlits)]
  | delete =>
    simp only [edits, meaning]
    split
    · rfl
    · exact h _ _ (by simpa [insertLength] using hlits)
  | insert =>
    simp only [edits, meaning]
    split
    · rfl
    · rw [h _ _ (by simp only [insertLength] at hlits; simp; omega)]

/-- Normalization preserves the byte meaning of a span program for every
    source and every literal stream that covers its insert spans. -/
theorem normalize_meaning {Byte : Type} {spans ns : List Span} (h : normalize spans = some ns)
    (source literals : List Byte) (hlits : insertLength spans ≤ literals.length) :
    meaning source (edits literals ns) = meaning source (edits literals spans) := by
  induction spans generalizing ns source literals with
  | nil => simp [normalize] at h; subst h; rfl
  | cons s rest ih =>
    simp only [normalize] at h
    split at h
    · simp at h
    · rename_i hs
      obtain ⟨ns', h', rfl⟩ := Option.map_eq_some_iff.mp h
      have hns' : ∀ t ∈ ns', t.count ≠ 0 := (normalize_canonical h').counts
      rw [meaning_cons source literals s ns' hs hns'
        (by have := normalize_insertLength h'; rcases s with ⟨k, a⟩; cases k <;>
              simp only [insertLength] at hlits ⊢ <;> omega)]
      exact meaning_head literals s ns' rest
        (fun source' literals' hl => ih h' source' literals'
          (by rw [← normalize_insertLength h']; exact hl))
        (by have := normalize_insertLength h'; rcases s with ⟨k, a⟩; cases k <;>
              simp only [insertLength] at hlits ⊢ <;> omega) source

theorem cost_cons {Byte : Type} (literals : List Byte) (s : Span) (rest : List Span) :
    cost (edits literals (cons s rest)) = cost (edits literals (s :: rest)) := by
  rcases rest with _ | ⟨t, ts⟩
  · rfl
  · rcases s with ⟨k, a⟩
    rcases t with ⟨l, b⟩
    simp only [cons]
    split
    · rename_i hk
      obtain rfl : k = l := hk
      cases k <;> simp [edits, cost, editCost, List.drop_drop] <;> omega
    · rfl

theorem cost_head {Byte : Type} (literals : List Byte) (s : Span) (xs ys : List Span)
    (h : ∀ literals' : List Byte, cost (edits literals' xs) = cost (edits literals' ys)) :
    cost (edits literals (s :: xs)) = cost (edits literals (s :: ys)) := by
  rcases s with ⟨k, a⟩
  cases k <;> simp [edits, cost] at h ⊢ <;> rw [h]

/-- Normalization preserves edit cost for every literal stream. -/
theorem normalize_cost {Byte : Type} {spans ns : List Span} (h : normalize spans = some ns)
    (literals : List Byte) : cost (edits literals ns) = cost (edits literals spans) := by
  induction spans generalizing ns literals with
  | nil => simp [normalize] at h; subst h; rfl
  | cons s rest ih =>
    simp only [normalize] at h
    split at h
    · simp at h
    · obtain ⟨ns', h', rfl⟩ := Option.map_eq_some_iff.mp h
      rw [cost_cons]
      exact cost_head literals s ns' rest (fun literals' => ih h' literals')

theorem meaning_counts {Byte : Type} (spans : List Span) :
    ∀ (source literals target : List Byte),
      meaning source (edits literals spans) = some target → ∀ s ∈ spans, s.count ≠ 0 := by
  induction spans with
  | nil => simp
  | cons u rest ih =>
    intro source literals target ht s hs
    rcases u with ⟨k, a⟩
    simp only [List.mem_cons] at hs
    cases k with
    | keep =>
      simp only [edits, meaning] at ht
      split at ht
      · simp at ht
      · rcases hs with rfl | hs
        · simp_all
        · obtain ⟨t, ht', -⟩ := Option.map_eq_some_iff.mp ht
          exact ih _ _ _ ht' s hs
    | delete =>
      simp only [edits, meaning] at ht
      split at ht
      · simp at ht
      · rcases hs with rfl | hs
        · simp_all
        · exact ih _ _ _ ht s hs
    | insert =>
      simp only [edits, meaning] at ht
      split at ht
      · simp at ht
      · rename_i hne
        rcases hs with rfl | hs
        · exact fun hz => hne (by simp only at hz; simp [hz])
        · obtain ⟨t, ht', -⟩ := Option.map_eq_some_iff.mp ht
          exact ih _ _ _ ht' s hs

/-- Every program with a byte meaning normalizes, for any literal stream;
    rejection only removes programs that are already invalid. -/
theorem normalize_of_valid {Byte : Type} {source literals : List Byte} {spans : List Span}
    (valid : Valid source (edits literals spans)) : ∃ ns, normalize spans = some ns := by
  cases h : normalize spans with
  | some ns => exact ⟨ns, rfl⟩
  | none =>
    obtain ⟨s, hs, hz⟩ := (normalize_eq_none spans).mp h
    obtain ⟨target, ht⟩ := valid
    exact absurd hz (meaning_counts spans source literals target ht s hs)

/-! Bounded normalization, the contract of the Rust implementation. -/

theorem prepend_ok {limit : Nat} {s : Span} {rest ns : List Span}
    (h : prepend limit s rest = .ok ns) : s.count ≠ 0 ∧ ns = cons s rest := by
  unfold prepend at h
  split at h
  · simp at h
  · rename_i hs
    refine ⟨hs, ?_⟩
    rcases rest with _ | ⟨t, ts⟩
    · simp at h; subst h; rfl
    · simp only at h
      split at h
      · rename_i hk
        split at h
        · simp at h
        · simp only [Except.ok.injEq] at h
          subst h
          simp [cons, hk]
      · rename_i hk
        simp only [Except.ok.injEq] at h
        subst h
        simp [cons, hk]

theorem normalizeBounded_sound {limit : Nat} {spans ns : List Span}
    (h : normalizeBounded limit spans = .ok ns) : normalize spans = some ns := by
  induction spans generalizing ns with
  | nil => simp [normalizeBounded] at h; subst h; rfl
  | cons s rest ih =>
    simp only [normalizeBounded] at h
    cases hr : normalizeBounded limit rest with
    | error e => simp [hr, Except.bind] at h
    | ok ns' =>
      simp only [hr, Except.bind] at h
      obtain ⟨hs, rfl⟩ := prepend_ok h
      simp [normalize, hs, ih hr]

/-- If every canonical span fits, bounded normalization cannot overflow. -/
theorem normalizeBounded_success {limit : Nat} {spans ns : List Span}
    (h : normalize spans = some ns) (fits : ∀ t ∈ ns, t.count ≤ limit) :
    normalizeBounded limit spans = .ok ns := by
  induction spans generalizing ns with
  | nil => simp [normalize] at h; subst h; rfl
  | cons s rest ih =>
    simp only [normalize] at h
    split at h
    · simp at h
    · rename_i hs
      obtain ⟨ns', h', rfl⟩ := Option.map_eq_some_iff.mp h
      rcases ns' with _ | ⟨t, ts⟩
      · simp [normalizeBounded, ih h' (by simp), Except.bind, prepend, hs, cons]
      · by_cases hk : s.kind = t.kind
        · simp only [cons, hk, if_true] at fits
          have hmerged := fits _ List.mem_cons_self
          simp only at hmerged
          have hrest : normalizeBounded limit rest = .ok (t :: ts) := ih h' (by
            intro u hu
            simp only [List.mem_cons] at hu
            rcases hu with rfl | hu
            · omega
            · exact fits u (List.mem_cons_of_mem _ hu))
          simp [normalizeBounded, hrest, Except.bind, prepend, hs, hk, cons]
          omega
        · simp only [cons, hk, if_false] at fits
          have hrest : normalizeBounded limit rest = .ok (t :: ts) :=
            ih h' (fun u hu => fits u (List.mem_cons_of_mem _ hu))
          simp [normalizeBounded, hrest, Except.bind, prepend, hs, hk, cons]

theorem normalizeBounded_zeroLength {limit : Nat} {spans : List Span}
    (h : normalizeBounded limit spans = .error .zeroLength) : ∃ s ∈ spans, s.count = 0 := by
  induction spans with
  | nil => simp [normalizeBounded] at h
  | cons s rest ih =>
    simp only [normalizeBounded] at h
    cases hr : normalizeBounded limit rest with
    | error e =>
      simp only [hr, Except.bind] at h
      obtain ⟨u, hu, hz⟩ := ih (by rw [hr, h])
      exact ⟨u, List.mem_cons_of_mem _ hu, hz⟩
    | ok ns' =>
      simp only [hr, Except.bind, prepend] at h
      split at h
      · exact ⟨s, by simp, by assumption⟩
      · rcases ns' with _ | ⟨t, ts⟩ <;> simp only at h
        · simp at h
        · split at h <;> (try split at h) <;> simp at h

theorem normalizeBounded_ok_le {limit : Nat} {spans ns : List Span}
    (hin : ∀ s ∈ spans, s.count ≤ limit) (h : normalizeBounded limit spans = .ok ns) :
    ∀ t ∈ ns, t.count ≤ limit := by
  induction spans generalizing ns with
  | nil => simp [normalizeBounded] at h; subst h; simp
  | cons s rest ih =>
    simp only [normalizeBounded] at h
    cases hr : normalizeBounded limit rest with
    | error e => simp [hr, Except.bind] at h
    | ok ns' =>
      simp only [hr, Except.bind] at h
      have ih' := ih (fun u hu => hin u (List.mem_cons_of_mem _ hu)) hr
      have hs := hin s List.mem_cons_self
      unfold prepend at h
      split at h
      · simp at h
      · rcases ns' with _ | ⟨t, ts⟩
        · simp at h; subst h; simpa using hs
        · simp only at h
          split at h
          · split at h
            · simp at h
            · simp only [Except.ok.injEq] at h; subst h
              intro u hu; simp only [List.mem_cons] at hu
              rcases hu with rfl | hu
              · simp only; omega
              · exact ih' u (List.mem_cons_of_mem _ hu)
          · simp only [Except.ok.injEq] at h; subst h
            intro u hu; simp only [List.mem_cons] at hu
            rcases hu with rfl | hu
            · exact hs
            · exact ih' u (by simpa using hu)

/-- Declarative overflow rejection: without empty spans, a canonical span
    longer than the limit yields `lengthOverflow`. -/
theorem normalizeBounded_overflow {limit : Nat} {spans ns : List Span}
    (hin : ∀ s ∈ spans, s.count ≤ limit) (h : normalize spans = some ns)
    (big : ∃ t ∈ ns, limit < t.count) :
    normalizeBounded limit spans = .error .lengthOverflow := by
  cases hb : normalizeBounded limit spans with
  | ok ms =>
    have := normalizeBounded_sound hb
    rw [h] at this; cases this
    obtain ⟨t, ht, hlt⟩ := big
    exact absurd (normalizeBounded_ok_le hin hb t ht) (by omega)
  | error e =>
    cases e with
    | zeroLength =>
      obtain ⟨s, hs, hz⟩ := normalizeBounded_zeroLength hb
      have := (normalize_eq_none spans).mpr ⟨s, hs, hz⟩
      rw [h] at this; cases this
    | lengthOverflow => rfl

/-- Finishes bounded normalization of `pending` in front of an intermediate result. -/
def normalizeFrom (limit : Nat) (pending : List Span)
    (result : Except NormalizeError (List Span)) : Except NormalizeError (List Span) :=
  pending.foldr (fun s r => r.bind (prepend limit s)) result

theorem normalizeFrom_nil (limit : Nat) (result : Except NormalizeError (List Span)) :
    normalizeFrom limit [] result = result := rfl

theorem normalizeFrom_error (limit : Nat) (pending : List Span) (e : NormalizeError) :
    normalizeFrom limit pending (.error e) = .error e := by
  induction pending with
  | nil => rfl
  | cons s rest ih => simp [normalizeFrom] at ih ⊢; rw [ih]; rfl

theorem normalizeFrom_concat (limit : Nat) (pending : List Span) (s : Span) (acc : List Span) :
    normalizeFrom limit (pending ++ [s]) (.ok acc) = normalizeFrom limit pending (prepend limit s acc) := by
  simp [normalizeFrom, List.foldr_append]
  rfl

theorem normalizeFrom_eq (limit : Nat) (spans : List Span) :
    normalizeFrom limit spans (.ok []) = normalizeBounded limit spans := by
  induction spans with
  | nil => rfl
  | cons s rest ih => simp only [normalizeFrom, List.foldr_cons] at ih ⊢; rw [ih]; rfl

end VerifiedDiff.Spec
