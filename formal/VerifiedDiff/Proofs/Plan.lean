import VerifiedDiff.Spec.Plan
import VerifiedDiff.Proofs.Diff
import VerifiedDiff.Proofs.Vdp1

namespace VerifiedDiff.Spec.Plan

variable {α : Type}

/-- The preceding span, when present, has a different kind. -/
def Boundary (previous : Option Kind) : List Span → Prop
  | [] => True
  | s :: _ => previous ≠ some s.kind

theorem canonical_cons_iff (s : Span) (rest : List Span) :
    Canonical (s :: rest) ↔
      s.count ≠ 0 ∧ Canonical rest ∧ Boundary (some s.kind) rest := by
  cases rest with
  | nil => simp [Canonical, Boundary]
  | cons t rest => simp [Canonical, Boundary, and_comm]

/-- Exact acceptance, including the preceding-kind state of a streaming scan. -/
theorem checkFrom_ok_iff [DecidableEq α] (previous : Option Kind) (a b : List α)
    (spans : List Span) :
    checkFrom previous a b spans = .ok () ↔
      Reads a b spans ∧ Canonical spans ∧ Boundary previous spans := by
  induction spans generalizing previous a b with
  | nil =>
    simp only [checkFrom, Reads, Canonical, Boundary]
    split <;> simp_all
  | cons s rest ih =>
    obtain ⟨k, n⟩ := s
    cases k <;> simp only [checkFrom, Reads, canonical_cons_iff, Boundary]
    all_goals
      split_ifs <;> simp_all [Nat.not_lt, Boundary, and_assoc, and_left_comm, and_comm] <;> omega

/-- The checker succeeds exactly on strict, canonical input-bound plans. -/
theorem check_ok_iff [DecidableEq α] (a b : List α) (spans : List Span) :
    check a b spans = .ok () ↔ Valid a b spans := by
  rw [check, checkFrom_ok_iff]
  cases spans <;> simp [Valid, Boundary, and_comm]

/-- Strict reading implies exact coverage and reconstruction. -/
theorem Reads.sound {a b : List α} {spans : List Span} (h : Reads a b spans) :
    Vdp1.sourceCount spans = a.length ∧ Vdp1.targetCount spans = b.length ∧
      meaning a (planEdits b spans) = some b := by
  induction spans generalizing a b with
  | nil => obtain ⟨rfl, rfl⟩ := h; simp [Vdp1.sourceCount, Vdp1.targetCount, planEdits, meaning]
  | cons s rest ih =>
    obtain ⟨k, n⟩ := s
    cases k with
    | keep =>
      obtain ⟨hn, ha, hb, heq, hr⟩ := h
      obtain ⟨hs, ht, hm⟩ := ih hr
      refine ⟨?_, ?_, ?_⟩
      · simp only [Vdp1.sourceCount, List.length_drop] at *; omega
      · simp only [Vdp1.targetCount, List.length_drop] at *; omega
      · simp [planEdits, meaning, hn, Nat.not_lt.mpr ha, hm, heq]
    | delete =>
      obtain ⟨hn, ha, hr⟩ := h
      obtain ⟨hs, ht, hm⟩ := ih hr
      refine ⟨?_, ht, ?_⟩
      · simp only [Vdp1.sourceCount, List.length_drop] at *; omega
      · simp [planEdits, meaning, hn, Nat.not_lt.mpr ha, hm]
    | insert =>
      obtain ⟨hn, hb, hr⟩ := h
      obtain ⟨hs, ht, hm⟩ := ih hr
      have hne : b.take n ≠ [] := by
        intro he; have := congrArg List.length he
        simp only [List.length_take, List.length_nil] at this; omega
      refine ⟨hs, ?_, ?_⟩
      · simp only [Vdp1.targetCount, List.length_drop] at *; omega
      · simp [planEdits, meaning, hne, hm]

/-- Coverage prevents the permissive `planEdits` reading from truncating an
    INSERT. Reconstruction then forces equality of every kept range. -/
theorem reads_of_coverage_meaning {a b : List α} {spans : List Span}
    (hs : Vdp1.sourceCount spans = a.length)
    (ht : Vdp1.targetCount spans = b.length)
    (hm : meaning a (planEdits b spans) = some b) : Reads a b spans := by
  induction spans generalizing a b with
  | nil =>
    simp only [Vdp1.sourceCount, Vdp1.targetCount] at hs ht
    simpa [Reads] using And.intro hs.symm ht.symm
  | cons s rest ih =>
    obtain ⟨k, n⟩ := s
    cases k with
    | keep =>
      have ha : n ≤ a.length := by simp only [Vdp1.sourceCount] at hs; omega
      have hb : n ≤ b.length := by simp only [Vdp1.targetCount] at ht; omega
      simp only [planEdits, meaning] at hm
      split at hm
      · simp at hm
      · rename_i hn
        obtain ⟨r, hr, heq⟩ := Option.map_eq_some_iff.mp hm
        have hl : (a.take n).length = n := List.length_take_of_le ha
        have hk : a.take n = b.take n := by
          rw [← heq, List.take_append, hl, Nat.sub_self]
          simp [List.take_take]
        have hd : b.drop n = r := by rw [← heq, List.drop_append, hl]; simp
        refine ⟨by omega, ha, hb, hk, ih ?_ ?_ ?_⟩
        · simp only [Vdp1.sourceCount, List.length_drop] at *; omega
        · simp only [Vdp1.targetCount, List.length_drop] at *; omega
        · simpa [hd] using hr
    | delete =>
      have ha : n ≤ a.length := by simp only [Vdp1.sourceCount] at hs; omega
      simp only [planEdits, meaning] at hm
      split at hm
      · simp at hm
      · rename_i hn
        refine ⟨by omega, ha, ih ?_ ht hm⟩
        simp only [Vdp1.sourceCount, List.length_drop] at *; omega
    | insert =>
      have hb : n ≤ b.length := by simp only [Vdp1.targetCount] at ht; omega
      simp only [planEdits, meaning] at hm
      split at hm
      · simp at hm
      · rename_i hne
        obtain ⟨r, hr, heq⟩ := Option.map_eq_some_iff.mp hm
        have hn : n ≠ 0 := by intro hn; simp [hn] at hne
        have hd : b.drop n = r := by
          rw [← heq, List.drop_append, List.length_take_of_le hb]; simp
        refine ⟨hn, hb, ih hs ?_ ?_⟩
        · simp only [Vdp1.targetCount, List.length_drop] at *; omega
        · simpa [hd] using hr

theorem sourceCount_expand (spans : List Span) :
    Vdp1.sourceCount spans = (expand spans).count .keep + (expand spans).count .delete := by
  induction spans with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨k, n⟩ := s
    cases k <;> simp [Vdp1.sourceCount, expand, List.count_append, List.count_replicate, ih] <;> omega

theorem targetCount_expand (spans : List Span) :
    Vdp1.targetCount spans = (expand spans).count .keep + (expand spans).count .insert := by
  induction spans with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨k, n⟩ := s
    cases k <;> simp [Vdp1.targetCount, expand, List.count_append, List.count_replicate, ih] <;> omega

/-- Closes the strict-reading obligation left by M1c. -/
theorem diff_valid [DecidableEq α] (a b : List α) : Valid a b (diff a b) := by
  obtain ⟨hs, ht⟩ := diff_covers a b
  rw [← sourceCount_expand] at hs
  rw [← targetCount_expand] at ht
  exact ⟨diff_canonical a b, reads_of_coverage_meaning hs ht (diff_meaning a b)⟩

theorem check_diff [DecidableEq α] (a b : List α) : check a b (diff a b) = .ok () :=
  (check_ok_iff a b _).mpr (diff_valid a b)

/-- The literal pool has exactly the size advertised by INSERT spans. -/
theorem literals_length (b : List α) (spans : List Span)
    (h : Vdp1.targetCount spans ≤ b.length) :
    (literals b spans).length = insertLength spans := by
  induction spans generalizing b with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨k, n⟩ := s
    cases k with
    | keep =>
      simp only [Vdp1.targetCount] at h
      have hr : Vdp1.targetCount rest ≤ (b.drop n).length := by simp; omega
      exact ih _ hr
    | delete => exact ih _ h
    | insert =>
      simp only [Vdp1.targetCount] at h
      have hr : Vdp1.targetCount rest ≤ (b.drop n).length := by simp; omega
      simp only [literals, List.length_append, List.length_take, insertLength, ih _ hr]
      omega

/-- Lowering keeps the entire semantic script, including literal bytes. -/
theorem edits_literals (b : List α) (spans : List Span)
    (h : Vdp1.targetCount spans ≤ b.length) :
    edits (literals b spans) spans = planEdits b spans := by
  induction spans generalizing b with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨k, n⟩ := s
    cases k with
    | keep =>
      simp only [Vdp1.targetCount] at h
      have hr : Vdp1.targetCount rest ≤ (b.drop n).length := by simp; omega
      simp only [literals, edits, planEdits, ih _ hr]
    | delete => simp only [literals, edits, planEdits, ih _ h]
    | insert =>
      simp only [Vdp1.targetCount] at h
      have hr : Vdp1.targetCount rest ≤ (b.drop n).length := by simp; omega
      have hn : (b.take n).length = n := List.length_take_of_le (by omega)
      simp [literals, edits, planEdits, hn, ih _ hr]

theorem literals_mem {b : List α} {spans : List Span} {x : α}
    (h : x ∈ literals b spans) : x ∈ b := by
  induction spans generalizing b with
  | nil => simp [literals] at h
  | cons s rest ih =>
    obtain ⟨k, n⟩ := s
    cases k with
    | keep => exact List.mem_of_mem_drop (ih h)
    | delete => exact ih h
    | insert =>
      simp only [literals, List.mem_append] at h
      rcases h with h | h
      · exact List.mem_of_mem_take h
      · exact List.mem_of_mem_drop (ih h)

theorem payload_length (lits : List Nat) (spans : List Span)
    (h : insertLength spans ≤ lits.length) :
    (Vdp1.payload lits spans).length = payloadSize spans := by
  induction spans generalizing lits with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨k, n⟩ := s
    cases k with
    | keep =>
      have hr := ih lits h
      simp only [Vdp1.payload, List.length_cons, List.length_append, Vdp1.u64_length,
        payloadSize, List.length_cons, insertLength] at hr ⊢
      omega
    | delete =>
      have hr := ih lits h
      simp only [Vdp1.payload, List.length_cons, List.length_append, Vdp1.u64_length,
        payloadSize, List.length_cons, insertLength] at hr ⊢
      omega
    | insert =>
      simp only [insertLength] at h
      have hr : insertLength rest ≤ (lits.drop n).length := by simp; omega
      have he := ih (lits.drop n) hr
      simp only [Vdp1.payload, List.length_cons, List.length_append, Vdp1.u64_length,
        List.length_take, payloadSize, List.length_cons, insertLength] at he ⊢
      omega

/-- P-08 at specification level: a strictly valid plan lowers to a
    self-contained patch that reconstructs exactly the target. -/
theorem lower_meaning (digest : List Nat → List Nat) {a b : List Nat} {spans : List Span}
    (h : Valid a b spans) :
    meaning a (edits (lower digest a b spans).literals (lower digest a b spans).spans) = some b := by
  obtain ⟨_, ht, hm⟩ := h.2.sound
  simpa only [lower, edits_literals b spans (Nat.le_of_eq ht)] using hm

theorem lower_payload_length (digest : List Nat → List Nat) {a b : List Nat} {spans : List Span}
    (h : Valid a b spans) : (lower digest a b spans).header.payloadLength = payloadSize spans := by
  exact payload_length _ _ (Nat.le_of_eq (literals_length b spans (Nat.le_of_eq h.2.sound.2.1)).symm)

/-- Admission plus a valid plan produces a valid VDP1 document. Digest
    contents remain provider parameters, with only their byte shape required. -/
theorem lower_valid (digest : List Nat → List Nat) (hd : DigestShape digest)
    {limits : Vdp1.Limits} {a b : List Nat} {spans : List Span}
    (hv : Valid a b spans) (hb : ∀ x ∈ b, x < 256) (ha : Admitted limits a b spans) :
    Vdp1.Valid limits (lower digest a b spans) := by
  obtain ⟨hs, ht, _⟩ := hv.2.sound
  have hl := literals_length b spans (Nat.le_of_eq ht)
  have hp := lower_payload_length digest hv
  change (Vdp1.payload (literals b spans) spans).length = payloadSize spans at hp
  refine ⟨hv.1, hl.symm, ?_, (hd a).1, (hd b).1, (hd _).1, ?_,
    hs.symm, ht.symm, rfl, rfl, ?_⟩
  · intro x hx; exact hb x (literals_mem hx)
  · intro x hx
    simp only [lower, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact (hd a).2 x hx
    · exact (hd b).2 x hx
    · exact (hd _).2 x hx
  · simpa only [Admitted, lower, hp] using ha

/-- Finalized header digests make strict decoding succeed for any provider
    of the required shape; this does not assert that it computes SHA-256. -/
theorem lower_strict_roundtrip (digest : List Nat → List Nat) (hd : DigestShape digest)
    {limits : Vdp1.Limits} {a b : List Nat} {spans : List Span}
    (hv : Valid a b spans) (hb : ∀ x ∈ b, x < 256) (ha : Admitted limits a b spans) :
    Vdp1.strictDecode digest limits (lower digest a b spans).encode =
      .ok (lower digest a b spans) := by
  unfold Vdp1.strictDecode
  rw [Vdp1.decode_complete (lower_valid digest hd hv hb ha)]
  simp [lower]

theorem lower_apply (digest : List Nat → List Nat) (hd : DigestShape digest)
    {limits : Vdp1.Limits} {a b : List Nat} {spans : List Span}
    (hv : Valid a b spans) (hb : ∀ x ∈ b, x < 256) (ha : Admitted limits a b spans)
    (buffer : List Nat) (hc : b.length ≤ buffer.length) :
    Vdp1.applyEvents a (0, 0, buffer) (lower digest a b spans).events =
      .ok (a.length, b.length, write buffer 0 b) := by
  obtain ⟨t, ht, _, happly⟩ := Vdp1.apply_document (lower_valid digest hd hv hb ha) a buffer rfl hc
  have heq : t = b := by simpa [lower_meaning digest hv] using ht.symm
  simpa [heq] using happly

/-- Mapping byte representations preserves the strict reading. -/
theorem Reads.map {β : Type} (f : α → β) {a b : List α} {spans : List Span}
    (h : Reads a b spans) : Reads (a.map f) (b.map f) spans := by
  induction spans generalizing a b with
  | nil => obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | cons s rest ih =>
    obtain ⟨k, n⟩ := s
    cases k with
    | keep =>
      obtain ⟨hn, ha, hb, he, hr⟩ := h
      refine ⟨hn, by simpa using ha, by simpa using hb, ?_, ?_⟩
      · simpa only [List.map_take] using congrArg (List.map f) he
      · simpa only [List.map_drop] using ih hr
    | delete =>
      obtain ⟨hn, ha, hr⟩ := h
      exact ⟨hn, by simpa using ha, by simpa only [List.map_drop] using ih hr⟩
    | insert =>
      obtain ⟨hn, hb, hr⟩ := h
      exact ⟨hn, by simpa using hb, by simpa only [List.map_drop] using ih hr⟩

end VerifiedDiff.Spec.Plan
