import VerifiedDiff.Spec.Encoding
import VerifiedDiff.Proofs.Plan

namespace VerifiedDiff.Spec.Encoding

theorem payloadSize_cons (s : Span) (rest : List Span) :
    Plan.payloadSize (s :: rest) = 9 + (if s.kind = .insert then s.count else 0) +
      Plan.payloadSize rest := by
  obtain ⟨k, n⟩ := s
  cases k <;> simp [Plan.payloadSize, insertLength] <;> omega

theorem storage_ok_iff (max : Nat) (limits : Vdp1.Limits) (source target : Nat)
    (spans : List Span) (sizes : Storage) :
    storage max limits source target spans = .ok sizes ↔
      source ≤ limits.source ∧ target ≤ limits.target ∧ spans.length ≤ limits.operations ∧
      144 + Plan.payloadSize spans ≤ max ∧ Plan.payloadSize spans ≤ limits.payload ∧
      sizes = ⟨Plan.payloadSize spans, 144 + Plan.payloadSize spans⟩ := by
  simp only [storage]
  split_ifs <;> simp_all [Nat.not_lt, eq_comm] <;> omega

theorem preflight_ok_iff (max : Nat) (limits : Vdp1.Limits) (source target : Nat)
    (spans : List Span) (capacity : Nat) (sizes : Storage) :
    preflight max limits source target spans capacity = .ok sizes ↔
      storage max limits source target spans = .ok sizes ∧ sizes.total ≤ capacity := by
  unfold preflight
  cases h : storage max limits source target spans <;> simp only [Except.bind]
  · simp
  · rename_i s
    split
    · simp only [Except.ok.injEq]
      constructor
      · intro he; cases he
      · rintro ⟨rfl, hc⟩; omega
    · simp only [Except.ok.injEq]
      constructor
      · intro h
        subst sizes
        exact ⟨rfl, by omega⟩
      · exact And.left

/-- The independent document representation needs exactly the admitted storage.
    This is a length theorem, not a Rust encoder correspondence claim. -/
theorem lower_encode_length (digest : List Nat → List Nat) (hd : Plan.DigestShape digest)
    {a b : List Nat} {spans : List Span} (hv : Plan.Valid a b spans) :
    (Plan.lower digest a b spans).encode.length = 144 + Plan.payloadSize spans := by
  have hh : (Plan.lower digest a b spans).header.encode.length = 144 :=
    Vdp1.Header.encode_length _ (hd a).1 (hd b).1 (hd _).1
  have hp := Plan.lower_payload_length digest hv
  simp only [Vdp1.Document.encode, List.length_append, hh]
  exact congrArg (144 + ·) hp

theorem targetCount_cons (s : Span) (rest : List Span) :
    Vdp1.targetCount (s :: rest) = advance s + Vdp1.targetCount rest := by
  obtain ⟨k, n⟩ := s
  cases k <;> simp [Vdp1.targetCount, advance]

theorem chunk_length (target : List Nat) (s : Span) (h : advance s ≤ target.length) :
    (chunk target s).length = 9 + (if s.kind = .insert then s.count else 0) := by
  obtain ⟨k, n⟩ := s
  cases k <;> simp_all [chunk, advance, Vdp1.u64_length] <;> omega

/-- Direct target traversal is exactly the existing literal-stream encoding. -/
theorem payloadFrom_eq (target : List Nat) (spans : List Span)
    (h : Vdp1.targetCount spans ≤ target.length) :
    payloadFrom target spans = Vdp1.payload (Plan.literals target spans) spans := by
  induction spans generalizing target with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨k, n⟩ := s
    cases k with
    | keep =>
      simp only [Vdp1.targetCount] at h
      have hr : Vdp1.targetCount rest ≤ (target.drop n).length := by simp; omega
      simp [payloadFrom, chunk, advance, Plan.literals, Vdp1.payload, ih _ hr]
    | delete => simp [payloadFrom, chunk, advance, Plan.literals, Vdp1.payload, ih _ h]
    | insert =>
      simp only [Vdp1.targetCount] at h
      have hr : Vdp1.targetCount rest ≤ (target.drop n).length := by simp; omega
      have hn : (target.take n).length = n := List.length_take_of_le (by omega)
      simp [payloadFrom, chunk, advance, Plan.literals, Vdp1.payload, hn, ih _ hr,
        List.append_assoc]

theorem payloadFrom_length (target : List Nat) (spans : List Span)
    (h : Vdp1.targetCount spans ≤ target.length) :
    (payloadFrom target spans).length = Plan.payloadSize spans := by
  rw [payloadFrom_eq target spans h]
  exact Plan.payload_length _ _ (Nat.le_of_eq (Plan.literals_length target spans h).symm)

theorem staged_length (target : List Nat) (spans : List Span)
    (h : Vdp1.targetCount spans ≤ target.length) :
    (staged target spans).length = 144 + Plan.payloadSize spans := by
  rw [staged, List.length_append, List.length_replicate, ← payloadFrom_eq target spans h,
    payloadFrom_length target spans h]

theorem staged_invalid_magic (target : List Nat) (spans : List Span) :
    (staged target spans).head? = some 0 ∧ Vdp1.fixed.head? = some 86 := by
  simp [staged, Vdp1.fixed, List.replicate_succ]

end VerifiedDiff.Spec.Encoding
