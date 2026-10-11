import VerifiedDiff.Spec.Vdp1
import VerifiedDiff.Proofs.Normalization
import Mathlib.Data.List.Induction
import VerifiedDiff.Proofs.Apply

namespace VerifiedDiff.Spec.Vdp1

open VerifiedDiff.Spec

/-! Little-endian fields. -/

def digits (k n : Nat) : List Nat := (List.range k).map fun i => n / 256 ^ i % 256

theorem digits_succ (k n : Nat) : digits (k + 1) n = n % 256 :: digits k (n / 256) := by
  simp only [digits, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.pow_zero, Nat.div_one,
    List.cons.injEq, true_and]
  apply List.map_congr_left
  intro i _
  simp [Function.comp, Nat.pow_succ', Nat.div_div_eq_div_mul]

theorem decodeU64_digits (k n : Nat) : decodeU64 (digits k n) = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [digits, decodeU64, Nat.mod_one]
  | succ k ih =>
    rw [digits_succ]
    simp only [decodeU64, List.foldr_cons] at ih ⊢
    rw [ih, Nat.pow_succ', Nat.mod_mul]

theorem digits_decodeU64 (bytes : List Nat) (h : ∀ b ∈ bytes, b < 256) :
    digits bytes.length (decodeU64 bytes) = bytes := by
  induction bytes with
  | nil => rfl
  | cons b rest ih =>
    have hb : b < 256 := h b (by simp)
    rw [List.length_cons, digits_succ]
    simp only [decodeU64, List.foldr_cons] at ih ⊢
    have h1 : (b + 256 * List.foldr (fun b value => b + 256 * value) 0 rest) % 256 = b := by omega
    have h2 : (b + 256 * List.foldr (fun b value => b + 256 * value) 0 rest) / 256 =
        List.foldr (fun b value => b + 256 * value) 0 rest := by omega
    rw [h1, h2, ih (fun x hx => h x (by simp [hx]))]

theorem u64_eq_digits (n : Nat) : u64 n = digits 8 n := rfl

theorem u64_length (n : Nat) : (u64 n).length = 8 := by simp [u64]

theorem u64_lt (n : Nat) : ∀ b ∈ u64 n, b < 256 := by
  intro b hb
  simp only [u64, List.mem_map, List.mem_range] at hb
  obtain ⟨i, -, rfl⟩ := hb
  exact Nat.mod_lt _ (by decide)

theorem decodeU64_u64 {n : Nat} (h : n < 2 ^ 64) : decodeU64 (u64 n) = n := by
  rw [u64_eq_digits, decodeU64_digits]
  exact Nat.mod_eq_of_lt (by rwa [show (256 : Nat) ^ 8 = 2 ^ 64 by decide])

theorem u64_decodeU64 {bytes : List Nat} (hl : bytes.length = 8) (h : ∀ b ∈ bytes, b < 256) :
    u64 (decodeU64 bytes) = bytes := by
  rw [u64_eq_digits, ← hl, digits_decodeU64 bytes h]

theorem decodeU64_lt (bytes : List Nat) (h : ∀ b ∈ bytes, b < 256) :
    decodeU64 bytes < 256 ^ bytes.length := by
  induction bytes with
  | nil => simp [decodeU64]
  | cons b rest ih =>
    have hb : b < 256 := h b (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    simp only [decodeU64, List.foldr_cons, List.length_cons] at this ⊢
    rw [Nat.pow_succ']
    omega

/-! The header. -/

theorem fixed_length : fixed.length = 16 := rfl

theorem u64_drop (n k : Nat) (h : 8 ≤ k) : (u64 n).drop k = [] :=
  List.drop_of_length_le (by simp [u64_length, h])

theorem u64_take (n k : Nat) (h : 8 ≤ k) : (u64 n).take k = u64 n :=
  List.take_of_length_le (by simp [u64_length, h])

theorem Header.encode_length (h : Header) (hs : h.sourceDigest.length = 32)
    (ht : h.targetDigest.length = 32) (hp : h.payloadDigest.length = 32) :
    h.encode.length = 144 := by
  simp [Header.encode, u64_length, fixed_length, hs, ht, hp]

theorem Header.decode_encode (h : Header) (hs : h.sourceDigest.length = 32)
    (ht : h.targetDigest.length = 32) (hp : h.payloadDigest.length = 32)
    (h1 : h.sourceLength < 2 ^ 64) (h2 : h.targetLength < 2 ^ 64)
    (h3 : h.operations < 2 ^ 64) (h4 : h.payloadLength < 2 ^ 64) :
    Header.decode h.encode = h := by
  rcases h with ⟨a, b, c, d, x, y, z⟩
  simp only at hs ht hp h1 h2 h3 h4
  simp only [Header.decode, Header.encode, List.append_assoc, fixed, List.drop_append,
    List.take_append, u64_length, List.length_cons, List.length_nil, hs, ht]
  simp [u64_length, hs, ht, hp, List.take_of_length_le, List.drop_of_length_le,
    decodeU64_u64 h1, decodeU64_u64 h2, decodeU64_u64 h3, decodeU64_u64 h4]

theorem Header.encode_decode (bytes : List Nat) (hl : bytes.length = 144)
    (hf : bytes.take 16 = fixed) (h : ∀ b ∈ bytes, b < 256) :
    (Header.decode bytes).encode = bytes := by
  have piece : ∀ i n, ∀ b ∈ (bytes.drop i).take n, b < 256 := fun i n b hb =>
    h b (List.mem_of_mem_drop (List.mem_of_mem_take hb))
  simp only [Header.encode, Header.decode]
  rw [u64_decodeU64 (by simp [hl]) (piece _ _), u64_decodeU64 (by simp [hl]) (piece _ _),
    u64_decodeU64 (by simp [hl]) (piece _ _), u64_decodeU64 (by simp [hl]) (piece _ _), ← hf]
  simp only [List.append_assoc]
  conv_rhs => rw [← List.take_append_drop 16 bytes]
  congr 1
  conv_rhs => rw [← List.take_append_drop 8 (bytes.drop 16)]
  congr 1
  simp only [List.drop_drop]
  conv_rhs => rw [← List.take_append_drop 8 (bytes.drop 24)]
  congr 1
  simp only [List.drop_drop]
  conv_rhs => rw [← List.take_append_drop 8 (bytes.drop 32)]
  congr 1
  simp only [List.drop_drop]
  conv_rhs => rw [← List.take_append_drop 8 (bytes.drop 40)]
  congr 1
  simp only [List.drop_drop]
  conv_rhs => rw [← List.take_append_drop 32 (bytes.drop 48)]
  congr 1
  simp only [List.drop_drop]
  conv_rhs => rw [← List.take_append_drop 32 (bytes.drop 80)]
  congr 1
  simp only [List.drop_drop]
  rw [List.take_of_length_le (by simp [hl])]

/-! Payload structure. -/

/-- One operation's bytes; ADD carries the next literal bytes. -/
def encodeOp (literals : List Nat) (s : Span) : List Nat :=
  opcode s.kind :: u64 s.count ++ (if s.kind = .insert then literals.take s.count else [])

theorem payload_snoc (literals : List Nat) (spans : List Span) (s : Span)
    (h : insertLength spans ≤ literals.length) :
    payload literals (spans ++ [s]) =
      payload literals spans ++ encodeOp (literals.drop (insertLength spans)) s := by
  induction spans generalizing literals with
  | nil => rcases s with ⟨k, n⟩; cases k <;> simp [payload, encodeOp, insertLength]
  | cons t rest ih =>
    rcases t with ⟨k, n⟩
    cases k with
    | keep => simp only [List.cons_append, payload, insertLength] at h ⊢; rw [ih literals h]; simp
    | delete => simp only [List.cons_append, payload, insertLength] at h ⊢; rw [ih literals h]; simp
    | insert =>
      simp only [List.cons_append, payload, insertLength] at h ⊢
      rw [ih (literals.drop n) (by simp; omega), List.drop_drop]
      simp

theorem payload_append_literals (literals extra : List Nat) (spans : List Span)
    (h : insertLength spans ≤ literals.length) :
    payload (literals ++ extra) spans = payload literals spans := by
  induction spans generalizing literals with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨k, n⟩
    cases k with
    | keep => simp only [payload, insertLength] at h ⊢; rw [ih literals h]
    | delete => simp only [payload, insertLength] at h ⊢; rw [ih literals h]
    | insert =>
      simp only [payload, insertLength] at h ⊢
      rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
        ih (literals.drop n) (by simp; omega)]

theorem sourceCount_snoc (spans : List Span) (s : Span) :
    sourceCount (spans ++ [s]) = sourceCount spans + (if s.kind = .insert then 0 else s.count) := by
  induction spans with
  | nil => rcases s with ⟨k, n⟩; cases k <;> simp [sourceCount]
  | cons t rest ih => rcases t with ⟨k, n⟩; cases k <;> simp [sourceCount, ih] <;> omega

theorem targetCount_snoc (spans : List Span) (s : Span) :
    targetCount (spans ++ [s]) = targetCount spans + (if s.kind = .delete then 0 else s.count) := by
  induction spans with
  | nil => rcases s with ⟨k, n⟩; cases k <;> simp [targetCount]
  | cons t rest ih => rcases t with ⟨k, n⟩; cases k <;> simp [targetCount, ih] <;> omega

theorem insertLength_snoc (spans : List Span) (s : Span) :
    insertLength (spans ++ [s]) = insertLength spans + (if s.kind = .insert then s.count else 0) := by
  induction spans with
  | nil => rcases s with ⟨k, n⟩; cases k <;> simp [insertLength]
  | cons t rest ih => rcases t with ⟨k, n⟩; cases k <;> simp [insertLength, ih, Nat.add_assoc]

/-! Running the decoder over concatenated input. -/

theorem run_append (limits : Limits) (c : Control) (xs ys : List Nat) :
    run limits c (xs ++ ys) =
      match run limits c xs with
      | .error e => .error e
      | .ok (c₁, e₁) =>
          match run limits c₁ ys with
          | .error e => .error e
          | .ok (c₂, e₂) => .ok (c₂, e₁ ++ e₂) := by
  induction xs generalizing c with
  | nil =>
    simp only [List.nil_append, run]
    rcases run limits c ys with _ | ⟨c₂, e₂⟩ <;> rfl
  | cons b xs ih =>
    simp only [List.cons_append, run]
    rcases step limits c b with _ | ⟨c₁, ev⟩
    · rfl
    · simp only
      rw [ih]
      rcases run limits c₁ xs with _ | ⟨c₂, e₂⟩
      · rfl
      · simp only
        rcases run limits c₂ ys with _ | ⟨c₃, e₃⟩ <;> simp

theorem run_snoc (limits : Limits) (c : Control) (xs : List Nat) (b : Nat) :
    run limits c (xs ++ [b]) =
      match run limits c xs with
      | .error e => .error e
      | .ok (c₁, e₁) =>
          match step limits c₁ b with
          | .error e => .error e
          | .ok (c₂, ev) => .ok (c₂, e₁ ++ ev.toList) := by
  rw [run_append]
  rcases run limits c xs with _ | ⟨c₁, e₁⟩
  · rfl
  · simp only [run]
    rcases step limits c₁ b with _ | ⟨c₂, ev⟩ <;> simp

theorem payload_literal_snoc (literals : List Nat) (S0 : List Span) (n b : Nat)
    (h0 : insertLength S0 ≤ literals.length) (h1 : literals.length < insertLength S0 + n) :
    payload (literals ++ [b]) (S0 ++ [⟨.insert, n⟩]) =
      payload literals (S0 ++ [⟨.insert, n⟩]) ++ [b] := by
  rw [payload_snoc _ _ _ (by simp; omega), payload_snoc _ _ _ h0,
    payload_append_literals _ _ _ h0, List.drop_append_of_le_length h0]
  have hlen : (literals.drop (insertLength S0)).length < n := by simp; omega
  simp only [encodeOp, if_true, List.append_assoc, List.cons_append]
  rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by omega)]

theorem Canonical.snoc {S : List Span} {s : Span} (h : Canonical S) (hs : s.count ≠ 0)
    (hk : S.getLast?.map Span.kind ≠ some s.kind) : Canonical (S ++ [s]) := by
  induction S with
  | nil => exact hs
  | cons t rest ih =>
    rcases rest with _ | ⟨u, us⟩
    · exact ⟨h, fun e => hk (by simp [e]), hs⟩
    · refine ⟨h.1, h.2.1, ?_⟩
      exact ih h.2.2 (by simpa using hk)

theorem kindOf?_eq_some {b : Nat} {k : Kind} (h : kindOf? b = some k) : opcode k = b := by
  match b, h with
  | 0, h => simp only [kindOf?, Option.some.injEq] at h; subst h; rfl
  | 1, h => simp only [kindOf?, Option.some.injEq] at h; subst h; rfl
  | 2, h => simp only [kindOf?, Option.some.injEq] at h; subst h; rfl
  | _ + 3, h => simp [kindOf?] at h

theorem spansOf_append (xs ys : List Event) : spansOf (xs ++ ys) = spansOf xs ++ spansOf ys := by
  induction xs with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [spansOf, ih]

theorem literalsOf_append (xs ys : List Event) :
    literalsOf (xs ++ ys) = literalsOf xs ++ literalsOf ys := by
  induction xs with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [literalsOf, ih]

/-! The decoder invariant. -/

/-- Bytes of the operation whose length is still being read. -/
def pending : Phase → List Nat
  | .length k bytes => opcode k :: bytes
  | _ => []

def Phase.reading : Phase → Bool
  | .length _ _ => true
  | _ => false

def PrevInv : Phase → Option Kind → List Span → Prop
  | .length k _, previous, spans => previous = some k ∧ spans.getLast?.map Span.kind ≠ some k
  | _, previous, spans => previous = spans.getLast?.map Span.kind

def PartialInv : Phase → List Nat → List Span → Prop
  | .opcode, literals, spans => insertLength spans = literals.length
  | .length _ bytes, literals, spans =>
      bytes.length < 8 ∧ (∀ b ∈ bytes, b < 256) ∧ insertLength spans = literals.length
  | .literal r, literals, spans =>
      1 ≤ r ∧ ∃ S0 n, spans = S0 ++ [⟨.insert, n⟩] ∧ insertLength S0 ≤ literals.length ∧
        literals.length + r = insertLength S0 + n

/-- After the header, the payload read so far encodes the decoded spans and
    literals, followed by the operation still being read. -/
structure PInv (c : Control) (consumed : List Nat) (spans : List Span) (literals : List Nat) :
    Prop where
  bytes : consumed = payload literals spans ++ pending c.phase
  payload : c.payload = consumed.length
  payload_le : c.payload ≤ c.header.payloadLength
  operations : c.operations = spans.length + (if c.phase.reading then 1 else 0)
  operations_le : c.operations ≤ c.header.operations
  source : c.source = sourceCount spans
  source_le : c.source ≤ c.header.sourceLength
  target : c.target = targetCount spans
  target_le : c.target ≤ c.header.targetLength
  canonical : Canonical spans
  previous : PrevInv c.phase c.previous spans
  partialOp : PartialInv c.phase literals spans
  literal_bytes : ∀ b ∈ literals, b < 256

theorem payloadStep_header {c c' : Control} {b : Nat} {ev : Option Event}
    (h : payloadStep c b = .ok (c', ev)) : c'.headerBytes = c.headerBytes ∧ c'.header = c.header := by
  unfold payloadStep at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact ⟨rfl, rfl⟩)

theorem payloadStep_inv {c c' : Control} {consumed : List Nat} {S : List Span} {L : List Nat}
    {b : Nat} {ev : Option Event} (inv : PInv c consumed S L) (hb : b < 256)
    (h : payloadStep c b = .ok (c', ev)) :
    PInv c' (consumed ++ [b]) (S ++ spansOf ev.toList) (L ++ literalsOf ev.toList) := by
  obtain ⟨hbytes, hpay, hpay_le, hops, hops_le, hsrc, hsrc_le, htgt, htgt_le, hcanon, hprev,
    hpart, hlits⟩ := inv
  rcases c with ⟨headerBytes, header, phase, previous, operations, source, target, paid⟩
  simp only at hbytes hpay hpay_le hops hops_le hsrc hsrc_le htgt htgt_le hprev hpart
  unfold payloadStep at h
  dsimp only at h
  split at h
  · simp at h
  rename_i hroom
  cases phase with
  | opcode =>
    simp only at h
    split at h
    · simp at h
    rename_i hcount
    split at h
    · simp at h
    rename_i k hk
    split at h
    · simp at h
    rename_i hk'
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨hc, hev⟩ := h
    subst hc hev
    simp only [PrevInv, PartialInv, Phase.reading] at hprev hpart hops
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp_all [pending, Phase.reading, PrevInv, PartialInv, kindOf?_eq_some hk, spansOf, literalsOf]
    all_goals omega
  | length k bytes =>
    simp only [PrevInv, PartialInv, Phase.reading] at hprev hpart hops
    obtain ⟨hlen, hbytes_lt, hins⟩ := hpart
    simp only at h
    split at h
    · rename_i hshort
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hc, hev⟩ := h
      subst hc hev
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp_all [pending, Phase.reading, PrevInv, PartialInv, spansOf, literalsOf]
      all_goals first
        | omega
        | (intro x hx; rcases hx with hx | rfl
           · exact hbytes_lt x hx
           · exact hb)
    · rename_i hfull
      have h8 : (bytes ++ [b]).length = 8 := by simp at hfull ⊢; omega
      have hall : ∀ x ∈ bytes ++ [b], x < 256 := by
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hbytes_lt x hx
        · exact hb
      have henc : u64 (decodeU64 (bytes ++ [b])) = bytes ++ [b] := u64_decodeU64 h8 hall
      split at h
      · simp at h
      rename_i hzero
      split at h
      · simp at h
      rename_i hsrcok
      split at h
      · simp at h
      rename_i htgtok
      split at h
      · simp at h
      rename_i hpayok
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hc, hev⟩ := h
      subst hc hev
      have hsnoc : payload L (S ++ [⟨k, decodeU64 (bytes ++ [b])⟩]) =
          payload L S ++ opcode k :: (bytes ++ [b]) := by
        rw [payload_snoc _ _ _ (by omega), hins, List.drop_length]
        simp [encodeOp, henc]
      cases k with
      | keep =>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp_all [pending, Phase.reading, PrevInv, PartialInv, spansOf, literalsOf,
            sourceCount_snoc, targetCount_snoc, insertLength_snoc]
        all_goals first | omega | exact Canonical.snoc hcanon hzero (by simpa using hprev.2)
      | delete =>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp_all [pending, Phase.reading, PrevInv, PartialInv, spansOf, literalsOf,
            sourceCount_snoc, targetCount_snoc, insertLength_snoc]
        all_goals first | omega | exact Canonical.snoc hcanon hzero (by simpa using hprev.2)
      | insert =>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp_all [pending, Phase.reading, PrevInv, PartialInv, spansOf, literalsOf,
            sourceCount_snoc, targetCount_snoc]
        all_goals first
          | omega
          | exact Canonical.snoc hcanon hzero (by simpa using hprev.2)
  | literal r =>
    simp only [PrevInv, PartialInv, Phase.reading] at hprev hpart hops
    obtain ⟨hr, S0, n, rfl, h0, h1⟩ := hpart
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨hc, hev⟩ := h
    subst hc hev
    have hlit := payload_literal_snoc L S0 n b h0 (by omega)
    by_cases hr1 : r = 1
    · subst hr1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp_all [pending, Phase.reading, PrevInv, PartialInv, spansOf, literalsOf, insertLength_snoc]
      all_goals first | omega | (intro x hx; rcases hx with hx | rfl <;> simp_all)
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp_all [pending, Phase.reading, PrevInv, PartialInv, spansOf, literalsOf]
      all_goals first
        | omega
        | (intro x hx; rcases hx with hx | rfl <;> simp_all)

/-- The whole-input invariant: inside the header only bytes are kept; after it,
    `PInv` holds for the payload read so far. -/
def Inv (limits : Limits) (bytes : List Nat) (c : Control) (events : List Event) : Prop :=
  if bytes.length < 144 then
    c = { Control.initial with headerBytes := bytes } ∧ events = [] ∧
      bytes.take 16 = fixed.take bytes.length
  else
    c.headerBytes = bytes.take 144 ∧ (bytes.take 144).take 16 = fixed ∧
      c.header = Header.decode (bytes.take 144) ∧ withinLimits limits c.header = true ∧
      PInv c (bytes.drop 144) (spansOf events) (literalsOf events)

theorem fixed_take_succ {bytes : List Nat} {b : Nat} (hp : bytes.length < 144)
    (hprefix : bytes.take 16 = fixed.take bytes.length)
    (hb : ¬(bytes.length < 16 ∧ b ≠ fixed.getD bytes.length 0)) :
    (bytes ++ [b]).take 16 = fixed.take (bytes.length + 1) := by
  by_cases h16 : bytes.length < 16
  · have hb' : b = fixed.getD bytes.length 0 := by omega
    rw [List.take_of_length_le (by simp; omega)]
    rw [List.take_of_length_le (by omega)] at hprefix
    obtain ⟨p, hp⟩ : ∃ p, bytes.length = p := ⟨_, rfl⟩
    rw [hp] at hprefix hb' h16 ⊢
    subst hprefix hb'
    have hlt : p < fixed.length := by simp [fixed_length]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt]
    rfl
  · rw [List.take_append_of_le_length (by omega), hprefix,
      List.take_of_length_le (by simp [fixed_length]; omega),
      List.take_of_length_le (by simp [fixed_length]; omega)]

theorem run_inv (limits : Limits) (bytes : List Nat) (hbytes : ∀ b ∈ bytes, b < 256)
    {c : Control} {events : List Event}
    (h : run limits Control.initial bytes = .ok (c, events)) : Inv limits bytes c events := by
  induction bytes using List.reverseRecOn generalizing c events with
  | nil =>
    simp only [run, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [Inv, Control.initial]
  | append_singleton bytes b ih =>
    rw [run_snoc] at h
    have hb : b < 256 := hbytes b (by simp)
    rcases h1 : run limits Control.initial bytes with _ | ⟨c₁, e₁⟩
    · simp [h1] at h
    rw [h1] at h
    simp only at h
    rcases h2 : step limits c₁ b with _ | ⟨c₂, ev⟩
    · simp [h2] at h
    rw [h2] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have inv := ih (fun x hx => hbytes x (by simp [hx])) h1
    unfold Inv at inv
    split at inv
    · rename_i hshort
      obtain ⟨rfl, rfl, hprefix⟩ := inv
      simp only [step, hshort, if_true, headerStep] at h2
      split at h2
      · simp at h2
      rename_i hfix
      have hnext := fixed_take_succ hshort hprefix hfix
      split at h2
      · rename_i hfull
        split at h2
        · rename_i hadmit
          simp only [Except.ok.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          have h144 : bytes.length + 1 = 144 := by simpa using hfull
          unfold Inv
          rw [if_neg (by simp; omega)]
          refine ⟨by simp [List.take_of_length_le (show (bytes ++ [b]).length ≤ 144 by simp; omega)],
            ?_, by simp [List.take_of_length_le (show (bytes ++ [b]).length ≤ 144 by simp; omega)],
            by simpa [List.take_of_length_le (show (bytes ++ [b]).length ≤ 144 by simp; omega)] using hadmit,
            ?_⟩
          · rw [List.take_of_length_le (show (bytes ++ [b]).length ≤ 144 by simp; omega), hnext, h144]
            rfl
          · rw [List.drop_of_length_le (by simp; omega)]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [Control.initial, pending, payload, spansOf, literalsOf, Phase.reading, sourceCount,
                targetCount, PrevInv, PartialInv, insertLength, Canonical]
        · simp at h2
      · rename_i hnotfull
        simp only [Except.ok.injEq, Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        unfold Inv
        have hlt : (bytes ++ [b]).length < 144 := by simp at hnotfull ⊢; omega
        rw [if_pos hlt]
        exact ⟨rfl, rfl, by simpa using hnext⟩
    · rename_i hlong
      obtain ⟨hhb, hprefix, hheader, hadmit, hp⟩ := inv
      have hlen : c₁.headerBytes.length = 144 := by rw [hhb]; simp; omega
      simp only [step, hlen, Nat.lt_irrefl, if_false] at h2
      obtain ⟨hhb', hheader'⟩ := payloadStep_header h2
      have hp' := payloadStep_inv hp hb h2
      unfold Inv
      rw [if_neg (by simp; omega)]
      rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
        spansOf_append, literalsOf_append, hhb', hheader']
      exact ⟨hhb, hprefix, hheader, hadmit, hp'⟩

theorem header_fields_lt (bytes : List Nat) (h : ∀ b ∈ bytes, b < 256) (i : Nat)
    (hl : i + 8 ≤ bytes.length) : decodeU64 ((bytes.drop i).take 8) < 2 ^ 64 := by
  have := decodeU64_lt ((bytes.drop i).take 8)
    (fun b hb => h b (List.mem_of_mem_drop (List.mem_of_mem_take hb)))
  have hlen : ((bytes.drop i).take 8).length = 8 := by simp; omega
  rw [hlen, show (256 : Nat) ^ 8 = 2 ^ 64 by decide] at this
  exact this

/-- Soundness: every accepted byte string is the encoding of a valid document. -/
theorem decode_sound {limits : Limits} {bytes : List Nat} {d : Document}
    (hbytes : ∀ b ∈ bytes, b < 256) (h : decode limits bytes = .ok d) :
    Valid limits d ∧ d.encode = bytes := by
  unfold decode at h
  rcases hr : run limits Control.initial bytes with _ | ⟨c, events⟩
  · simp [hr] at h
  rw [hr] at h
  simp only at h
  rcases hf : finish c with _ | ⟨⟩
  · simp [hf] at h
  rw [hf] at h
  simp only [Except.ok.injEq] at h
  subst h
  have inv := run_inv limits bytes hbytes hr
  unfold Inv at inv
  split at inv
  · rename_i hshort
    obtain ⟨rfl, -, -⟩ := inv
    simp [finish, hshort] at hf
  rename_i hlong
  obtain ⟨hhb, hprefix, hheader, hadmit, hp⟩ := inv
  obtain ⟨hbytesP, hpay, hpay_le, hops, hops_le, hsrc, hsrc_le, htgt, htgt_le, hcanon, -,
    hpart, hlits⟩ := hp
  unfold finish at hf
  split at hf
  · simp at hf
  rename_i htrunc
  split at hf
  · simp at hf
  rename_i hopsok
  split at hf
  · simp at hf
  rename_i hsrcok
  split at hf
  · simp at hf
  rename_i htgtok
  have hphase : c.phase = .opcode := by
    by_contra hne
    exact htrunc (Or.inr (Or.inl hne))
  rw [hphase] at hbytesP hops hpart
  simp only [pending, List.append_nil, Phase.reading, PartialInv, Bool.false_eq_true, if_false,
    Nat.add_zero] at hbytesP hops hpart
  have hlen144 : (bytes.take 144).length = 144 := by simp; omega
  have hall144 : ∀ b ∈ bytes.take 144, b < 256 := fun b hb => hbytes b (List.mem_of_mem_take hb)
  have henc : c.header.encode = bytes.take 144 := by
    rw [hheader]; exact Header.encode_decode _ hlen144 hprefix hall144
  have hdig : ∀ i, ∀ b ∈ ((bytes.take 144).drop i).take 32, b < 256 := fun i b hb =>
    hall144 b (List.mem_of_mem_drop (List.mem_of_mem_take hb))
  refine ⟨?_, ?_⟩
  · simp only [withinLimits, Bool.and_eq_true, decide_eq_true_eq] at hadmit
    obtain ⟨⟨⟨hl1, hl2⟩, hl3⟩, hl4⟩ := hadmit
    have hpl : (payload (literalsOf events) (spansOf events)).length = c.payload := by
      rw [hpay, hbytesP]
    refine ⟨hcanon, hpart, hlits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hl4⟩
    all_goals dsimp only
    all_goals first
      | omega
      | (rw [hheader]; simp [Header.decode]; omega)
      | (rw [hheader]; simp only [Header.decode]
         intro b hb
         simp only [List.mem_append] at hb
         rcases hb with (hb | hb) | hb <;> exact hdig _ b hb)
      | (rw [hheader]; simp only [Header.decode]; apply header_fields_lt _ hall144; simp; omega)
  · simp only [Document.encode]
    rw [henc, ← hbytesP, List.take_append_drop]

/-! Completeness: the encoding of every valid document is accepted. -/

theorem step_payload {limits : Limits} {c : Control} (b : Nat) (h : c.headerBytes.length = 144) :
    step limits c b = payloadStep c b := by
  simp [step, h]

theorem run_length_prefix (limits : Limits) (bs : List Nat) :
    ∀ (c : Control) (k : Kind) (acc : List Nat), c.headerBytes.length = 144 →
      c.phase = .length k acc → acc.length + bs.length < 8 →
      c.payload + bs.length ≤ c.header.payloadLength →
      run limits c bs =
        .ok ({ c with phase := .length k (acc ++ bs), payload := c.payload + bs.length }, []) := by
  induction bs with
  | nil =>
    rintro ⟨hb, hdr, phase, prev, ops, src, tgt, pay⟩ k acc _ hphase _ _
    simp only at hphase
    subst hphase
    simp [run]
  | cons b rest ih =>
    rintro ⟨hb, hdr, phase, prev, ops, src, tgt, pay⟩ k acc hhb hphase hlen hpay
    simp only at hhb hphase hpay
    subst hphase
    simp only [List.length_cons] at hlen hpay
    have hstep : step limits ⟨hb, hdr, .length k acc, prev, ops, src, tgt, pay⟩ b =
        .ok (⟨hb, hdr, .length k (acc ++ [b]), prev, ops, src, tgt, pay + 1⟩, none) := by
      simp only [step, hhb, Nat.lt_irrefl, if_false, payloadStep]
      rw [if_neg (by omega)]
      simp only [List.length_append, List.length_singleton]
      rw [if_pos (by omega)]
    simp only [run, hstep]
    rw [ih _ k (acc ++ [b]) hhb rfl (by simp; omega) (by simp; omega)]
    simp only [List.append_assoc, List.cons_append, List.nil_append, Option.toList_none]
    rw [show pay + (b :: rest).length = pay + 1 + rest.length by simp; omega]

theorem run_literals (limits : Limits) (lits : List Nat) :
    ∀ (c : Control), c.headerBytes.length = 144 → c.phase = .literal lits.length →
      lits ≠ [] → c.payload + lits.length ≤ c.header.payloadLength →
      run limits c lits = .ok ({ c with phase := .opcode, payload := c.payload + lits.length },
                                 lits.map Event.literal) := by
  induction lits with
  | nil => intro _ _ _ h; exact absurd rfl h
  | cons b rest ih =>
    rintro ⟨hb, hdr, phase, prev, ops, src, tgt, pay⟩ hhb hphase _ hpay
    simp only at hhb hphase hpay
    subst hphase
    simp only [List.length_cons] at hpay
    have hstep : step limits ⟨hb, hdr, .literal (rest.length + 1), prev, ops, src, tgt, pay⟩ b =
        .ok (⟨hb, hdr, if rest.length + 1 = 1 then .opcode else .literal rest.length, prev, ops,
              src, tgt, pay + 1⟩, some (.literal b)) := by
      simp only [step, hhb, Nat.lt_irrefl, if_false, payloadStep]
      rw [if_neg (by omega)]
      simp
    simp only [List.length_cons, run, hstep]
    rcases rest with _ | ⟨b', rest'⟩
    · simp [run]
    · rw [if_neg (by simp)]
      rw [ih _ hhb (by simp) (by simp) (by simp at hpay ⊢; omega)]
      simp
      all_goals omega

theorem opcode_kindOf (k : Kind) : kindOf? (opcode k) = some k := by cases k <;> rfl

theorem u64_split (n : Nat) : ∃ x, u64 n = (u64 n).take 7 ++ [x] :=
  ⟨n / 256 ^ 7 % 256, by simp [u64, List.range_succ]⟩

theorem spansOf_map_literal (lits : List Nat) : spansOf (lits.map Event.literal) = [] := by
  induction lits with
  | nil => rfl
  | cons b rest ih => simp [spansOf, ih]

theorem literalsOf_map_literal (lits : List Nat) : literalsOf (lits.map Event.literal) = lits := by
  induction lits with
  | nil => rfl
  | cons b rest ih => simp [literalsOf, ih]

/-- One complete operation, read from the opcode phase. -/
theorem run_op (limits : Limits) (c : Control) (k : Kind) (n : Nat) (lits : List Nat)
    (hhb : c.headerBytes.length = 144) (hphase : c.phase = .opcode)
    (hops : c.operations < c.header.operations) (hprev : c.previous ≠ some k)
    (hn0 : n ≠ 0) (hn : n < 2 ^ 64)
    (hsrc : k ≠ .insert → c.source + n ≤ c.header.sourceLength)
    (htgt : k ≠ .delete → c.target + n ≤ c.header.targetLength)
    (hlits : lits.length = (if k = .insert then n else 0))
    (hpay : c.payload + 9 + lits.length ≤ c.header.payloadLength) :
    ∃ c' events, run limits c (opcode k :: u64 n ++ lits) = .ok (c', events) ∧
      spansOf events = [⟨k, n⟩] ∧ literalsOf events = lits ∧
      events = .span ⟨k, n⟩ :: lits.map Event.literal ∧
      c'.headerBytes = c.headerBytes ∧ c'.header = c.header ∧ c'.phase = .opcode ∧
      c'.previous = some k ∧ c'.operations = c.operations + 1 ∧
      c'.source = (if k = .insert then c.source else c.source + n) ∧
      c'.target = (if k = .delete then c.target else c.target + n) ∧
      c'.payload = c.payload + 9 + lits.length := by
  rcases c with ⟨hb, hdr, phase, prev, ops, src, tgt, pay⟩
  simp only at hhb hphase hops hprev hsrc htgt hpay ⊢
  subst hphase
  obtain ⟨x, hx⟩ := u64_split n
  have hx8 : ((u64 n).take 7).length = 7 := by simp [u64_length]
  -- The opcode byte.
  have h1 : step limits ⟨hb, hdr, .opcode, prev, ops, src, tgt, pay⟩ (opcode k) =
      .ok (⟨hb, hdr, .length k [], some k, ops + 1, src, tgt, pay + 1⟩, none) := by
    simp only [step, hhb, Nat.lt_irrefl, if_false, payloadStep]
    rw [if_neg (by omega)]
    simp only [opcode_kindOf]
    rw [if_neg (by omega), if_neg hprev]
  -- Seven length bytes.
  have h2 := run_length_prefix limits ((u64 n).take 7) ⟨hb, hdr, .length k [], some k, ops + 1, src, tgt, pay + 1⟩
    k [] hhb rfl (by simp [hx8]) (by simp [hx8]; omega)
  simp only [List.nil_append, hx8] at h2
  -- The completing byte.
  have hdec : decodeU64 ((u64 n).take 7 ++ [x]) = n := by rw [← hx, decodeU64_u64 hn]
  have h3 : step limits ⟨hb, hdr, .length k ((u64 n).take 7), some k, ops + 1, src, tgt, pay + 1 + 7⟩ x =
      .ok (⟨hb, hdr, if k = .insert then .literal n else .opcode, some k, ops + 1,
            if k = .insert then src else src + n, if k = .delete then tgt else tgt + n, pay + 1 + 7 + 1⟩,
           some (.span ⟨k, n⟩)) := by
    simp only [step, hhb, Nat.lt_irrefl, if_false, payloadStep]
    rw [if_neg (by omega)]
    rw [hdec, if_neg (by simp [hx8]), if_neg hn0]
    cases k <;> simp at hsrc htgt hlits ⊢
    all_goals first
      | omega
      | rw [if_neg (by omega), if_neg (by omega)]
  -- Assemble the bytes read so far.
  have hfirst : run limits ⟨hb, hdr, .opcode, prev, ops, src, tgt, pay⟩ (opcode k :: u64 n) =
      .ok (⟨hb, hdr, if k = .insert then .literal n else .opcode, some k, ops + 1,
            if k = .insert then src else src + n, if k = .delete then tgt else tgt + n, pay + 9⟩,
           [.span ⟨k, n⟩]) := by
    conv_lhs => rw [hx, ← List.cons_append, run_snoc]
    simp only [run, h1, h2, Option.toList_none, List.nil_append]
    rw [h3]
    simp
  rw [run_append, hfirst]
  simp only
  cases k with
  | insert =>
    simp only [if_true] at hlits ⊢
    have hne : lits ≠ [] := by intro h; simp [h] at hlits; omega
    simp only [↓reduceIte, reduceCtorEq]
    rw [run_literals limits lits ⟨hb, hdr, .literal n, some .insert, ops + 1, src, tgt + n, pay + 9⟩
      hhb (by simp [hlits]) hne (by simp; omega)]
    refine ⟨_, _, rfl, ?_⟩
    simp [spansOf, literalsOf, spansOf_map_literal, literalsOf_map_literal]
  | keep =>
    simp at hlits
    subst hlits
    simp [run, spansOf, literalsOf]
  | delete =>
    simp at hlits
    subst hlits
    simp [run, spansOf, literalsOf]

theorem payload_cons (literals : List Nat) (k : Kind) (n : Nat) (rest : List Span) :
    payload literals (⟨k, n⟩ :: rest) =
      (opcode k :: u64 n ++ (if k = .insert then literals.take n else [])) ++
        payload (if k = .insert then literals.drop n else literals) rest := by
  cases k <;> simp [payload]

theorem sourceCount_cons (k : Kind) (n : Nat) (rest : List Span) :
    sourceCount (⟨k, n⟩ :: rest) = (if k = .insert then 0 else n) + sourceCount rest := by
  cases k <;> simp [sourceCount]

theorem targetCount_cons (k : Kind) (n : Nat) (rest : List Span) :
    targetCount (⟨k, n⟩ :: rest) = (if k = .delete then 0 else n) + targetCount rest := by
  cases k <;> simp [targetCount]

theorem insertLength_cons (k : Kind) (n : Nat) (rest : List Span) :
    insertLength (⟨k, n⟩ :: rest) = (if k = .insert then n else 0) + insertLength rest := by
  cases k <;> simp [insertLength]

/-- The payload of a canonical program within the declared budgets is read
    completely, reproducing its spans and literals. -/
theorem run_payload (limits : Limits) (S : List Span) : ∀ (c : Control) (L : List Nat),
    c.headerBytes.length = 144 → c.phase = .opcode → Canonical S →
    (∀ t ∈ S.head?, c.previous ≠ some t.kind) → insertLength S = L.length →
    c.operations + S.length ≤ c.header.operations →
    c.source + sourceCount S ≤ c.header.sourceLength →
    c.target + targetCount S ≤ c.header.targetLength →
    c.payload + (payload L S).length ≤ c.header.payloadLength →
    c.header.sourceLength < 2 ^ 64 → c.header.targetLength < 2 ^ 64 →
    ∃ c' events, run limits c (payload L S) = .ok (c', events) ∧
      spansOf events = S ∧ literalsOf events = L ∧ events = opEvents L S ∧
      c'.headerBytes = c.headerBytes ∧ c'.header = c.header ∧ c'.phase = .opcode ∧
      c'.operations = c.operations + S.length ∧ c'.source = c.source + sourceCount S ∧
      c'.target = c.target + targetCount S ∧ c'.payload = c.payload + (payload L S).length := by
  induction S with
  | nil =>
    intro c L _ hphase _ _ hL _ _ _ _ _ _
    have : L = [] := List.eq_nil_of_length_eq_zero (by simp [insertLength] at hL; omega)
    subst this
    exact ⟨c, [], rfl, rfl, rfl, rfl, rfl, rfl, hphase, by simp, by simp [sourceCount],
      by simp [targetCount], by simp [payload]⟩
  | cons s rest ih =>
    intro c L hhb hphase hcanon hhead hL hops hsrc htgt hpay hs ht
    rcases s with ⟨k, n⟩
    have hn0 : n ≠ 0 := hcanon.counts ⟨k, n⟩ List.mem_cons_self
    rw [sourceCount_cons] at hsrc
    rw [targetCount_cons] at htgt
    rw [insertLength_cons] at hL
    rw [payload_cons] at hpay ⊢
    simp only [List.length_append, List.length_cons, u64_length] at hpay
    have hlits : (if k = .insert then L.take n else []).length = (if k = .insert then n else 0) := by
      split
      · rename_i hk; simp only [hk, if_true] at hL; simp; omega
      · simp
    have hn : n < 2 ^ 64 := by
      by_cases hk : k = .insert
      · subst hk; simp at htgt; omega
      · simp [hk] at hsrc; omega
    obtain ⟨c₁, e₁, hrun₁, hs₁, hl₁, hev₁, hb₁, hh₁, hp₁, hprev₁, ho₁, hsrc₁, htgt₁, hpay₁⟩ :=
      run_op limits c k n (if k = .insert then L.take n else []) hhb hphase (by simp at hops; omega)
        (hhead ⟨k, n⟩ (by simp)) hn0 hn
        (fun hk => by simp [hk] at hsrc; omega) (fun hk => by simp [hk] at htgt; omega) hlits
        (by omega)
    have hhead' : ∀ t ∈ rest.head?, c₁.previous ≠ some t.kind := by
      intro t ht
      rcases rest with _ | ⟨u, us⟩
      · simp at ht
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ht
        subst ht
        rw [hprev₁]
        exact fun e => hcanon.2.1 (Option.some.inj e)
    obtain ⟨c₂, e₂, hrun₂, hs₂, hl₂, hev₂, hb₂, hh₂, hp₂, ho₂, hsrc₂, htgt₂, hpay₂⟩ :=
      ih c₁ (if k = .insert then L.drop n else L) (by rw [hb₁]; exact hhb) hp₁ hcanon.tail hhead'
        (by split <;> simp_all; all_goals omega)
        (by rw [ho₁, hh₁]; simp at hops; omega)
        (by rw [hsrc₁, hh₁]; split <;> simp_all; all_goals omega)
        (by rw [htgt₁, hh₁]; split <;> simp_all; all_goals omega)
        (by rw [hpay₁, hh₁, hlits]; omega)
        (by rw [hh₁]; exact hs) (by rw [hh₁]; exact ht)
    refine ⟨c₂, e₁ ++ e₂, ?_, ?_, ?_, ?_, by rw [hb₂, hb₁], by rw [hh₂, hh₁], hp₂, ?_, ?_, ?_, ?_⟩
    · rw [run_append, hrun₁]
      simp only
      rw [hrun₂]
    · rw [spansOf_append, hs₁, hs₂]; rfl
    · rw [literalsOf_append, hl₁, hl₂]; split <;> simp
    · rw [hev₁, hev₂]; cases k <;> simp [opEvents]
    · rw [ho₂, ho₁]; simp; omega
    · rw [hsrc₂, hsrc₁, sourceCount_cons]; split <;> omega
    · rw [htgt₂, htgt₁, targetCount_cons]; split <;> omega
    · rw [hpay₂, hpay₁]; simp only [List.length_append, List.length_cons, u64_length, hlits]; omega

theorem run_header (limits : Limits) (hb : List Nat) (hl : hb.length = 144)
    (hf : hb.take 16 = fixed) (hadmit : withinLimits limits (Header.decode hb) = true) :
    run limits Control.initial hb =
      .ok ({ Control.initial with headerBytes := hb, header := Header.decode hb },
           [.header (Header.decode hb)]) := by
  suffices H : ∀ rest pre, pre ++ rest = hb → rest ≠ [] →
      run limits { Control.initial with headerBytes := pre } rest =
        .ok ({ Control.initial with headerBytes := hb, header := Header.decode hb },
             [.header (Header.decode hb)]) by
    exact H hb [] (by simp) (by intro h; simp [h] at hl)
  intro rest
  induction rest with
  | nil => intro _ _ h; exact absurd rfl h
  | cons b rest ih =>
    intro pre happ _
    have hlen : pre.length + rest.length + 1 = 144 := by rw [← hl, ← happ]; simp; omega
    have hbyte : ¬(pre.length < 16 ∧ b ≠ fixed.getD pre.length 0) := by
      rintro ⟨h16, hne⟩
      apply hne
      rw [← hf, ← happ, List.getD_eq_getElem?_getD, List.getElem?_take]
      simp [h16]
    simp only [run, step, show pre.length < 144 by omega, if_true, headerStep]
    rw [if_neg hbyte]
    rcases rest with _ | ⟨b', rest'⟩
    · have hfull : pre ++ [b] = hb := happ
      rw [if_pos (by rw [hfull, hl]), hfull, if_pos hadmit]
      rfl
    · rw [if_neg (by simp at hlen ⊢; omega)]
      simp only
      rw [ih (pre ++ [b]) (by rw [← happ]; simp) (by simp)]
      rfl

/-- Completeness: the encoding of every valid document decodes to it. -/
theorem decode_complete {limits : Limits} {d : Document} (hv : Valid limits d) :
    decode limits d.encode = .ok d := by
  obtain ⟨hcanon, hins, hlits, hsd, htd, hpd, hdig, hsrc, htgt, hops, hpay, hs64, ht64, ho64,
    hp64, hls, hlt, hlo, hlp⟩ := hv
  have hhl : d.header.encode.length = 144 := Header.encode_length _ hsd htd hpd
  have hdec : Header.decode d.header.encode = d.header :=
    Header.decode_encode _ hsd htd hpd hs64 ht64 ho64 hp64
  have hfix : d.header.encode.take 16 = fixed := by simp [Header.encode, fixed_length]
  have hadmit : withinLimits limits (Header.decode d.header.encode) = true := by
    rw [hdec]; simp [withinLimits, hls, hlt, hlo, hlp]
  unfold decode Document.encode
  rw [run_append, run_header limits _ hhl hfix hadmit]
  simp only
  obtain ⟨c', events, hrun, hs, hl, -, hb', hh', hp', ho', hsrc', htgt', hpay'⟩ :=
    run_payload limits d.spans
      { Control.initial with headerBytes := d.header.encode, header := Header.decode d.header.encode }
      d.literals hhl rfl hcanon (by simp [Control.initial])
      hins (by simp [Control.initial, hdec, hops]) (by simp [Control.initial, hdec, hsrc])
      (by simp [Control.initial, hdec, htgt]) (by simp [Control.initial, hdec, hpay])
      (by simpa [hdec] using hs64) (by simpa [hdec] using ht64)
  rw [hrun]
  simp only
  have hfinish : finish c' = .ok () := by
    simp only [Control.initial] at hb' hh' ho' hsrc' htgt' hpay'
    simp [finish, hb', hhl, hp', hh', hdec, ho', hsrc', htgt', hpay', hops, hsrc, htgt, hpay]
  rw [hfinish]
  rw [hh', hdec, spansOf_append, literalsOf_append, hs, hl]
  rfl

/-- The decoder accepts exactly the encodings of valid documents: both round
    trips of section 8.3, and strict rejection of every other byte string. -/
theorem decode_eq_ok_iff {limits : Limits} {bytes : List Nat} (hbytes : ∀ b ∈ bytes, b < 256)
    (d : Document) : decode limits bytes = .ok d ↔ Valid limits d ∧ d.encode = bytes := by
  constructor
  · exact decode_sound hbytes
  · rintro ⟨hv, rfl⟩
    exact decode_complete hv

/-! Application of a valid document's events. -/

theorem applyEvents_append (src : List Nat) (st : ApplyState) (xs ys : List Event) :
    applyEvents src st (xs ++ ys) =
      match applyEvents src st xs with
      | .error e => .error e
      | .ok st' => applyEvents src st' ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, applyEvents]
    rcases applyEvent src st e with _ | st' <;> simp [ih]

theorem applyEvents_literals (src : List Nat) (s d : Nat) (buffer bytes : List Nat)
    (h : d + bytes.length ≤ buffer.length) :
    applyEvents src (s, d, buffer) (bytes.map Event.literal) =
      .ok (s, d + bytes.length, write buffer d bytes) := by
  induction bytes generalizing d buffer with
  | nil => simp [applyEvents, write]
  | cons b rest ih =>
    simp only [List.map_cons, List.length_cons] at h ⊢
    simp only [applyEvents, applyEvent]
    rw [if_neg (by omega)]
    simp only
    have hlen : (write buffer d [b]).length = buffer.length := write_length _ _ _ (by simp; omega)
    rw [ih (d + 1) _ (by rw [hlen]; omega)]
    have := write_append buffer [b] rest d (by simp; omega)
    simp only [List.length_singleton, List.singleton_append] at this
    rw [this, show d + 1 + rest.length = d + (rest.length + 1) by omega]

theorem applyEvents_literals_error (src : List Nat) (s d : Nat) (buffer bytes : List Nat)
    (hd : d ≤ buffer.length) (h : buffer.length < d + bytes.length) :
    applyEvents src (s, d, buffer) (bytes.map Event.literal) = .error .range := by
  induction bytes generalizing d buffer with
  | nil => simp at h; omega
  | cons b rest ih =>
    simp only [List.map_cons, applyEvents, applyEvent]
    by_cases hlt : buffer.length < d + 1
    · rw [if_pos hlt]
    · rw [if_neg hlt]
      simp only
      have := write_length buffer [b] d (by simp; omega)
      simp only [List.length_cons] at h
      exact ih (d + 1) _ (by rw [this]; omega) (by rw [this]; omega)

theorem applyEvents_bounds (src : List Nat) (evs : List Event) :
    ∀ (s d : Nat) (buffer : List Nat) (st : ApplyState), d ≤ buffer.length →
      applyEvents src (s, d, buffer) evs = .ok st → st.2.1 ≤ st.2.2.length ∧ st.2.2.length = buffer.length := by
  induction evs with
  | nil => intro s d buffer st hd h; simp [applyEvents] at h; subst h; exact ⟨hd, rfl⟩
  | cons e rest ih =>
    intro s d buffer st hd h
    simp only [applyEvents] at h
    split at h
    · simp at h
    · rename_i st' he
      rcases st' with ⟨s', d', buf'⟩
      have : d' ≤ buf'.length ∧ buf'.length = buffer.length := by
        cases e with
        | header hh =>
          simp only [applyEvent] at he
          split at he <;> (try split at he) <;> simp_all
        | span sp =>
          rcases sp with ⟨k, n⟩
          cases k with
          | keep =>
            simp only [applyEvent] at he
            split at he
            · simp at he
            · rename_i hr
              simp only [Except.ok.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl, rfl⟩ := he
              rw [write_length _ _ _ (by simp; omega)]
              omega
          | delete =>
            simp only [applyEvent] at he
            split at he
            · simp at he
            · simp only [Except.ok.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl, rfl⟩ := he
              exact ⟨hd, rfl⟩
          | insert =>
            simp only [applyEvent, Except.ok.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl, rfl⟩ := he
            exact ⟨hd, rfl⟩
        | literal b =>
          simp only [applyEvent] at he
          split at he
          · simp at he
          · simp only [Except.ok.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl, rfl⟩ := he
            rw [write_length _ _ _ (by simp; omega)]
            omega
      obtain ⟨h1, h2⟩ := ih s' d' buf' st this.1 h
      exact ⟨h1, by rw [h2, this.2]⟩

/-- Applying the events of a program to the rest of the source reproduces its
    byte meaning in the buffer. -/
theorem applyEvents_ops (src : List Nat) (S : List Span) :
    ∀ (L : List Nat) (s d : Nat) (buffer t : List Nat), s ≤ src.length →
      insertLength S ≤ L.length →
      meaning (src.drop s) (edits L S) = some t → d + t.length ≤ buffer.length →
      applyEvents src (s, d, buffer) (opEvents L S) =
        .ok (src.length, d + t.length, write buffer d t) := by
  induction S with
  | nil =>
    intro L s d buffer t hs _ hm _
    simp only [edits, meaning] at hm
    split at hm
    · rename_i hrest
      simp only [Option.some.injEq] at hm
      subst hm
      have : src.length ≤ s := by simpa using hrest
      simp [opEvents, applyEvents, write, Nat.le_antisymm hs this]
    · simp at hm
  | cons sp rest ih =>
    intro L s d buffer t hs hL hm hb
    rcases sp with ⟨k, n⟩
    cases k with
    | keep =>
      simp only [edits, meaning] at hm
      split at hm
      · simp at hm
      · rename_i hn
        obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp hm
        have hn' : n ≤ src.length - s := by simp at hn; omega
        have hlen : ((src.drop s).take n).length = n := by simp; omega
        simp only [List.length_append, hlen] at hb
        simp only [opEvents, applyEvents, applyEvent]
        rw [if_neg (by omega)]
        simp only
        have hw : (write buffer d ((src.drop s).take n)).length = buffer.length :=
          write_length _ _ _ (by rw [hlen]; omega)
        rw [ih L (s + n) (d + n) _ t' (by omega) (by simpa [insertLength] using hL)
          (by simpa [List.drop_drop] using ht') (by rw [hw]; omega)]
        have := write_append buffer ((src.drop s).take n) t' d (by rw [hlen]; omega)
        rw [hlen] at this
        rw [this]
        simp [hlen]
        omega
    | delete =>
      simp only [edits, meaning] at hm
      split at hm
      · simp at hm
      · rename_i hn
        have hn' : n ≤ src.length - s := by simp at hn; omega
        simp only [opEvents, applyEvents, applyEvent]
        rw [if_neg (by omega)]
        simp only
        exact ih L (s + n) d buffer t (by omega) (by simpa [insertLength] using hL)
          (by simpa [List.drop_drop] using hm) hb
    | insert =>
      simp only [edits, meaning] at hm
      split at hm
      · simp at hm
      · obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp hm
        simp only [insertLength] at hL
        have hlen : (L.take n).length = n := by simp; omega
        simp only [List.length_append, hlen] at hb
        simp only [opEvents, List.cons_append, applyEvents, applyEvent]
        rw [applyEvents_append, applyEvents_literals src s d buffer (L.take n) (by rw [hlen]; omega)]
        simp only
        have hw : (write buffer d (L.take n)).length = buffer.length :=
          write_length _ _ _ (by rw [hlen]; omega)
        rw [ih (L.drop n) s (d + (L.take n).length) _ t' hs (by simp; omega) ht'
          (by rw [hw, hlen]; omega)]
        have := write_append buffer (L.take n) t' d (by rw [hlen]; omega)
        rw [this]
        simp [hlen]
        omega

theorem meaning_exists (S : List Span) : ∀ (src L : List Nat), (∀ s ∈ S, s.count ≠ 0) →
    insertLength S ≤ L.length → sourceCount S = src.length →
    ∃ t, meaning src (edits L S) = some t ∧ t.length = targetCount S := by
  induction S with
  | nil =>
    intro src L _ _ h
    have : src = [] := List.eq_nil_of_length_eq_zero (by simp [sourceCount] at h; omega)
    subst this
    exact ⟨[], by simp [edits, meaning], rfl⟩
  | cons sp rest ih =>
    intro src L hc hL hs
    rcases sp with ⟨k, n⟩
    have hn : n ≠ 0 := hc ⟨k, n⟩ List.mem_cons_self
    have hc' : ∀ s ∈ rest, s.count ≠ 0 := fun s h => hc s (List.mem_cons_of_mem _ h)
    cases k with
    | keep =>
      simp only [sourceCount, insertLength, targetCount] at hs hL ⊢
      obtain ⟨t, ht, hl⟩ := ih (src.drop n) L hc' hL (by simp; omega)
      refine ⟨src.take n ++ t, ?_, by simp [hl]; omega⟩
      simp only [edits, meaning]
      rw [if_neg (by omega), ht]
      rfl
    | delete =>
      simp only [sourceCount, insertLength, targetCount] at hs hL ⊢
      obtain ⟨t, ht, hl⟩ := ih (src.drop n) L hc' hL (by simp; omega)
      refine ⟨t, ?_, hl⟩
      simp only [edits, meaning]
      rw [if_neg (by omega), ht]
    | insert =>
      simp only [sourceCount, insertLength, targetCount] at hs hL ⊢
      obtain ⟨t, ht, hl⟩ := ih src (L.drop n) hc' (by simp; omega) hs
      refine ⟨L.take n ++ t, ?_, by simp [hl]; omega⟩
      simp only [edits, meaning]
      rw [if_neg (List.ne_nil_of_length_pos (by simp; omega)), ht]
      rfl

/-- Decoding a valid document's encoding produces exactly its events. -/
theorem run_encode_events {limits : Limits} {d : Document} (hv : Valid limits d) :
    ∃ c, run limits Control.initial d.encode = .ok (c, d.events) ∧ finish c = .ok () := by
  obtain ⟨hcanon, hins, hlits, hsd, htd, hpd, hdig, hsrc, htgt, hops, hpay, hs64, ht64, ho64,
    hp64, hls, hlt, hlo, hlp⟩ := hv
  have hhl : d.header.encode.length = 144 := Header.encode_length _ hsd htd hpd
  have hdec : Header.decode d.header.encode = d.header :=
    Header.decode_encode _ hsd htd hpd hs64 ht64 ho64 hp64
  have hfix : d.header.encode.take 16 = fixed := by simp [Header.encode, fixed_length]
  have hadmit : withinLimits limits (Header.decode d.header.encode) = true := by
    rw [hdec]; simp [withinLimits, hls, hlt, hlo, hlp]
  obtain ⟨c', events, hrun, -, -, hev, hb', hh', hp', ho', hsrc', htgt', hpay'⟩ :=
    run_payload limits d.spans
      { Control.initial with headerBytes := d.header.encode, header := Header.decode d.header.encode }
      d.literals hhl rfl hcanon (by simp [Control.initial])
      hins (by simp [Control.initial, hdec, hops]) (by simp [Control.initial, hdec, hsrc])
      (by simp [Control.initial, hdec, htgt]) (by simp [Control.initial, hdec, hpay])
      (by simpa [hdec] using hs64) (by simpa [hdec] using ht64)
  refine ⟨c', ?_, ?_⟩
  · unfold Document.encode Document.events
    rw [run_append, run_header limits _ hhl hfix hadmit]
    simp only
    rw [hrun, hev, hdec]
    rfl
  · simp only [Control.initial] at hb' hh' ho' hsrc' htgt' hpay'
    simp [finish, hb', hhl, hp', hh', hdec, ho', hsrc', htgt', hpay', hops, hsrc, htgt, hpay]

/-- Applying the events of a valid document to a source of the declared length,
    with enough staging, writes exactly the document's byte meaning. -/
theorem apply_document {limits : Limits} {d : Document} (hv : Valid limits d)
    (src buffer : List Nat) (hs : src.length = d.header.sourceLength)
    (hb : d.header.targetLength ≤ buffer.length) :
    ∃ target, meaning src (edits d.literals d.spans) = some target ∧
      target.length = d.header.targetLength ∧
      applyEvents src (0, 0, buffer) d.events = .ok (src.length, target.length, write buffer 0 target) := by
  have hv' := hv
  obtain ⟨hcanon, hins, -, -, -, -, -, hsrc, htgt, -, -, -, -, -, -, -, -, -, -⟩ := hv'
  obtain ⟨t, ht, hl⟩ := meaning_exists d.spans src d.literals hcanon.counts (by omega) (by omega)
  refine ⟨t, ht, by omega, ?_⟩
  simp only [Document.events, applyEvents, applyEvent]
  rw [if_neg (by omega), if_neg (by omega)]
  simp only
  rw [applyEvents_ops src d.spans d.literals 0 0 buffer t (by omega) (by omega)
    (by simpa using ht) (by omega)]
  simp

theorem run_prefix {limits : Limits} {c c₁ c₂ : Control} {xs ys : List Nat} {e₁ e : List Event}
    (h₁ : run limits c xs = .ok (c₁, e₁)) (h : run limits c (xs ++ ys) = .ok (c₂, e)) :
    ∃ e₂, run limits c₁ ys = .ok (c₂, e₂) ∧ e = e₁ ++ e₂ := by
  rw [run_append, h₁] at h
  simp only at h
  rcases hr : run limits c₁ ys with _ | ⟨c₃, e₂⟩
  · rw [hr] at h; cases h
  · rw [hr] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨e₂, rfl, rfl⟩

theorem run_prefix_error {limits : Limits} {c : Control} {xs ys : List Nat} {err : Error}
    (h : run limits c xs = .error err) : run limits c (xs ++ ys) = .error err := by
  rw [run_append, h]

theorem bytes_lt_of_u8 (bytes : List Nat) (h : ∀ b ∈ bytes, b < 256) : ∀ b ∈ bytes, b < 256 := h

theorem applyEvents_header_ok {src : List Nat} {s d : Nat} {buffer : List Nat} {h : Header}
    {rest : List Event} {st : ApplyState} (happ : applyEvents src (s, d, buffer) (.header h :: rest) = .ok st) :
    h.sourceLength = src.length ∧ h.targetLength ≤ buffer.length := by
  simp only [applyEvents, applyEvent] at happ
  split at happ
  · simp at happ
  · rename_i st' he
    split at he
    · simp at he
    · split at he
      · simp at he
      · rename_i h1 h2
        exact ⟨by simpa using h1, by omega⟩

/-- Strict parsing: with any digest provider, the encoding of a valid document
    whose payload digest field holds the provider's digest of its payload
    parses to that document, and every strict parse is such an encoding. -/
theorem strictDecode_eq_ok_iff (digest : List Nat → List Nat) {limits : Limits} {bytes : List Nat}
    (hbytes : ∀ b ∈ bytes, b < 256) (d : Document) :
    strictDecode digest limits bytes = .ok d ↔
      Valid limits d ∧ d.encode = bytes ∧ d.header.payloadDigest = digest (payload d.literals d.spans) := by
  unfold strictDecode
  constructor
  · intro h
    rcases hd : decode limits bytes with e | d'
    · rw [hd] at h; cases h
    · rw [hd] at h
      simp only at h
      split at h
      · rename_i hdig
        simp only [Except.ok.injEq] at h
        subst h
        exact ⟨(decode_sound hbytes hd).1, (decode_sound hbytes hd).2, hdig⟩
      · cases h
  · rintro ⟨hv, rfl, hdig⟩
    rw [decode_complete hv]
    simp [hdig]

end VerifiedDiff.Spec.Vdp1
