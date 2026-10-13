import VerifiedDiff.Generated.VdiffVerify
import VerifiedDiff.Proofs.Vdp1
import VerifiedDiff.Refinement.Normalization

open Aeneas Aeneas.Std Result WP
open VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust

namespace VerifiedDiff.Refinement

open VerifiedDiff.Spec.Vdp1 (decodeU64)

theorem u8_cast_val (b : U8) : (UScalar.cast .U64 b).val = b.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := b.hBounds; simp at *; omega)

theorem usize_cast_u64_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  rcases System.Platform.numBits_eq with h | h <;> (simp_all [UScalarTy.numBits]; try omega)

theorem take8_drop {α} (l : List α) (i : Nat) (h : i + 8 ≤ l.length) :
    (l.drop i).take 8 =
      [l[i]'(by omega), l[i + 1]'(by omega), l[i + 2]'(by omega), l[i + 3]'(by omega),
       l[i + 4]'(by omega), l[i + 5]'(by omega), l[i + 6]'(by omega), l[i + 7]'(by omega)] := by
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    simp only [List.length_take, List.length_drop] at h1
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

@[step] theorem read_u64_spec (bytes : Slice U8) (at' : Usize) (h : at'.val + 8 ≤ bytes.length) :
    vdp1.read_u64 bytes at'
      ⦃ v => v.val = decodeU64 (((bytes.val.drop at'.val).take 8).map (·.val)) ⦄ := by
  unfold vdp1.read_u64
  step*
  rw [take8_drop bytes.val at'.val (by simpa using h)]
  simp only [List.map_cons, List.map_nil, decodeU64, List.foldr_cons, List.foldr_nil]
  simp_all

theorem FIXED_val : vdp1.FIXED.val.map (·.val) = Spec.Vdp1.fixed := by
  unfold vdp1.FIXED
  simp [Array.make, Spec.Vdp1.fixed]

@[step] theorem fixed_error_spec (p : Usize) :
    vdp1.fixed_error p ⦃ e => absDecodeError e = Spec.Vdp1.fixedError p.val ⦄ := by
  unfold vdp1.fixed_error
  step* <;> simp only [Spec.Vdp1.fixedError, absDecodeError] <;> split_ifs <;> first | rfl | scalar_tac

@[step] theorem within_limits_spec (l : vdiff_contracts.vdp1.Limits) (h : vdiff_contracts.vdp1.Header) :
    vdp1.within_limits l h ⦃ r => r = decide (h.source_length.val ≤ l.source.val ∧
      h.target_length.val ≤ l.target.val ∧ h.operations.val ≤ l.operations.val ∧
      h.payload_length.val ≤ l.payload.val) ⦄ := by
  unfold vdp1.within_limits
  step* <;> simp_all

@[step] theorem kind_of_spec (b : U8) :
    vdp1.kind_of b ⦃ o => o.map absKind = Spec.Vdp1.kindOf? b.val ⦄ := by
  unfold vdp1.kind_of
  split <;> simp only [WP.spec_ok, Option.map_some, Option.map_none]
  · rfl
  · rfl
  · rfl
  · rename_i h0 h1 h2
    obtain ⟨v, hv⟩ : ∃ v, b.val = v := ⟨_, rfl⟩
    have h0' : v ≠ 0 := by rw [← hv]; exact fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have h1' : v ≠ 1 := by rw [← hv]; exact fun e => h1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have h2' : v ≠ 2 := by rw [← hv]; exact fun e => h2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    rw [hv]
    match v, h0', h1', h2' with
    | 0, h, _, _ => exact absurd rfl h
    | 1, _, h, _ => exact absurd rfl h
    | 2, _, _, h => exact absurd rfl h
    | _ + 3, _, _, _ => rfl

@[step] theorem repeats_spec (previous : Option vdiff_contracts.span.Kind) (k : vdiff_contracts.span.Kind) :
    vdp1.repeats previous k ⦃ r => r = decide (previous.map absKind = some (absKind k)) ⦄ := by
  unfold vdp1.repeats
  cases previous <;> step* <;> simp_all

@[step] theorem consumes_source_spec (k : vdiff_contracts.span.Kind) :
    vdp1.consumes_source k ⦃ r => r = decide (absKind k ≠ .insert) ⦄ := by
  unfold vdp1.consumes_source; cases k <;> simp [absKind]

@[step] theorem produces_target_spec (k : vdiff_contracts.span.Kind) :
    vdp1.produces_target k ⦃ r => r = decide (absKind k ≠ .delete) ⦄ := by
  unfold vdp1.produces_target; cases k <;> simp [absKind]

@[step] theorem is_insert_spec (k : vdiff_contracts.span.Kind) :
    vdp1.is_insert k ⦃ r => r = decide (absKind k = .insert) ⦄ := by
  unfold vdp1.is_insert; cases k <;> simp [absKind]

@[step] theorem in_literal_spec (d : vdp1.Decoder) :
    vdp1.in_literal d ⦃ r => r = (match d.phase with | .Literal _ => true | _ => false) ⦄ := by
  unfold vdp1.in_literal; split <;> simp_all

theorem set_take_succ {α} (l : List α) (p : Nat) (x : α) (h : p < l.length) :
    (l.set p x).take (p + 1) = l.take p ++ [x] := by
  rw [List.take_add_one, List.take_set, List.set_eq_of_length_le (by simp)]
  simp [h]

def absStep (b : U8) (d' : vdp1.Decoder) : vdp1.Step → Option Spec.Vdp1.Event
  | .Nothing => none
  | .Header h => some (.header (headerOf h d'.header_bytes))
  | .Span s => some (.span (absSpan s))
  | .Literal => some (.literal b.val)

theorem absControl_push (d : vdp1.Decoder) (b : U8) (p1 : Usize)
    (hp1 : p1.val = d.header_len.val + 1) (hlt : d.header_len.val + 1 < 144) :
    absControl { d with header_bytes := d.header_bytes.set d.header_len b, header_len := p1 } =
      { absControl d with headerBytes := (absControl d).headerBytes ++ [b.val] } := by
  simp only [absControl, Array.set_val_eq, hp1]
  rw [set_take_succ _ _ _ (by simp; omega)]
  simp [show d.header_len.val ≠ 144 by omega, show d.header_len.val + 1 ≠ 144 by omega]

theorem absControl_done (d : vdp1.Decoder) (b : U8) (p1 : Usize) (h : vdiff_contracts.vdp1.Header)
    (hp1 : p1.val = d.header_len.val + 1) (hfull : d.header_len.val + 1 = 144) :
    absControl { d with header_bytes := d.header_bytes.set d.header_len b, header_len := p1,
                        header := h } =
      { absControl d with headerBytes := (absControl d).headerBytes ++ [b.val],
                          header := Spec.Vdp1.Header.decode ((absControl d).headerBytes ++ [b.val]) } := by
  have key : (d.header_bytes.val.take d.header_len.val).map (·.val) ++ [b.val] =
      (d.header_bytes.val.set d.header_len.val b).map (·.val) := by
    have := set_take_succ d.header_bytes.val d.header_len.val b (by simp; omega)
    rw [hfull, List.take_of_length_le (by simp)] at this
    rw [this]
    simp
  simp only [absControl, Array.set_val_eq, hp1, hfull, if_true]
  rw [List.take_of_length_le (by simp), key]

theorem absControl_headerBytes_length (d : vdp1.Decoder) (wf : Wf d) :
    (absControl d).headerBytes.length = d.header_len.val := by
  have := wf.1
  simp [absControl]; omega

theorem FIXED_get (p : Nat) (h : p < 16) :
    ((vdp1.FIXED.val)[p]'(by simp; omega)).val = Spec.Vdp1.fixed.getD p 0 := by
  have := congrArg (fun l => l.getD p 0) FIXED_val
  rw [← this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)]
  rfl

/-- The header step, stated on an abstracted state. -/
theorem headerStep_eq (limits : Spec.Vdp1.Limits) (c : Spec.Vdp1.Control) (b : Nat) :
    Spec.Vdp1.headerStep limits c b =
      if c.headerBytes.length < 16 ∧ b ≠ Spec.Vdp1.fixed.getD c.headerBytes.length 0 then
        .error (Spec.Vdp1.fixedError c.headerBytes.length)
      else if (c.headerBytes ++ [b]).length = 144 then
        if Spec.Vdp1.withinLimits limits (Spec.Vdp1.Header.decode (c.headerBytes ++ [b])) then
          .ok ({ c with headerBytes := c.headerBytes ++ [b],
                        header := Spec.Vdp1.Header.decode (c.headerBytes ++ [b]) },
               some (.header (Spec.Vdp1.Header.decode (c.headerBytes ++ [b]))))
        else .error .limitExceeded
      else .ok ({ c with headerBytes := c.headerBytes ++ [b] }, none) := rfl

@[step] theorem fixed_ok_spec (p : Usize) (b : U8) :
    vdp1.fixed_ok p b ⦃ r => r = decide (¬(p.val < 16 ∧ b.val ≠ Spec.Vdp1.fixed.getD p.val 0)) ⦄ := by
  unfold vdp1.fixed_ok
  by_cases hp : p.val < 16
  · rw [if_neg (by scalar_tac)]
    step*
    rw [i_post]
    have hF := FIXED_get p.val hp
    rw [List.getD_eq_getElem?_getD] at hF
    simp only [hp, true_and, decide_not, Bool.not_not, decide_eq_decide]
    constructor
    · rintro rfl; rw [hF, List.getD_eq_getElem?_getD]
    · intro h; apply UScalar.eq_of_val_eq; rw [hF]; exact h
  · rw [if_pos (by scalar_tac)]
    simp [hp]

@[step] theorem read_header_spec (bytes : Std.Array U8 144#usize) :
    vdp1.read_header bytes ⦃ h =>
      (Spec.Vdp1.Header.decode (bytes.val.map (·.val))).sourceLength = h.source_length.val ∧
      (Spec.Vdp1.Header.decode (bytes.val.map (·.val))).targetLength = h.target_length.val ∧
      (Spec.Vdp1.Header.decode (bytes.val.map (·.val))).operations = h.operations.val ∧
      (Spec.Vdp1.Header.decode (bytes.val.map (·.val))).payloadLength = h.payload_length.val ⦄ := by
  unfold vdp1.read_header
  step*
  simp only [Spec.Vdp1.Header.decode, ← List.map_drop, ← List.map_take]
  simp_all [Array.val_to_slice]

theorem headerBytes_snoc_full (d : vdp1.Decoder) (b : U8)
    (hfull : d.header_len.val + 1 = 144) :
    (absControl d).headerBytes ++ [b.val] = (d.header_bytes.set d.header_len b).val.map (·.val) := by
  have := set_take_succ d.header_bytes.val d.header_len.val b (by simp; omega)
  rw [hfull, List.take_of_length_le (by simp)] at this
  rw [Array.set_val_eq, this]
  simp [absControl]

theorem withinLimits_eq (l : vdiff_contracts.vdp1.Limits) (H : Spec.Vdp1.Header)
    (h : vdiff_contracts.vdp1.Header) (h1 : H.sourceLength = h.source_length.val)
    (h2 : H.targetLength = h.target_length.val) (h3 : H.operations = h.operations.val)
    (h4 : H.payloadLength = h.payload_length.val) :
    Spec.Vdp1.withinLimits (absLimits l) H = decide (h.source_length.val ≤ l.source.val ∧
      h.target_length.val ≤ l.target.val ∧ h.operations.val ≤ l.operations.val ∧
      h.payload_length.val ≤ l.payload.val) := by
  simp [Spec.Vdp1.withinLimits, absLimits, h1, h2, h3, h4, Bool.and_assoc]

theorem wf_push (d : vdp1.Decoder) (a : Std.Array U8 144#usize) (i : Usize) (wf : Wf d)
    (hlt : d.header_len.val < 144) (hi : i.val < 144) :
    Wf { d with header_bytes := a, header_len := i } := by
  obtain ⟨-, h0, -, h3, h4⟩ := wf
  obtain ⟨hph, ho, hs, ht, hp⟩ := h0 hlt
  refine ⟨by simp; omega, fun _ => ⟨hph, ho, hs, ht, hp⟩, fun h => by simp at h; omega, ?_, ?_⟩
  · intro k bytes count e; simp only at e; rw [hph] at e; cases e
  · intro r e; simp only at e; rw [hph] at e; cases e

theorem wf_done (d : vdp1.Decoder) (a : Std.Array U8 144#usize) (i : Usize)
    (h : vdiff_contracts.vdp1.Header) (wf : Wf d) (hlt : d.header_len.val < 144) (hi : i.val = 144)
    (hf : (Spec.Vdp1.Header.decode (a.val.map (·.val))).sourceLength = h.source_length.val ∧
      (Spec.Vdp1.Header.decode (a.val.map (·.val))).targetLength = h.target_length.val ∧
      (Spec.Vdp1.Header.decode (a.val.map (·.val))).operations = h.operations.val ∧
      (Spec.Vdp1.Header.decode (a.val.map (·.val))).payloadLength = h.payload_length.val)
    (hwl : Spec.Vdp1.withinLimits (absLimits d.limits) (Spec.Vdp1.Header.decode (a.val.map (·.val))) = true) :
    Wf { d with header_bytes := a, header_len := i, header := h } := by
  obtain ⟨-, h0, -, -, -⟩ := wf
  obtain ⟨hph, ho, hs, ht, hp⟩ := h0 hlt
  refine ⟨by simp; omega, fun h' => by simp at h'; omega, fun _ => ?_, ?_, ?_⟩
  · simp only [absControl, hi, if_true]
    exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, hwl, by simp [ho], by simp [hs], by simp [ht], by simp [hp]⟩
  · intro k bytes count e; simp only at e; rw [hph] at e; cases e
  · intro r e; simp only at e; rw [hph] at e; cases e

theorem wf_bytes (d : vdp1.Decoder) (a : Std.Array U8 144#usize) (wf : Wf d)
    (hlt : d.header_len.val < 144) : Wf { d with header_bytes := a } := by
  obtain ⟨h1, h0, -, h3, h4⟩ := wf
  exact ⟨h1, h0, fun h => by simp at h; omega, h3, h4⟩

theorem headerOf_decode (h : vdiff_contracts.vdp1.Header) (a : Std.Array U8 144#usize)
    (hf : (Spec.Vdp1.Header.decode (a.val.map (·.val))).sourceLength = h.source_length.val ∧
      (Spec.Vdp1.Header.decode (a.val.map (·.val))).targetLength = h.target_length.val ∧
      (Spec.Vdp1.Header.decode (a.val.map (·.val))).operations = h.operations.val ∧
      (Spec.Vdp1.Header.decode (a.val.map (·.val))).payloadLength = h.payload_length.val) :
    headerOf h a = Spec.Vdp1.Header.decode (a.val.map (·.val)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  simp only [Spec.Vdp1.Header.decode] at h1 h2 h3 h4
  simp only [headerOf, Spec.Vdp1.Header.decode, h1, h2, h3, h4]

theorem header_byte_spec (d : vdp1.Decoder) (b : U8) (wf : Wf d) (hlt : d.header_len.val < 144) :
    vdp1.header_byte d b ⦃ r d' => d'.limits = d.limits ∧
      match r with
      | .Ok s => Wf d' ∧ Spec.Vdp1.headerStep (absLimits d.limits) (absControl d) b.val =
          .ok (absControl d', absStep b d' s)
      | .Err e => Wf d' ∧ Spec.Vdp1.headerStep (absLimits d.limits) (absControl d) b.val =
          .error (absDecodeError e) ⦄ := by
  have hlen := absControl_headerBytes_length d wf
  unfold vdp1.header_byte
  step*
  · -- A byte stored, header not yet complete.
    subst index_mut_back_post
    have hfix' : ¬(d.header_len.val < 16 ∧ b.val ≠ Spec.Vdp1.fixed.getD d.header_len.val 0) := by
      rintro ⟨h16, hne⟩
      subst b1_post
      simp_all
    refine ⟨wf_push d _ i wf hlt (by scalar_tac), ?_⟩
    rw [headerStep_eq, hlen, if_neg hfix', if_neg (by simp; scalar_tac),
      absControl_push d b i (by scalar_tac) (by scalar_tac)]
    rfl
  · -- The header is complete and within limits.
    subst index_mut_back_post
    have hfix' : ¬(d.header_len.val < 16 ∧ b.val ≠ Spec.Vdp1.fixed.getD d.header_len.val 0) := by
      rintro ⟨h16, hne⟩
      subst b1_post
      simp_all
    have hfull : d.header_len.val + 1 = 144 := by scalar_tac
    have hsnoc := headerBytes_snoc_full d b hfull
    have hwl : Spec.Vdp1.withinLimits (absLimits d.limits)
        (Spec.Vdp1.Header.decode ((d.header_bytes.set d.header_len b).val.map (·.val))) = true := by
      rw [withinLimits_eq d.limits _ h h_post h_post1 h_post2 h_post3]
      subst b2_post
      simp_all
    have habs := absControl_done d b i h (by scalar_tac) hfull
    refine ⟨wf_done d _ i h wf hlt (by scalar_tac) ⟨h_post, h_post1, h_post2, h_post3⟩ hwl, ?_⟩
    rw [headerStep_eq, hlen, if_neg hfix', if_pos (by simp; omega), hsnoc, if_pos hwl]
    simp only [absStep, habs, hsnoc, headerOf_decode h _ ⟨h_post, h_post1, h_post2, h_post3⟩]
  · -- The header exceeds the caller's limits.
    subst index_mut_back_post
    have hfix' : ¬(d.header_len.val < 16 ∧ b.val ≠ Spec.Vdp1.fixed.getD d.header_len.val 0) := by
      rintro ⟨h16, hne⟩
      subst b1_post
      simp_all
    have hfull : d.header_len.val + 1 = 144 := by scalar_tac
    have hsnoc := headerBytes_snoc_full d b hfull
    have hwl : Spec.Vdp1.withinLimits (absLimits d.limits)
        (Spec.Vdp1.Header.decode ((d.header_bytes.set d.header_len b).val.map (·.val))) = false := by
      rw [withinLimits_eq d.limits _ h h_post h_post1 h_post2 h_post3]
      subst b2_post
      simp_all
    refine ⟨wf_bytes d _ wf hlt, ?_⟩
    rw [headerStep_eq, hlen, if_neg hfix', if_pos (by simp; omega), hsnoc, hwl]
    rfl
  · -- A fixed byte differs.
    have hfix : d.header_len.val < 16 ∧ b.val ≠ Spec.Vdp1.fixed.getD d.header_len.val 0 := by
      subst b1_post
      simp_all
    refine ⟨wf, ?_⟩
    rw [headerStep_eq, hlen, if_pos hfix, de_post]

/-! The payload step, split by phase as the Rust helpers are. -/

namespace Split
open Spec.Vdp1

def opcodeStep (c : Control) (b : Nat) : Except Spec.Vdp1.Error (Control × Option Event) :=
  if c.operations = c.header.operations then .error .operationCount
  else match kindOf? b with
    | none => .error .unknownOpcode
    | some k =>
        if c.previous = some k then .error .adjacentKind
        else .ok ({ c with phase := .length k [], previous := some k,
                           operations := c.operations + 1 }, none)

def completeStep (c : Control) (k : Spec.Kind) (n : Nat) : Except Spec.Vdp1.Error (Control × Option Event) :=
  if n = 0 then .error .zeroLength
  else if k ≠ .insert ∧ c.header.sourceLength - c.source < n then .error .sourceOverrun
  else if k ≠ .delete ∧ c.header.targetLength - c.target < n then .error .targetOverrun
  else if k = .insert ∧ c.header.payloadLength - c.payload < n then .error .payloadOverrun
  else .ok ({ c with phase := if k = .insert then .literal n else .opcode,
                     source := if k = .insert then c.source else c.source + n,
                     target := if k = .delete then c.target else c.target + n },
            some (.span ⟨k, n⟩))

def lengthStep (c : Control) (k : Spec.Kind) (bytes : List Nat) (b : Nat) :
    Except Spec.Vdp1.Error (Control × Option Event) :=
  if (bytes ++ [b]).length < 8 then .ok ({ c with phase := .length k (bytes ++ [b]) }, none)
  else completeStep c k (decodeU64 (bytes ++ [b]))

def literalStep (c : Control) (r b : Nat) : Except Spec.Vdp1.Error (Control × Option Event) :=
  .ok ({ c with phase := if r = 1 then .opcode else .literal (r - 1) }, some (.literal b))

theorem payloadStep_eq (c : Control) (b : Nat) :
    payloadStep c b =
      if c.payload = c.header.payloadLength then .error .payloadOverrun
      else match c.phase with
        | .opcode => opcodeStep { c with payload := c.payload + 1 } b
        | .length k bytes => lengthStep { c with payload := c.payload + 1 } k bytes b
        | .literal r => literalStep { c with payload := c.payload + 1 } r b := by
  unfold payloadStep opcodeStep lengthStep completeStep literalStep
  rcases c with ⟨hb, h, phase, prev, ops, src, tgt, pay⟩
  cases phase <;> rfl

end Split

@[simp] theorem absControl_phase (d : vdp1.Decoder) : (absControl d).phase = absPhase d.phase := rfl
@[simp] theorem absControl_previous (d : vdp1.Decoder) :
    (absControl d).previous = d.previous.map absKind := rfl
@[simp] theorem absControl_operations (d : vdp1.Decoder) :
    (absControl d).operations = d.operations.val := rfl
@[simp] theorem absControl_source (d : vdp1.Decoder) : (absControl d).source = d.source.val := rfl
@[simp] theorem absControl_target (d : vdp1.Decoder) : (absControl d).target = d.target.val := rfl
@[simp] theorem absControl_payload (d : vdp1.Decoder) : (absControl d).payload = d.payload.val := rfl

theorem wf_full {d : vdp1.Decoder} (wf : Wf d) (hfull : d.header_len.val = 144) :
    (absControl d).header.sourceLength = d.header.source_length.val ∧
    (absControl d).header.targetLength = d.header.target_length.val ∧
    (absControl d).header.operations = d.header.operations.val ∧
    (absControl d).header.payloadLength = d.header.payload_length.val ∧
    Spec.Vdp1.withinLimits (absLimits d.limits) (absControl d).header = true ∧
    d.operations.val ≤ d.header.operations.val ∧ d.source.val ≤ d.header.source_length.val ∧
    d.target.val ≤ d.header.target_length.val ∧ d.payload.val ≤ d.header.payload_length.val :=
  wf.2.2.1 hfull

theorem opcode_byte_spec (d : vdp1.Decoder) (b : U8) (wf : Wf d) (hfull : d.header_len.val = 144) :
    vdp1.opcode_byte d b ⦃ r d' => d'.limits = d.limits ∧
      match r with
      | .Ok s => Wf d' ∧ Split.opcodeStep (absControl d) b.val = .ok (absControl d', absStep b d' s)
      | .Err e => Wf d' ∧ Split.opcodeStep (absControl d) b.val = .error (absDecodeError e) ⦄ := by
  obtain ⟨hs, ht, ho, hp, hwl, hops, hsrc, htgt, hpay⟩ := wf_full wf hfull
  unfold vdp1.opcode_byte
  step*
  · -- The declared operation count is exhausted.
    refine ⟨wf, ?_⟩
    simp only [Split.opcodeStep]
    rw [if_pos (by rw [ho, absControl_operations]; scalar_tac)]
    rfl
  all_goals
    have hne : (absControl d).operations ≠ (absControl d).header.operations := by
      rw [ho, absControl_operations]; intro e; apply ‹¬d.operations = d.header.operations›
      exact UScalar.eq_of_val_eq e
  · -- Unknown opcode.
    subst ‹o = none›
    refine ⟨wf, ?_⟩
    simp only [Split.opcodeStep, if_neg hne, ← o_post, Option.map_none]
    rfl
  · -- The same opcode again.
    subst ‹o = some k›
    simp only [Option.map_some] at o_post
    have hprev : (absControl d).previous = some (absKind k) := by
      subst b1_post; simp_all
    refine ⟨wf, ?_⟩
    simp only [Split.opcodeStep, if_neg hne, ← o_post, if_pos hprev]
    rfl
  · -- An accepted opcode.
    subst ‹o = some k›
    simp only [Option.map_some] at o_post
    have hprev : ¬(absControl d).previous = some (absKind k) := by
      subst b1_post; simp_all
    refine ⟨?_, ?_⟩
    · obtain ⟨h1, h2, h3, -, -⟩ := wf
      refine ⟨h1, fun h => by simp at h; omega, fun _ => ?_, ?_, ?_⟩
      · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h3 hfull
        refine ⟨a1, a2, a3, a4, a5, ?_, a7, a8, a9⟩
        simp only
        have : d.operations.val ≠ d.header.operations.val := fun e => ‹¬d.operations = d.header.operations›
          (UScalar.eq_of_val_eq e)
        scalar_tac
      · intro k' bytes count e
        simp only [vdiff_contracts.vdp1.Phase.Length.injEq] at e
        obtain ⟨-, -, rfl⟩ := e
        simp
      · intro r e
        simp at e
    · simp only [Split.opcodeStep, if_neg hne, ← o_post, if_neg hprev]
      simp only [absStep, Except.ok.injEq, Prod.mk.injEq, and_true]
      simp only [absControl, absPhase, Array.repeat_val, Option.map_some]
      congr 1
      scalar_tac

theorem u64_cast_usize_val (n : U64) (l : Usize) (h : n.val ≤ l.val) :
    (UScalar.cast .Usize n).val = n.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := l.hBounds
  rcases System.Platform.numBits_eq with e | e <;> (simp_all [UScalarTy.numBits]; try omega)

theorem check_length_spec (d : vdp1.Decoder) (k : vdiff_contracts.span.Kind) (n : U64) (wf : Wf d)
    (hfull : d.header_len.val = 144) :
    vdp1.check_length d k n ⦃ r => match r with
      | .Ok _ => n.val ≠ 0 ∧
          ¬(absKind k ≠ .insert ∧ (absControl d).header.sourceLength - (absControl d).source < n.val) ∧
          ¬(absKind k ≠ .delete ∧ (absControl d).header.targetLength - (absControl d).target < n.val) ∧
          ¬(absKind k = .insert ∧ (absControl d).header.payloadLength - (absControl d).payload < n.val)
      | .Err e => Split.completeStep (absControl d) (absKind k) n.val = .error (absDecodeError e) ⦄ := by
  obtain ⟨hs, ht, ho, hp, hwl, hops, hsrc, htgt, hpay⟩ := wf_full wf hfull
  unfold vdp1.check_length
  step* <;> cases k <;> simp_all [Split.completeStep, absKind, absDecodeError]

theorem wf_update (d : vdp1.Decoder) (ph : vdiff_contracts.vdp1.Phase)
    (pr : Option vdiff_contracts.span.Kind) (o s tg p : U64) (wf : Wf d) (hfull : d.header_len.val = 144)
    (ho : o.val ≤ d.header.operations.val) (hs : s.val ≤ d.header.source_length.val)
    (ht : tg.val ≤ d.header.target_length.val) (hp : p.val ≤ d.header.payload_length.val)
    (hlen : ∀ k bytes count, ph = .Length k bytes count → count.val < 8)
    (hlit : ∀ r, ph = .Literal r → 1 ≤ r.val) :
    Wf { d with phase := ph, previous := pr, operations := o, source := s, target := tg, payload := p } := by
  obtain ⟨h1, -, h3, -, -⟩ := wf
  obtain ⟨a1, a2, a3, a4, a5, -, -, -, -⟩ := h3 hfull
  refine ⟨h1, fun h => by simp at h; omega, fun _ => ?_, hlen, hlit⟩
  exact ⟨a1, a2, a3, a4, a5, ho, hs, ht, hp⟩

theorem complete_spec (d : vdp1.Decoder) (k : vdiff_contracts.span.Kind) (n : U64) (wf : Wf d)
    (hfull : d.header_len.val = 144) :
    vdp1.complete d k n ⦃ r d' => d'.limits = d.limits ∧
      match r with
      | .Ok s => Wf d' ∧ ∃ sp, s = .Span sp ∧
          Split.completeStep (absControl d) (absKind k) n.val = .ok (absControl d', some (.span (absSpan sp)))
      | .Err e => Wf d' ∧ Split.completeStep (absControl d) (absKind k) n.val = .error (absDecodeError e) ⦄ := by
  obtain ⟨hs, ht, ho, hp, hwl, hops, hsrc, htgt, hpay⟩ := wf_full wf hfull
  unfold vdp1.complete
  apply WP.spec_bind (check_length_spec d k n wf hfull)
  rintro r hr
  cases r with
  | Err e => simpa [wf] using hr
  | Ok u =>
    obtain ⟨hn0, hsrcok, htgtok, hpayok⟩ := hr
    simp only [absControl_source, absControl_target, absControl_payload, hs, ht, hp] at hsrcok htgtok hpayok
    have hl := hwl
    simp only [Spec.Vdp1.withinLimits, absLimits, Bool.and_eq_true, decide_eq_true_eq, hs, ht] at hl
    cases k <;> simp [vdp1.consumes_source, vdp1.produces_target, vdp1.is_insert] <;> step*
    all_goals first
      | (simp [absKind] at hsrcok htgtok; scalar_tac)
      | skip
    all_goals
      simp only [absKind] at hsrcok htgtok hpayok
      have hn : n.val ≤ (d.limits.source).val ∨ n.val ≤ (d.limits.target).val := by
        first
          | (left; simp at hsrcok; scalar_tac)
          | (right; simp at htgtok; scalar_tac)
      have hcast : i2.val = n.val := by
        rw [i2_post]
        rcases hn with hn | hn
        · exact u64_cast_usize_val n _ hn
        · exact u64_cast_usize_val n _ hn
      refine ⟨wf_update d _ _ _ _ _ _ wf hfull hops (by simp at hsrcok ⊢; scalar_tac)
        (by simp at htgtok ⊢; scalar_tac) hpay (by simp)
        (by first | (simp; done) | (simp; scalar_tac)), _, rfl, ?_⟩
      simp only [Split.completeStep, absKind, absControl_source, absControl_target, absControl_payload,
        hs, ht, hp]
      simp at hsrcok htgtok hpayok
      split_ifs <;> first | (exfalso; scalar_tac) | skip
      simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq, Spec.Vdp1.Event.span.injEq]
      refine ⟨?_, ?_⟩
      · simp only [absControl, absPhase]
        simp_all
      · simp [absSpan, absKind, hcast]

theorem length_byte_spec (d : vdp1.Decoder) (k : vdiff_contracts.span.Kind)
    (bytes : Std.Array U8 8#usize) (count : Usize) (b : U8) (wf : Wf d)
    (hfull : d.header_len.val = 144) (hc : count.val < 8) :
    vdp1.length_byte d k bytes count b ⦃ r d' => d'.limits = d.limits ∧
      match r with
      | .Ok s => Wf d' ∧ Split.lengthStep (absControl d) (absKind k)
          ((bytes.val.take count.val).map (·.val)) b.val = .ok (absControl d', absStep b d' s)
      | .Err e => Wf d' ∧ Split.lengthStep (absControl d) (absKind k)
          ((bytes.val.take count.val).map (·.val)) b.val = .error (absDecodeError e) ⦄ := by
  obtain ⟨hs, ht, ho, hp, hwl, hops, hsrc, htgt, hpay⟩ := wf_full wf hfull
  have hsnoc : ((bytes.set count b).val.take (count.val + 1)).map (·.val) =
      (bytes.val.take count.val).map (·.val) ++ [b.val] := by
    rw [Array.set_val_eq, set_take_succ _ _ _ (by simp; omega)]
    simp
  unfold vdp1.length_byte
  step*
  · -- Another length byte.
    subst index_mut_back_post
    refine ⟨wf_update d _ _ _ _ _ _ wf hfull hops hsrc htgt hpay
      (by intro k' bytes' count' e; simp at e; obtain ⟨-, -, rfl⟩ := e; scalar_tac) (by simp), ?_⟩
    simp only [Split.lengthStep, List.length_append, List.length_map, List.length_take,
      List.length_singleton]
    rw [if_pos (by simp; scalar_tac)]
    simp only [absStep, Except.ok.injEq, Prod.mk.injEq, and_true]
    simp only [absControl, absPhase, i_post, hsnoc]
  · -- The length is complete.
    subst index_mut_back_post
    have h7 : count.val = 7 := by scalar_tac
    have hdec : i1.val = decodeU64 ((bytes.val.take count.val).map (·.val) ++ [b.val]) := by
      rw [i1_post, ← hsnoc, h7, s_post, Array.val_to_slice, List.drop_zero]
    have hcall := complete_spec d k i1 wf hfull
    apply spec_mono hcall
    rintro ⟨r, d'⟩ ⟨hlim, hr⟩
    refine ⟨hlim, ?_⟩
    have hlen : ¬((bytes.val.take count.val).map (·.val) ++ [b.val]).length < 8 := by simp; omega
    cases r with
    | Ok s =>
      obtain ⟨hwf, sp, rfl, heq⟩ := hr
      refine ⟨hwf, ?_⟩
      simp only [Split.lengthStep, if_neg hlen, ← hdec, heq, absStep]
    | Err e =>
      simp only [Split.lengthStep, if_neg hlen, ← hdec]
      exact hr

theorem literal_byte_spec (d : vdp1.Decoder) (r : U64) (b : U8) (wf : Wf d)
    (hfull : d.header_len.val = 144) (hr : 1 ≤ r.val) :
    vdp1.literal_byte d r ⦃ s d' => d'.limits = d.limits ∧ s = .Literal ∧ Wf d' ∧
      Split.literalStep (absControl d) r.val b.val = .ok (absControl d', absStep b d' s) ⦄ := by
  obtain ⟨hs, ht, ho, hp, hwl, hops, hsrc, htgt, hpay⟩ := wf_full wf hfull
  unfold vdp1.literal_byte
  step*
  · refine ⟨wf_update d _ _ _ _ _ _ wf hfull hops hsrc htgt hpay (by simp) (by simp), ?_⟩
    simp only [Split.literalStep, absStep]
    rw [if_pos (by scalar_tac)]
    rfl
  · refine ⟨wf_update d _ _ _ _ _ _ wf hfull hops hsrc htgt hpay (by simp)
      (by intro r' e; simp at e; subst e; scalar_tac), ?_⟩
    simp only [Split.literalStep, absStep]
    rw [if_neg (by scalar_tac)]
    simp only [absControl, absPhase, i_post]

theorem payload_byte_spec (d : vdp1.Decoder) (b : U8) (wf : Wf d) (hfull : d.header_len.val = 144) :
    vdp1.payload_byte d b ⦃ r d' => d'.limits = d.limits ∧
      match r with
      | .Ok s => Wf d' ∧ Spec.Vdp1.payloadStep (absControl d) b.val = .ok (absControl d', absStep b d' s)
      | .Err e => Wf d' ∧ Spec.Vdp1.payloadStep (absControl d) b.val = .error (absDecodeError e) ⦄ := by
  obtain ⟨hs, ht, ho, hp, hwl, hops, hsrc, htgt, hpay⟩ := wf_full wf hfull
  rw [Split.payloadStep_eq]
  unfold vdp1.payload_byte
  split
  · rename_i hfullpay
    rw [if_pos (by rw [hp, absControl_payload, hfullpay])]
    simp [WP.spec_ok, uncurry', absDecodeError, wf]
  · rename_i hroom
    have hroom' : d.payload.val ≠ d.header.payload_length.val := fun e => hroom (UScalar.eq_of_val_eq e)
    rw [if_neg (by rw [hp, absControl_payload]; exact hroom')]
    step as ⟨i, i_post⟩
    have hwf : Wf { d with payload := i } := by
      have := wf_update d d.phase d.previous d.operations d.source d.target i wf hfull hops hsrc htgt
        (by scalar_tac) wf.2.2.2.1 wf.2.2.2.2
      simpa using this
    have habs : absControl { d with payload := i } =
        { absControl d with payload := (absControl d).payload + 1 } := by
      simp only [absControl, i_post]
    have hlen8 := wf.2.2.2.1
    have hlit := wf.2.2.2.2
    rw [absControl_phase]
    rcases d with ⟨lim, hb, hl, hdr, phase, prev, ops, src, tgt, pay⟩
    cases phase with
    | Opcode =>
      have := opcode_byte_spec _ b hwf hfull
      rw [habs] at this
      exact this
    | Length k bytes count =>
      have := length_byte_spec _ k bytes count b hwf hfull (hlen8 k bytes count rfl)
      rw [habs] at this
      exact this
    | Literal r =>
      have := literal_byte_spec _ r b hwf hfull (hlit r rfl)
      rw [habs] at this
      apply WP.spec_bind this
      rintro ⟨s, d'⟩ ⟨hlim, rfl, hwf', heq⟩
      step*
      exact ⟨hlim, hwf', heq⟩

theorem step_spec (d : vdp1.Decoder) (b : U8) (wf : Wf d) :
    vdp1.step d b ⦃ r d' => d'.limits = d.limits ∧
      match r with
      | .Ok s => Wf d' ∧ Spec.Vdp1.step (absLimits d.limits) (absControl d) b.val =
          .ok (absControl d', absStep b d' s)
      | .Err e => Wf d' ∧ Spec.Vdp1.step (absLimits d.limits) (absControl d) b.val = .error (absDecodeError e) ⦄ := by
  have hlen := absControl_headerBytes_length d wf
  unfold vdp1.step Spec.Vdp1.step
  rw [hlen]
  split
  · rename_i h
    rw [if_pos (by scalar_tac)]
    exact header_byte_spec d b wf (by scalar_tac)
  · rename_i h
    rw [if_neg (by scalar_tac)]
    exact payload_byte_spec d b wf (by have := wf.1; scalar_tac)

theorem step_literal_event (d : vdp1.Decoder) (r : U64) (b : Nat) (wf : Wf d)
    (hph : d.phase = .Literal r) {c' : Spec.Vdp1.Control} {ev : Option Spec.Vdp1.Event}
    (h : Spec.Vdp1.step (absLimits d.limits) (absControl d) b = .ok (c', ev)) :
    ev = some (.literal b) := by
  have hfull : d.header_len.val = 144 := by
    by_contra hne
    have := (wf.2.1 (by have := wf.1; omega)).1
    rw [hph] at this; cases this
  have hlen := absControl_headerBytes_length d wf
  simp only [Spec.Vdp1.step, hlen, hfull, Nat.lt_irrefl, if_false, Split.payloadStep_eq] at h
  split at h
  · cases h
  · simp only [absControl_phase, hph, absPhase, Split.literalStep, Except.ok.injEq,
      Prod.mk.injEq] at h
    exact h.2.symm

theorem take_drop_succ {α} (l : List α) (i k : Nat) (hi : i < l.length) (hk : i < k) :
    (l.drop i).take (k - i) = l[i] :: (l.drop (i + 1)).take (k - (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi, show k - i = (k - (i + 1)) + 1 by omega, List.take_succ_cons]

theorem run_cons_ok {limits : Spec.Vdp1.Limits} {c c₁ : Spec.Vdp1.Control} {b : Nat}
    {ev : Option Spec.Vdp1.Event} (bs : List Nat) (h : Spec.Vdp1.step limits c b = .ok (c₁, ev)) :
    Spec.Vdp1.run limits c (b :: bs) =
      match Spec.Vdp1.run limits c₁ bs with
      | .error e => .error e
      | .ok (c₂, evs) => .ok (c₂, ev.toList ++ evs) := by
  simp only [Spec.Vdp1.run, h]
  rcases Spec.Vdp1.run limits c₁ bs with _ | ⟨_, _⟩ <;> rfl

theorem run_cons_error {limits : Spec.Vdp1.Limits} {c : Spec.Vdp1.Control} {b : Nat} {e : Spec.Vdp1.Error}
    (bs : List Nat) (h : Spec.Vdp1.step limits c b = .error e) :
    Spec.Vdp1.run limits c (b :: bs) = .error e := by
  simp only [Spec.Vdp1.run, h]

@[step] theorem step_spec' (d : vdp1.Decoder) (b : U8) (wf : Wf d) :
    vdp1.step d b ⦃ r d' => d'.limits = d.limits ∧
      match r with
      | .Ok s => Wf d' ∧ Spec.Vdp1.step (absLimits d.limits) (absControl d) b.val =
          .ok (absControl d', absStep b d' s)
      | .Err e => Wf d' ∧ Spec.Vdp1.step (absLimits d.limits) (absControl d) b.val = .error (absDecodeError e) ⦄ :=
  step_spec d b wf

theorem literal_run_loop_spec (d : vdp1.Decoder) (chunk : Slice U8) (start i : Usize) (wf : Wf d)
    (hsi : start.val < i.val) (hi : i.val ≤ chunk.length) :
    vdp1.literal_run_loop d chunk start i ⦃ r d' => d'.limits = d.limits ∧
      match r with
      | .Ok (k, ev) => Wf d' ∧ i.val ≤ k.val ∧ k.val ≤ chunk.length ∧
          (∃ len : Usize, ev = some (.Literal start len) ∧ len.val = k.val - start.val) ∧
          Spec.Vdp1.run (absLimits d.limits) (absControl d)
              (((chunk.val.drop i.val).take (k.val - i.val)).map (·.val)) =
            .ok (absControl d', ((chunk.val.drop i.val).take (k.val - i.val)).map fun b => .literal b.val)
      | .Err e => Wf d' ∧ ∃ k, i.val ≤ k ∧ k ≤ chunk.length ∧
          Spec.Vdp1.run (absLimits d.limits) (absControl d)
              (((chunk.val.drop i.val).take (k - i.val)).map (·.val)) = .error (absDecodeError e) ⦄ := by
  unfold vdp1.literal_run_loop
  dsimp only
  split
  · rename_i hlt
    have hlt' : i.val < chunk.val.length := by scalar_tac
    step as ⟨b, b_post⟩
    split
    · rename_i hb
      obtain ⟨rr, hph⟩ : ∃ rr, d.phase = .Literal rr := by
        rcases hph : d.phase with _ | _ | rr
        all_goals simp_all
      step as ⟨x, x_post⟩
      apply WP.spec_bind (step_spec d x wf)
      rintro ⟨res, d1⟩ ⟨hlim1, hres⟩
      cases res with
      | Err e =>
        step*
        refine ⟨hlim1, hres.1, i.val + 1, by omega, by scalar_tac, ?_⟩
        rw [take_drop_succ _ _ _ hlt' (by omega), List.map_cons, ← x_post]
        exact run_cons_error _ hres.2
      | Ok s =>
        obtain ⟨hwf1, hstep⟩ := hres
        have hev := step_literal_event d rr x.val wf hph hstep
        step as ⟨i3, i3_post⟩
        apply spec_mono (literal_run_loop_spec d1 chunk start i3 hwf1 (by scalar_tac) (by scalar_tac))
        rintro ⟨res2, d'⟩ ⟨hlim2, hres2⟩
        refine ⟨by rw [hlim2, hlim1], ?_⟩
        rw [hlim1] at hres2
        rcases res2 with ⟨k, ev⟩ | e
        · obtain ⟨hwf', hk1, hk2, hlen, hrun⟩ := hres2
          refine ⟨hwf', by scalar_tac, hk2, hlen, ?_⟩
          rw [i3_post] at hrun
          rw [take_drop_succ _ _ _ hlt' (by scalar_tac), List.map_cons, List.map_cons, ← x_post,
            run_cons_ok _ hstep, hrun, hev]
          rfl
        · obtain ⟨hwf', k, hk1, hk2, hrun⟩ := hres2
          refine ⟨hwf', k, by scalar_tac, hk2, ?_⟩
          rw [i3_post] at hrun
          rw [take_drop_succ _ _ _ hlt' (by scalar_tac), List.map_cons, ← x_post,
            run_cons_ok _ hstep, hrun]
    · step*
      refine ⟨wf, le_refl _, hi, ⟨_, rfl, by scalar_tac⟩, ?_⟩
      simp [Spec.Vdp1.run]
  · step*
    refine ⟨wf, le_refl _, hi, ⟨_, rfl, by scalar_tac⟩, ?_⟩
    simp [Spec.Vdp1.run]
termination_by chunk.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem step_header_event {limits : Spec.Vdp1.Limits} {c c' : Spec.Vdp1.Control} {b : Nat}
    {h : Spec.Vdp1.Header} (hs : Spec.Vdp1.step limits c b = .ok (c', some (.header h))) :
    c'.headerBytes.length = 144 ∧ h = c'.header := by
  unfold Spec.Vdp1.step at hs
  split at hs
  · unfold Spec.Vdp1.headerStep at hs
    dsimp only at hs
    repeat' split at hs
    all_goals first
      | (simp at hs; done)
      | (simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq, Spec.Vdp1.Event.header.injEq] at hs
         rw [← hs.1]; exact ⟨by assumption, hs.2.symm⟩)
  · rw [Split.payloadStep_eq] at hs
    unfold Split.opcodeStep Split.lengthStep Split.completeStep Split.literalStep at hs
    repeat' split at hs
    all_goals simp at hs

theorem next_loop_spec (d : vdp1.Decoder) (chunk : Slice U8) (i : Usize) (wf : Wf d)
    (hi : i.val ≤ chunk.length) :
    vdp1.next_at_loop d chunk i ⦃ r d' => d'.limits = d.limits ∧
      match r with
      | .Ok (k, ev) => Wf d' ∧ i.val ≤ k.val ∧ k.val ≤ chunk.length ∧
          (i.val < chunk.length → i.val < k.val) ∧ (ev = none → k.val = chunk.length) ∧
          EventShape i.val k.val d' ev ∧
          Spec.Vdp1.run (absLimits d.limits) (absControl d)
              (((chunk.val.drop i.val).take (k.val - i.val)).map (·.val)) =
            .ok (absControl d', absEvents chunk.val d' ev)
      | .Err e => Wf d' ∧ ∃ k, i.val ≤ k ∧ k ≤ chunk.length ∧
          Spec.Vdp1.run (absLimits d.limits) (absControl d)
              (((chunk.val.drop i.val).take (k - i.val)).map (·.val)) = .error (absDecodeError e) ⦄ := by
  unfold vdp1.next_at_loop
  dsimp only
  split
  · rename_i hlt
    have hlt' : i.val < chunk.val.length := by scalar_tac
    step as ⟨x, x_post⟩
    apply WP.spec_bind (step_spec d x wf)
    rintro ⟨res, d1⟩ ⟨hlim1, hres⟩
    cases res with
    | Err e =>
      step*
      refine ⟨hlim1, hres.1, i.val + 1, by omega, by scalar_tac, ?_⟩
      rw [take_drop_succ _ _ _ hlt' (by omega), List.map_cons, ← x_post]
      exact run_cons_error _ hres.2
    | Ok s =>
      obtain ⟨hwf1, hstep⟩ := hres
      have hone : ∀ k : Nat, k = i.val + 1 →
          ((chunk.val.drop i.val).take (k - i.val)).map (·.val) = [x.val] := by
        rintro k rfl
        rw [take_drop_succ _ _ _ hlt' (by omega), show i.val + 1 - (i.val + 1) = 0 by omega,
          List.take_zero, ← x_post]
        rfl
      cases s with
      | Nothing =>
        step as ⟨i3, i3_post⟩
        apply spec_mono (next_loop_spec d1 chunk i3 hwf1 (by scalar_tac))
        rintro ⟨res2, d'⟩ ⟨hlim2, hres2⟩
        refine ⟨by rw [hlim2, hlim1], ?_⟩
        rw [hlim1] at hres2
        rcases res2 with ⟨k, ev⟩ | e
        · obtain ⟨hwf', hk1, hk2, -, hnone, hshape, hrun⟩ := hres2
          refine ⟨hwf', by scalar_tac, hk2, fun _ => by scalar_tac, hnone, ?_, ?_⟩
          · rcases ev with _ | ⟨_⟩ | ⟨_⟩ | ⟨start, len⟩
            · trivial
            · exact hshape
            · trivial
            · exact ⟨by simp only [EventShape] at hshape; scalar_tac, hshape.2⟩
          rw [i3_post] at hrun
          rw [take_drop_succ _ _ _ hlt' (by scalar_tac), List.map_cons, ← x_post,
            run_cons_ok _ hstep, hrun]
          rfl
        · obtain ⟨hwf', k, hk1, hk2, hrun⟩ := hres2
          refine ⟨hwf', k, by scalar_tac, hk2, ?_⟩
          rw [i3_post] at hrun
          rw [take_drop_succ _ _ _ hlt' (by scalar_tac), List.map_cons, ← x_post,
            run_cons_ok _ hstep, hrun]
      | Header h =>
        step*
        obtain ⟨h144, hhdr⟩ := step_header_event (c' := absControl d1) (h := headerOf h d1.header_bytes)
          (by rw [hstep]; rfl)
        rw [absControl_headerBytes_length d1 hwf1] at h144
        refine ⟨hlim1, hwf1, by scalar_tac, by scalar_tac, fun _ => by scalar_tac, by simp, ⟨h144, hhdr⟩, ?_⟩
        rw [hone _ (by scalar_tac), run_cons_ok _ hstep]
        simp [Spec.Vdp1.run, absStep, absEvents, absEvent]
      | Span sp =>
        step*
        refine ⟨hlim1, hwf1, by scalar_tac, by scalar_tac, fun _ => by scalar_tac, by simp, trivial, ?_⟩
        rw [hone _ (by scalar_tac), run_cons_ok _ hstep]
        simp [Spec.Vdp1.run, absStep, absEvents, absEvent]
      | Literal =>
        unfold vdp1.literal_run
        step as ⟨i3, i3_post⟩
        apply spec_mono (literal_run_loop_spec d1 chunk i i3 hwf1 (by scalar_tac) (by scalar_tac))
        rintro ⟨res2, d'⟩ ⟨hlim2, hres2⟩
        refine ⟨by rw [hlim2, hlim1], ?_⟩
        rw [hlim1] at hres2
        rcases res2 with ⟨k, ev⟩ | e
        · obtain ⟨hwf', hk1, hk2, ⟨len, rfl, hlen⟩, hrun⟩ := hres2
          refine ⟨hwf', by scalar_tac, hk2, fun _ => by scalar_tac, by simp,
            ⟨le_refl _, by scalar_tac⟩, ?_⟩
          rw [i3_post] at hrun
          rw [take_drop_succ _ _ _ hlt' (by scalar_tac), List.map_cons, ← x_post,
            run_cons_ok _ hstep, hrun]
          simp only [absEvents, absEvent, absStep, hlen, Option.toList_some, List.singleton_append,
            Except.ok.injEq, Prod.mk.injEq, true_and]
          rw [take_drop_succ _ _ _ hlt' (by scalar_tac), List.map_cons, ← x_post]
        · obtain ⟨hwf', k, hk1, hk2, hrun⟩ := hres2
          refine ⟨hwf', k, by scalar_tac, hk2, ?_⟩
          rw [i3_post] at hrun
          rw [take_drop_succ _ _ _ hlt' (by scalar_tac), List.map_cons, ← x_post,
            run_cons_ok _ hstep, hrun]
  · step*
    refine ⟨wf, le_refl _, hi, fun h => by scalar_tac, fun _ => by scalar_tac, trivial, ?_⟩
    simp [Spec.Vdp1.run, absEvents]
termination_by chunk.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- The streaming decoder refines the specification's byte machine: a call
    consumes a prefix of the chunk (at least one byte of a nonempty chunk, all of
    it when no event is reported) and equals `run` over exactly that prefix; an
    error is the error `run` reports on some prefix. -/
@[step] theorem next_refines (d : vdp1.Decoder) (chunk : Slice U8) (wf : Wf d) :
    vdp1.next d chunk ⦃ r d' => d'.limits = d.limits ∧
      match r with
      | .Ok (k, ev) => Wf d' ∧ k.val ≤ chunk.length ∧ (0 < chunk.length → 0 < k.val) ∧
          (ev = none → k.val = chunk.length) ∧ EventShape 0 k.val d' ev ∧
          Spec.Vdp1.run (absLimits d.limits) (absControl d) ((chunk.val.take k.val).map (·.val)) =
            .ok (absControl d', absEvents chunk.val d' ev)
      | .Err e => Wf d' ∧ ∃ k, k ≤ chunk.length ∧
          Spec.Vdp1.run (absLimits d.limits) (absControl d) ((chunk.val.take k).map (·.val)) =
            .error (absDecodeError e) ⦄ := by
  unfold vdp1.next vdp1.next_at
  apply spec_mono (next_loop_spec d chunk 0#usize wf (by simp))
  rintro ⟨r, d'⟩ ⟨hlim, hr⟩
  refine ⟨hlim, ?_⟩
  have h0 : (0#usize : Usize).val = 0 := rfl
  rcases r with ⟨k, ev⟩ | e
  · obtain ⟨hwf, -, hk, hpos, hnone, hshape, hrun⟩ := hr
    simp only [h0, List.drop_zero, Nat.sub_zero] at hpos hrun hshape
    exact ⟨hwf, hk, hpos, hnone, hshape, hrun⟩
  · obtain ⟨hwf, k, -, hk, hrun⟩ := hr
    simp only [h0, List.drop_zero, Nat.sub_zero] at hrun
    exact ⟨hwf, k, hk, hrun⟩

@[step] theorem finish_refines (d : vdp1.Decoder) (wf : Wf d) :
    vdp1.finish d ⦃ r => (match r with
      | .Ok () => .ok ()
      | .Err e => .error (absDecodeError e)) = Spec.Vdp1.finish (absControl d) ⦄ := by
  have hlen := absControl_headerBytes_length d wf
  unfold vdp1.finish Spec.Vdp1.finish
  rw [hlen]
  by_cases hshort : d.header_len.val < 144
  · rw [if_pos (by scalar_tac), if_pos (Or.inl hshort)]
    simp [absDecodeError]
  · have hfull : d.header_len.val = 144 := by have := wf.1; omega
    obtain ⟨hs, ht, ho, hp, -, -, -, -, -⟩ := wf_full wf hfull
    rw [if_neg (by scalar_tac)]
    rcases hph : d.phase with _ | ⟨k, bytes, count⟩ | r
    · simp only [absControl_phase, hph, absPhase, hs, ht, ho, hp, absControl_payload,
        absControl_operations, absControl_source, absControl_target]
      step* <;> (try simp only [absDecodeError]) <;> split_ifs <;> first | rfl | (exfalso; scalar_tac)
    · simp [absControl_phase, hph, absPhase, absDecodeError]
    · simp [absControl_phase, hph, absPhase, absDecodeError]

/-- The header bytes; once the header is complete they are the abstracted ones,
    from which the header event's digests are read. -/
@[step] theorem header_bytes_spec (d : vdp1.Decoder) :
    vdp1.header_bytes d ⦃ s => d.header_len.val = 144 → s.val.map (·.val) = (absControl d).headerBytes ⦄ := by
  unfold vdp1.header_bytes
  simp only [WP.spec_ok]
  intro h
  simp only [absControl, h]
  rw [List.take_of_length_le (by simp)]

@[step] theorem decoder_spec (limits : vdiff_contracts.vdp1.Limits) :
    vdp1.decoder limits ⦃ d => d.limits = limits ∧ Wf d ∧ absControl d = Spec.Vdp1.Control.initial ⦄ := by
  unfold vdp1.decoder
  simp only [WP.spec_ok]
  refine ⟨by trivial, ?_, ?_⟩
  · refine ⟨by simp, fun _ => ⟨rfl, by simp, by simp, by simp, by simp⟩, fun h => by simp at h, ?_, ?_⟩
    · intro k bytes count e; cases e
    · intro r e; cases e
  · simp [absControl, absPhase, Spec.Vdp1.Control.initial]

/-- A latched stream returns its first error again and does not move. -/
@[step] theorem stream_next_latched (s : vdp1.Stream) (chunk : Slice U8)
    (e : vdiff_contracts.vdp1.DecodeError) (h : s.failed = some e) :
    vdp1.stream_next s chunk ⦃ r s' => r = .Err e ∧ s' = s ⦄ := by
  unfold vdp1.stream_next
  rw [h]
  simp [WP.spec_ok]

/-- A latched stream reports its first error at end of input. -/
@[step] theorem stream_finish_latched (s : vdp1.Stream) (e : vdiff_contracts.vdp1.DecodeError)
    (h : s.failed = some e) :
    vdp1.stream_finish s ⦃ r => r = .Err e ⦄ := by
  unfold vdp1.stream_finish
  rw [h]
  simp [WP.spec_ok]

/-- Both latched claims: the stream repeats the error for `next` and for `finish`. -/
theorem stream_latched (s : vdp1.Stream) (chunk : Slice U8) (e : vdiff_contracts.vdp1.DecodeError)
    (h : s.failed = some e) :
    vdp1.stream_next s chunk ⦃ r s' => r = .Err e ∧ s' = s ⦄ ∧
      vdp1.stream_finish s ⦃ r => r = .Err e ⦄ :=
  ⟨stream_next_latched s chunk e h, stream_finish_latched s e h⟩

/-- An unlatched stream refines the core `next`, and latches exactly the error
    the core reports. -/
@[step] theorem stream_next_refines (s : vdp1.Stream) (chunk : Slice U8) (wf : Wf s.decoder)
    (live : s.failed = none) :
    vdp1.stream_next s chunk ⦃ r s' => s'.decoder.limits = s.decoder.limits ∧
      (match r with
      | .Ok _ => s'.failed = none
      | .Err e => s'.failed = some e) ∧
      match r with
      | .Ok (k, ev) => Wf s'.decoder ∧ k.val ≤ chunk.length ∧ (0 < chunk.length → 0 < k.val) ∧
          (ev = none → k.val = chunk.length) ∧ EventShape 0 k.val s'.decoder ev ∧
          Spec.Vdp1.run (absLimits s.decoder.limits) (absControl s.decoder)
              ((chunk.val.take k.val).map (·.val)) =
            .ok (absControl s'.decoder, absEvents chunk.val s'.decoder ev)
      | .Err e => Wf s'.decoder ∧ ∃ k, k ≤ chunk.length ∧
          Spec.Vdp1.run (absLimits s.decoder.limits) (absControl s.decoder)
              ((chunk.val.take k).map (·.val)) = .error (absDecodeError e) ⦄ := by
  unfold vdp1.stream_next
  rw [live]
  dsimp only
  apply WP.spec_bind (next_refines s.decoder chunk wf)
  rintro ⟨r, d'⟩ ⟨hlim, hr⟩
  rcases r with ⟨k, ev⟩ | e
  · dsimp only at hr
    step*
  · dsimp only at hr
    step*

/-- At end of input an unlatched stream reports the core `finish` result. -/
@[step] theorem stream_finish_refines (s : vdp1.Stream) (wf : Wf s.decoder) (live : s.failed = none) :
    vdp1.stream_finish s ⦃ r => (match r with
      | .Ok () => .ok ()
      | .Err e => .error (absDecodeError e)) = Spec.Vdp1.finish (absControl s.decoder) ⦄ := by
  unfold vdp1.stream_finish
  rw [live]
  exact finish_refines s.decoder wf

/-- A new stream is unlatched, with the core initial decoder. -/
@[step] theorem stream_decoder_spec (limits : vdiff_contracts.vdp1.Limits) :
    vdp1.stream limits ⦃ s => s.failed = none ∧ s.decoder.limits = limits ∧ Wf s.decoder ∧
      absControl s.decoder = Spec.Vdp1.Control.initial ⦄ := by
  unfold vdp1.stream
  apply WP.spec_bind (decoder_spec limits)
  rintro d ⟨hlim, hwf, hinit⟩
  simp only [WP.spec_ok]
  exact ⟨trivial, hlim, hwf, hinit⟩

end VerifiedDiff.Refinement
