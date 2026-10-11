import VerifiedDiff.Refinement.Abstraction

/-! The reviewed M0, M1a and M1b claims as propositions. This module imports only
    the generated model, the specification and the abstraction functions, so
    later project modules cannot change how these statements elaborate. -/

open Aeneas Aeneas.Std Result WP VerifiedDiffRust
open VerifiedDiff.Refinement

namespace VerifiedDiff.Statements

def Refines : Prop :=
  ∀ (source : Slice U8) (program : vdiff_contracts.patch.PatchProgram) (out : Slice U8),
    apply.apply source program out
      ⦃ result buffer => (absResult (fun n => n.val) result, buffer.val) =
        VerifiedDiff.Spec.apply source.val program.literals.val
          (program.operations.val.map absOp) out.val ⦄

def Terminates : Prop :=
  ∀ (source : Slice U8) (program : vdiff_contracts.patch.PatchProgram) (out : Slice U8),
    apply.apply source program out ⦃ _ _ => True ⦄

def Success : Prop :=
  ∀ (source : Slice U8) (program : vdiff_contracts.patch.PatchProgram) (out : Slice U8)
    (target : List U8),
    VerifiedDiff.Spec.ProgramValid source.val program.literals.val
      (program.operations.val.map absOp) target →
    target.length ≤ out.length →
    apply.apply source program out
      ⦃ result buffer => absResult (fun n => n.val) result = .ok target.length ∧
        buffer.val = target ++ out.val.drop target.length ⦄

def Sound : Prop :=
  ∀ (source : Slice U8) (program : vdiff_contracts.patch.PatchProgram) (out : Slice U8),
    apply.apply source program out
      ⦃ result buffer => ∀ n, result = .Ok n →
        VerifiedDiff.Spec.ProgramValid source.val program.literals.val
          (program.operations.val.map absOp) (buffer.val.take n.val) ∧
        n.val ≤ out.length ∧ buffer.length = out.length ∧
        buffer.val.drop n.val = out.val.drop n.val ⦄

def NormalizeRefines : Prop :=
  ∀ spans : Slice vdiff_contracts.span.Span,
    normalize.normalize spans ⦃ result buffer =>
      absNormalized buffer result =
        VerifiedDiff.Spec.normalizeBounded Usize.max (spans.val.map absSpan) ∧
      buffer.length = spans.length ∧
      ∀ start, result = .Ok start → start.val ≤ spans.length ∧
        buffer.val.take start.val = spans.val.take start.val ⦄

def NormalizeTerminates : Prop :=
  ∀ spans : Slice vdiff_contracts.span.Span, normalize.normalize spans ⦃ _ _ => True ⦄

def NormalizeSuccess : Prop :=
  ∀ (spans : Slice vdiff_contracts.span.Span) (canonical : List VerifiedDiff.Spec.Span),
    VerifiedDiff.Spec.normalize (spans.val.map absSpan) = some canonical →
    (∀ s ∈ canonical, s.count ≤ Usize.max) →
    normalize.normalize spans
      ⦃ result buffer => ∃ start : Usize, result = .Ok start ∧
        start.val + canonical.length = spans.length ∧
        (buffer.val.drop start.val).map absSpan = canonical ∧
        buffer.val.take start.val = spans.val.take start.val ⦄

def NormalizeSound : Prop :=
  ∀ spans : Slice vdiff_contracts.span.Span,
    normalize.normalize spans
      ⦃ result buffer => ∀ start, result = .Ok start →
        VerifiedDiff.Spec.normalize (spans.val.map absSpan) =
          some ((buffer.val.drop start.val).map absSpan) ∧
        start.val ≤ spans.length ∧ buffer.length = spans.length ∧
        buffer.val.take start.val = spans.val.take start.val ⦄

def NormalizePreserves : Prop :=
  ∀ spans : Slice vdiff_contracts.span.Span,
    normalize.normalize spans
      ⦃ result buffer => ∀ start, result = .Ok start →
        VerifiedDiff.Spec.Canonical ((buffer.val.drop start.val).map absSpan) ∧
        VerifiedDiff.Spec.normalize ((buffer.val.drop start.val).map absSpan) =
          some ((buffer.val.drop start.val).map absSpan) ∧
        VerifiedDiff.Spec.expand ((buffer.val.drop start.val).map absSpan) =
          VerifiedDiff.Spec.expand (spans.val.map absSpan) ∧
        (∀ source literals : List U8,
          VerifiedDiff.Spec.insertLength (spans.val.map absSpan) ≤ literals.length →
          VerifiedDiff.Spec.meaning source
              (VerifiedDiff.Spec.edits literals ((buffer.val.drop start.val).map absSpan)) =
            VerifiedDiff.Spec.meaning source
              (VerifiedDiff.Spec.edits literals (spans.val.map absSpan))) ∧
        (∀ literals : List U8,
          VerifiedDiff.Spec.cost
              (VerifiedDiff.Spec.edits literals ((buffer.val.drop start.val).map absSpan)) =
            VerifiedDiff.Spec.cost (VerifiedDiff.Spec.edits literals (spans.val.map absSpan))) ⦄

def NormalizeFixed : Prop :=
  ∀ spans : Slice vdiff_contracts.span.Span,
    VerifiedDiff.Spec.Canonical (spans.val.map absSpan) →
    normalize.normalize spans ⦃ result buffer => result = .Ok 0#usize ∧ buffer = spans ⦄

def NormalizeRejects : Prop :=
  ∀ spans : Slice vdiff_contracts.span.Span,
    normalize.normalize spans
      ⦃ result _ =>
        ((∃ s ∈ spans.val.map absSpan, s.count = 0) → ∃ e, result = .Err e) ∧
        (∀ canonical, VerifiedDiff.Spec.normalize (spans.val.map absSpan) = some canonical →
          (∃ t ∈ canonical, Usize.max < t.count) → result = .Err .LengthOverflow) ⦄

/-! Specification-level claims the M1a design relies on. -/

/-- Normalization is the canonical program with the same expansion,
    independently of how `normalize` is defined. -/
def NormalizeCharacterized : Prop :=
  ∀ spans canonical : List VerifiedDiff.Spec.Span,
    VerifiedDiff.Spec.normalize spans = some canonical ↔
      (∀ s ∈ spans, s.count ≠ 0) ∧ VerifiedDiff.Spec.Canonical canonical ∧
        VerifiedDiff.Spec.expand canonical = VerifiedDiff.Spec.expand spans

def CanonicalUnique : Prop :=
  ∀ ns ms : List VerifiedDiff.Spec.Span,
    VerifiedDiff.Spec.Canonical ns → VerifiedDiff.Spec.Canonical ms →
    VerifiedDiff.Spec.expand ns = VerifiedDiff.Spec.expand ms → ns = ms

def NormalizeOfValid : Prop :=
  ∀ (Byte : Type) (source literals : List Byte) (spans : List VerifiedDiff.Spec.Span),
    VerifiedDiff.Spec.Valid source (VerifiedDiff.Spec.edits literals spans) →
    ∃ canonical, VerifiedDiff.Spec.normalize spans = some canonical

/-- VDP1: the decoder accepts exactly the encodings of valid documents, for
    input bytes below 256. This gives both round trips and strict rejection. -/
def Vdp1DecodeCharacterized : Prop :=
  ∀ (limits : VerifiedDiff.Spec.Vdp1.Limits) (bytes : List Nat) (d : VerifiedDiff.Spec.Vdp1.Document),
    (∀ b ∈ bytes, b < 256) →
    (VerifiedDiff.Spec.Vdp1.decode limits bytes = .ok d ↔
      VerifiedDiff.Spec.Vdp1.Valid limits d ∧ d.encode = bytes)

def Vdp1DecoderInit : Prop :=
  ∀ limits : vdiff_contracts.vdp1.Limits,
    vdp1.decoder limits ⦃ d => d.limits = limits ∧ Wf d ∧
      absControl d = VerifiedDiff.Spec.Vdp1.Control.initial ⦄

def Vdp1NextRefines : Prop :=
  ∀ (d : vdp1.Decoder) (chunk : Slice U8), Wf d →
    vdp1.next d chunk ⦃ r d' => d'.limits = d.limits ∧
      match r with
      | .Ok (k, ev) => Wf d' ∧ k.val ≤ chunk.length ∧ (0 < chunk.length → 0 < k.val) ∧
          (ev = none → k.val = chunk.length) ∧
          VerifiedDiff.Spec.Vdp1.run (absLimits d.limits) (absControl d)
              ((chunk.val.take k.val).map (·.val)) =
            .ok (absControl d', absEvents chunk.val d' ev)
      | .Err e => ∃ k, k ≤ chunk.length ∧
          VerifiedDiff.Spec.Vdp1.run (absLimits d.limits) (absControl d)
              ((chunk.val.take k).map (·.val)) = .error (absDecodeError e) ⦄

def Vdp1FinishRefines : Prop :=
  ∀ d : vdp1.Decoder, Wf d →
    vdp1.finish d ⦃ r => (match r with
      | .Ok () => .ok ()
      | .Err e => .error (absDecodeError e)) = VerifiedDiff.Spec.Vdp1.finish (absControl d) ⦄

def Vdp1ApplyPatchRefines : Prop :=
  ∀ (source patch out : Slice U8) (limits : vdiff_contracts.vdp1.Limits),
    vdp1.apply_patch source patch out limits ⦃ r out' =>
      DriverPost (absLimits limits) (source.val.map (·.val)) (out.val.map (·.val))
        (patch.val.map (·.val)) r out' ⦄

def Vdp1ApplyPatchTerminates : Prop :=
  ∀ (source patch out : Slice U8) (limits : vdiff_contracts.vdp1.Limits),
    vdp1.apply_patch source patch out limits ⦃ _ _ => True ⦄

def Vdp1ApplyPatchSuccess : Prop :=
  ∀ (source patch out : Slice U8) (limits : vdiff_contracts.vdp1.Limits)
    (doc : VerifiedDiff.Spec.Vdp1.Document),
    VerifiedDiff.Spec.Vdp1.Valid (absLimits limits) doc →
    doc.encode = patch.val.map (·.val) →
    source.length = doc.header.sourceLength →
    doc.header.targetLength ≤ out.length →
    vdp1.apply_patch source patch out limits ⦃ r out' => ∃ target : List Nat,
      VerifiedDiff.Spec.meaning (source.val.map (·.val))
          (VerifiedDiff.Spec.edits doc.literals doc.spans) = some target ∧
      (∃ n : Usize, r = .Ok n ∧ n.val = target.length) ∧
      out'.val.map (·.val) = target ++ (out.val.map (·.val)).drop target.length ⦄

def Vdp1ApplyPatchSound : Prop :=
  ∀ (source patch out : Slice U8) (limits : vdiff_contracts.vdp1.Limits),
    vdp1.apply_patch source patch out limits ⦃ r out' => ∀ n, r = .Ok n →
      ∃ doc, VerifiedDiff.Spec.Vdp1.decode (absLimits limits) (patch.val.map (·.val)) = .ok doc ∧
        n.val = doc.header.targetLength ∧
        VerifiedDiff.Spec.meaning (source.val.map (·.val))
            (VerifiedDiff.Spec.edits doc.literals doc.spans) =
          some ((out'.val.map (·.val)).take n.val) ∧
        (out'.val.map (·.val)).drop n.val = (out.val.map (·.val)).drop n.val ⦄

def Vdp1ApplyPatchDecodeError : Prop :=
  ∀ (source patch out : Slice U8) (limits : vdiff_contracts.vdp1.Limits),
    vdp1.apply_patch source patch out limits ⦃ r _ => ∀ e, r = .Err (.Decode e) →
      VerifiedDiff.Spec.Vdp1.decode (absLimits limits) (patch.val.map (·.val)) =
        .error (absDecodeError e) ⦄

/-- Applying a valid document's events writes exactly its byte meaning. -/
def Vdp1ApplyDocument : Prop :=
  ∀ (limits : VerifiedDiff.Spec.Vdp1.Limits) (d : VerifiedDiff.Spec.Vdp1.Document)
    (src buffer : List Nat),
    VerifiedDiff.Spec.Vdp1.Valid limits d → src.length = d.header.sourceLength →
    d.header.targetLength ≤ buffer.length →
    ∃ target, VerifiedDiff.Spec.meaning src (VerifiedDiff.Spec.edits d.literals d.spans) = some target ∧
      target.length = d.header.targetLength ∧
      VerifiedDiff.Spec.Vdp1.applyEvents src (0, 0, buffer) d.events =
        .ok (src.length, target.length, VerifiedDiff.Spec.write buffer 0 target)

/-- Strict parsing adds the payload digest check; the digest provider is a
    parameter, so its correctness remains a declared assumption. -/
def Vdp1StrictDecodeCharacterized : Prop :=
  ∀ (digest : List Nat → List Nat) (limits : VerifiedDiff.Spec.Vdp1.Limits) (bytes : List Nat)
    (d : VerifiedDiff.Spec.Vdp1.Document),
    (∀ b ∈ bytes, b < 256) →
    (VerifiedDiff.Spec.Vdp1.strictDecode digest limits bytes = .ok d ↔
      VerifiedDiff.Spec.Vdp1.Valid limits d ∧ d.encode = bytes ∧
        d.header.payloadDigest = digest (VerifiedDiff.Spec.Vdp1.payload d.literals d.spans))

end VerifiedDiff.Statements
