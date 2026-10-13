import VerifiedDiff.Refinement.Abstraction
import VerifiedDiff.Refinement.LifecycleAbs
import VerifiedDiff.Spec.Plan
import VerifiedDiff.Spec.Cleanup
import VerifiedDiff.Spec.Digest

/-! The reviewed M0, M1a, M1b and M1c claims as propositions. This module imports only
    the generated model, the specification and the abstraction functions, so
    later project modules cannot change how these statements elaborate. -/

open Aeneas Aeneas.Std Result WP VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust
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

/-- Every call to `next` is the specification's byte machine over exactly the
    consumed prefix; a reported header is the decoder's admitted header, and a
    literal range ends at the returned index. The decoder stays well formed
    after an error too, though the stream is then invalid. -/
def Vdp1NextRefines : Prop :=
  ∀ (d : vdp1.Decoder) (chunk : Slice U8), Wf d →
    vdp1.next d chunk ⦃ r d' => d'.limits = d.limits ∧
      match r with
      | .Ok (k, ev) => Wf d' ∧ k.val ≤ chunk.length ∧ (0 < chunk.length → 0 < k.val) ∧
          (ev = none → k.val = chunk.length) ∧ EventShape 0 k.val d' ev ∧
          VerifiedDiff.Spec.Vdp1.run (absLimits d.limits) (absControl d)
              ((chunk.val.take k.val).map (·.val)) =
            .ok (absControl d', absEvents chunk.val d' ev)
      | .Err e => Wf d' ∧ ∃ k, k ≤ chunk.length ∧
          VerifiedDiff.Spec.Vdp1.run (absLimits d.limits) (absControl d)
              ((chunk.val.take k).map (·.val)) = .error (absDecodeError e) ⦄

/-- Once the header is complete, `header_bytes` returns the abstracted header
    bytes, from which the header event's digests are read. -/
def Vdp1HeaderBytes : Prop :=
  ∀ d : vdp1.Decoder,
    vdp1.header_bytes d ⦃ s => d.header_len.val = 144 →
      s.val.map (·.val) = (absControl d).headerBytes ⦄

def Vdp1FinishRefines : Prop :=
  ∀ d : vdp1.Decoder, Wf d →
    vdp1.finish d ⦃ r => (match r with
      | .Ok () => .ok ()
      | .Err e => .error (absDecodeError e)) = VerifiedDiff.Spec.Vdp1.finish (absControl d) ⦄

/-- A new stream is unlatched, with the core initial decoder. -/
def Vdp1StreamDecoderInit : Prop :=
  ∀ limits : vdiff_contracts.vdp1.Limits,
    vdp1.stream limits ⦃ s => s.failed = none ∧ s.decoder.limits = limits ∧ Wf s.decoder ∧
      absControl s.decoder = VerifiedDiff.Spec.Vdp1.Control.initial ⦄

/-- A latched stream repeats its first error: `stream_next` returns that error
    and leaves the stream unchanged, and `stream_finish` reports it. -/
def Vdp1StreamLatched : Prop :=
  ∀ (s : vdp1.Stream) (chunk : Slice U8) (e : vdiff_contracts.vdp1.DecodeError),
    s.failed = some e →
      vdp1.stream_next s chunk ⦃ r s' => r = .Err e ∧ s' = s ⦄ ∧
        vdp1.stream_finish s ⦃ r => r = .Err e ⦄

/-- An unlatched stream refines `next` on its decoder, and latches exactly the
    error the core reports. -/
def Vdp1StreamNextRefines : Prop :=
  ∀ (s : vdp1.Stream) (chunk : Slice U8), Wf s.decoder → s.failed = none →
    vdp1.stream_next s chunk ⦃ r s' => s'.decoder.limits = s.decoder.limits ∧
      (match r with
      | .Ok _ => s'.failed = none
      | .Err e => s'.failed = some e) ∧
      match r with
      | .Ok (k, ev) => Wf s'.decoder ∧ k.val ≤ chunk.length ∧ (0 < chunk.length → 0 < k.val) ∧
          (ev = none → k.val = chunk.length) ∧ EventShape 0 k.val s'.decoder ev ∧
          VerifiedDiff.Spec.Vdp1.run (absLimits s.decoder.limits) (absControl s.decoder)
              ((chunk.val.take k.val).map (·.val)) =
            .ok (absControl s'.decoder, absEvents chunk.val s'.decoder ev)
      | .Err e => Wf s'.decoder ∧ ∃ k, k ≤ chunk.length ∧
          VerifiedDiff.Spec.Vdp1.run (absLimits s.decoder.limits) (absControl s.decoder)
              ((chunk.val.take k).map (·.val)) = .error (absDecodeError e) ⦄

/-- An unlatched stream reports the core `finish` result at end of input. -/
def Vdp1StreamFinishRefines : Prop :=
  ∀ (s : vdp1.Stream), Wf s.decoder → s.failed = none →
    vdp1.stream_finish s ⦃ r => (match r with
      | .Ok () => .ok ()
      | .Err e => .error (absDecodeError e)) = VerifiedDiff.Spec.Vdp1.finish (absControl s.decoder) ⦄

/-- One scan step is the specification's step: the buffer, the work used and the
    cursor agree, and the work stays within the grant and the bytes remaining. -/
def CleanupScrubRefines : Prop :=
  ∀ (buf : Slice U8) (next grant : Usize),
    vdiff_kernel.cleanup.scrub buf next grant ⦃ x =>
      x.2.val.map (·.val) =
          (VerifiedDiff.Spec.Cleanup.scrub (buf.val.map (·.val)) next.val grant.val).1 ∧
      x.1.1.val = (VerifiedDiff.Spec.Cleanup.scrub (buf.val.map (·.val)) next.val grant.val).2.1 ∧
      x.1.2.val = (VerifiedDiff.Spec.Cleanup.scrub (buf.val.map (·.val)) next.val grant.val).2.2 ∧
      x.1.1.val ≤ grant.val ∧ x.1.1.val ≤ buf.val.length - next.val ⦄

/-- One scan step over reference-table cells is the specification's step: the cells,
    the work used and the cursor agree, and the work stays within the grant and the
    cells remaining (ADR 0024). -/
def CleanupCellsRefines : Prop :=
  ∀ (cells : Slice Usize) (next grant : Usize),
    vdiff_kernel.cleanup_cells.scrub_cells cells next grant ⦃ x =>
      x.2.val.map (·.val) =
          (VerifiedDiff.Spec.Cleanup.scrub (cells.val.map (·.val)) next.val grant.val).1 ∧
      x.1.1.val = (VerifiedDiff.Spec.Cleanup.scrub (cells.val.map (·.val)) next.val grant.val).2.1 ∧
      x.1.2.val = (VerifiedDiff.Spec.Cleanup.scrub (cells.val.map (·.val)) next.val grant.val).2.2 ∧
      x.1.1.val ≤ grant.val ∧ x.1.1.val ≤ cells.val.length - next.val ⦄

/-- Scans with grants that reach the end of the buffer leave every byte from the
    start zero, with the cursor at the end and the work the bytes remaining. -/
def CleanupDriveComplete : Prop :=
  ∀ (buf : List Nat) (n : Nat) (gs : List Nat), n ≤ buf.length → buf.length ≤ n + gs.sum →
    (VerifiedDiff.Spec.Cleanup.drive buf n gs).2.1 = buf.length ∧
      (VerifiedDiff.Spec.Cleanup.drive buf n gs).2.2 = buf.length - n ∧
      ∀ j, n ≤ j → j < buf.length → (VerifiedDiff.Spec.Cleanup.drive buf n gs).1.getD j 0 = 0

/-- Grant sequences with the same total produce the same scan. -/
def CleanupPartitionsEquivalent : Prop :=
  ∀ (buf : List Nat) (n : Nat) (gs gs' : List Nat), gs.sum = gs'.sum →
    VerifiedDiff.Spec.Cleanup.drive buf n gs = VerifiedDiff.Spec.Cleanup.drive buf n gs'

/-- A scan never does more work than the grants given or the bytes remaining. -/
def CleanupDriveBounded : Prop :=
  ∀ (buf : List Nat) (n : Nat) (gs : List Nat),
    (VerifiedDiff.Spec.Cleanup.drive buf n gs).2.2 ≤ gs.sum ∧
      (VerifiedDiff.Spec.Cleanup.drive buf n gs).2.2 ≤ buf.length - n

/-- Starting a bounded spool admits the plan exactly as `spool` does, and the
    session starts at the header's end with nothing written. -/
def SpoolStartRefines : Prop :=
  ∀ (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits) (out : Slice U8), PlanWf p →
    encoding.spool_start p limits out ⦃ r => match r with
      | .Ok st => st.cleared = false ∧ SpoolInv p.target p.spans out st.cleared st.index st.t st.dest
      | .Err _ => True ⦄

/-- One bounded advance keeps the session invariant, stages exactly the bytes
    between the cursors, does at most its grant, and is done exactly when every
    record is staged. -/
def SpoolAdvanceRefines : Prop :=
  ∀ (p : plan.ValidatedPlan) (st : encoding.SpoolState) (out : Slice U8) (grant : Usize),
    SpoolInv p.target p.spans out st.cleared st.index st.t st.dest →
    encoding.spool_advance p st out grant ⦃ x =>
      SpoolInv p.target p.spans x.2 x.1.2.cleared x.1.2.index x.1.2.t x.1.2.dest ∧
      x.2.length = out.length ∧
      (x.2.val.map (·.val)) =
        (Stage (p.target.val.map (·.val)) (p.spans.val.map absSpan)).take
            (if x.1.2.cleared then x.1.2.dest.val else 0) ++
          (out.val.map (·.val)).drop (if x.1.2.cleared then x.1.2.dest.val else 0) ∧
      x.1.1.work_used.val ≤ grant.val ∧
      x.1.1.work_used.val = (if x.1.2.cleared then x.1.2.dest.val else 0) -
        (if st.cleared then st.dest.val else 0) ∧
      (x.1.1.done = (x.1.2.cleared && decide (x.1.2.index.val = p.spans.val.length))) ⦄

/-- The next unit costs the header's 144 bytes before clearing, the record cost
    of the next span afterwards, and nothing once every record is staged. -/
def SpoolNextCostRefines : Prop :=
  ∀ (p : plan.ValidatedPlan) (st : encoding.SpoolState),
    st.index.val ≤ p.spans.val.length →
    Spec.Plan.payloadSize (p.spans.val.map absSpan) ≤ Usize.max →
    encoding.spool_next_cost p st ⦃ r => match r with
      | none => st.cleared = true ∧ st.index.val = p.spans.val.length
      | some c => (st.cleared = false ∧ c.val = 144) ∨
          (st.cleared = true ∧ st.index.val < p.spans.val.length ∧
            c.val = Spec.Plan.payloadSize (((p.spans.val.drop st.index.val).map absSpan).take 1)) ⦄

/-- A bounded advance that completes the document stages exactly the bytes of the
    closed `spool`. -/
def SpoolDoneMatchesSpool : Prop :=
  ∀ (p : plan.ValidatedPlan) (st : encoding.SpoolState) (out : Slice U8) (grant : Usize),
    SpoolInv p.target p.spans out st.cleared st.index st.t st.dest →
    encoding.spool_advance p st out grant ⦃ x =>
      x.1.1.done = true →
        x.2.val.map (·.val) =
          Spec.write (out.val.map (·.val)) 0
            (Spec.Encoding.staged (p.target.val.map (·.val)) (p.spans.val.map absSpan)) ⦄

/-- Finalizing with room for the header writes the 144-byte header of the plan's
    lengths and the three digests at the start of the buffer, and leaves its length
    unchanged. The payload is the staged length the caller reports. -/
def FinalizeHeaderRefines : Prop :=
  ∀ (p : plan.ValidatedPlan) (payload : Usize) (out : Slice U8) (sd td pd : Array U8 32#usize),
    144 ≤ out.length →
    encoding.finalize p payload out sd td pd ⦃ r out' =>
      r = .Ok () ∧ out'.length = out.length ∧
      out'.val.map (·.val) = Spec.write (out.val.map (·.val)) 0
        (Spec.Vdp1.Header.encode ⟨p.source.length, p.target.length, p.spans.length,
          payload.val, sd.val.map (·.val), td.val.map (·.val), pd.val.map (·.val)⟩) ⦄

/-- Finalizing with less room than the header is refused, and the refusal changes
    no byte of the buffer. -/
def FinalizeShortRefines : Prop :=
  ∀ (p : plan.ValidatedPlan) (payload : Usize) (out : Slice U8) (sd td pd : Array U8 32#usize),
    out.length < 144 →
    encoding.finalize p payload out sd td pd ⦃ r out' =>
      r = .Err vdiff_contracts.encoding.EncodeError.OutputCapacity ∧ out'.val = out.val ⦄

/-- The extracted commit-lifecycle step agrees with the specification on every
    state and event, through the abstraction of its phases, errors and results. -/
def LifecycleStepRefines : Prop :=
  ∀ (s : vdiff_kernel.lifecycle.State) (e : vdiff_kernel.lifecycle.Event),
    vdiff_kernel.lifecycle.step s e ⦃ r =>
      absLifecycleResult r = Spec.Lifecycle.step (absLifecycleState s) (absLifecycleEvent e) ⦄

/-- Admission of the extracted lifecycle carries the host's identity and the expected
    length, and nothing is sealed or valid yet. -/
def LifecycleAdmitRefines : Prop :=
  ∀ (identity expected : Usize), vdiff_kernel.lifecycle.admit identity expected ⦃ s =>
    absLifecycleState s = Spec.Lifecycle.admit identity.val expected.val ⦄

/-- The extracted issuer agrees with the specification: it gives the next identity
    below its bound and continues after it. -/
def LifecycleIssueRefines : Prop :=
  ∀ (i : vdiff_kernel.lifecycle.Issuer), vdiff_kernel.lifecycle.issue i ⦃ r =>
    absIssueResult r = Spec.Lifecycle.issue (absIssuer i) ⦄

/-- A commit succeeds only from the authorized phase, and names exactly the admitted
    identity and the authorized destination. -/
def LifecycleCommitRequiresAuthorization : Prop :=
  ∀ (s s' : Spec.Lifecycle.State) (artifact destination : Nat),
    Spec.Lifecycle.step s (.commit artifact destination) = .ok s' →
      s.phase = .authorized ∧ s'.phase = .committed ∧
        artifact = s.identity ∧ destination = s.destination

/-- Cancellation succeeds only before the authorization is outstanding. -/
def LifecycleCancelBeforeAuthorization : Prop :=
  ∀ (s s' : Spec.Lifecycle.State), Spec.Lifecycle.step s .cancel = .ok s' →
    (s.phase = .tentative ∨ s.phase = .sealed ∨ s.phase = .validated) ∧
      s'.phase = .cancelled

/-- Once the authorization is outstanding, cancellation is cut off. -/
def LifecycleAuthorizedCancelCutoff : Prop :=
  ∀ (s : Spec.Lifecycle.State), s.phase = .authorized →
    Spec.Lifecycle.step s .cancel = .error .cutoff

/-- A committed lifecycle refuses every further event. -/
def LifecycleCommittedFinal : Prop :=
  ∀ (s : Spec.Lifecycle.State), s.phase = .committed →
    ∀ (e : Spec.Lifecycle.Event), ∃ err, Spec.Lifecycle.step s e = .error err

/-- A rejected artifact is terminal: every event is refused. -/
def LifecycleRejectedFinal : Prop :=
  ∀ (s : Spec.Lifecycle.State), s.phase = .rejected →
    ∀ (e : Spec.Lifecycle.Event), ∃ err, Spec.Lifecycle.step s e = .error err

/-- A cancelled lifecycle is terminal: every event is refused. -/
def LifecycleCancelledFinal : Prop :=
  ∀ (s : Spec.Lifecycle.State), s.phase = .cancelled →
    ∀ (e : Spec.Lifecycle.Event), ∃ err, Spec.Lifecycle.step s e = .error err

/-- Authorization requires a validated artifact and records its destination. -/
def LifecycleAuthorizeRequiresValidation : Prop :=
  ∀ (s s' : Spec.Lifecycle.State) (d : Nat), Spec.Lifecycle.step s (.authorize d) = .ok s' →
    s.phase = .validated ∧ s'.phase = .authorized ∧ s'.destination = d

/-- Final validation is reached only from the sealed phase. -/
def LifecycleValidateRequiresSeal : Prop :=
  ∀ (s s' : Spec.Lifecycle.State) (ok : Bool), Spec.Lifecycle.step s (.validate ok) = .ok s' →
    s.phase = .sealed

/-- A successful seal comes from the tentative phase with the admitted length, and
    keeps the admitted identity. -/
def LifecycleSealRequiresTentative : Prop :=
  ∀ (s s' : Spec.Lifecycle.State) (len : Nat), Spec.Lifecycle.step s (.seal len) = .ok s' →
    s.phase = .tentative ∧ len = s.expected ∧ s'.phase = .sealed ∧ s'.identity = s.identity

/-- An issue gives the next identity below the bound and continues after it. -/
def LifecycleIssueFresh : Prop :=
  ∀ (i : Spec.Lifecycle.Issuer) (n : Nat) (i' : Spec.Lifecycle.Issuer),
    Spec.Lifecycle.issue i = .ok (n, i') →
      n = i.next ∧ n < i.last ∧ i'.next = n + 1 ∧ i'.last = i.last

/-- An exhausted issuer refuses to issue, with the typed exhaustion error. -/
def LifecycleIssueExhausted : Prop :=
  ∀ (i : Spec.Lifecycle.Issuer), i.last ≤ i.next → Spec.Lifecycle.issue i = .error .exhausted

/-- Identities from one issuer strictly increase, so none is issued twice. -/
def LifecycleIssuedIdentitiesIncrease : Prop :=
  ∀ (i i' i'' : Spec.Lifecycle.Issuer) (a b : Nat),
    Spec.Lifecycle.issue i = .ok (a, i') → Spec.Lifecycle.issue i' = .ok (b, i'') → a < b

/-- One bounded digest advance reports the specification's chunk, the grant or the
    bytes left, and moves the offset by exactly that chunk. -/
def DigestAdvanceRefines : Prop :=
  ∀ (s : vdiff_kernel.digest.Scan) (grant : Usize), s.offset.val ≤ s.total.val →
    vdiff_kernel.digest.advance s grant ⦃ r s' =>
      r.val = min grant.val (s.total.val - s.offset.val) ∧
      s'.total.val = s.total.val ∧
      s'.offset.val = s.offset.val + r.val ⦄

/-- The bytes a scan feeds are the input's prefix of the granted total, in order
    and once each, whatever the grant sequence. -/
def DigestScanPartition : Prop :=
  ∀ {α : Type} (input : List α) (total : Nat) (gs : List Nat),
    VerifiedDiff.Spec.Digest.fed input total gs = input.take (min total gs.sum)

/-- Grants that reach the end of an input of the total length feed the whole
    input. -/
def DigestScanComplete : Prop :=
  ∀ {α : Type} (input : List α) (total : Nat) (gs : List Nat), input.length = total →
    total ≤ gs.sum → VerifiedDiff.Spec.Digest.fed input total gs = input

/-- Caller-driven application. A fresh applier is well formed for any staging
    buffer; applying an event that `next` reported, with the decoder it
    returned, is the specification's event application and keeps the applier
    well formed for the same buffer; `written` reports the staging position. -/
def Vdp1ApplierInit : Prop :=
  vdp1.applier ⦃ a => ∀ out : Slice U8, ApplierWf a out ∧
    absApply a out = (0, 0, out.val.map (·.val)) ⦄

def Vdp1ApplyEventRefines : Prop :=
  ∀ (a : vdp1.Applier) (d : vdp1.Decoder) (source out chunk : Slice U8)
    (ev : vdiff_contracts.vdp1.Event) (i k : Nat),
    Wf d → ApplierWf a out → k ≤ chunk.length → EventShape i k d (some ev) →
    vdp1.apply_event a d source out chunk ev ⦃ r a' out' =>
      match r with
      | .Ok () => ApplierWf a' out' ∧ out'.length = out.length ∧
          VerifiedDiff.Spec.Vdp1.applyEvents (source.val.map (·.val)) (absApply a out)
              (absEvent chunk.val d.header_bytes ev) = .ok (absApply a' out')
      | .Err e => VerifiedDiff.Spec.Vdp1.applyEvents (source.val.map (·.val)) (absApply a out)
          (absEvent chunk.val d.header_bytes ev) = .error (absApplyError e) ⦄

/-- The applier is total by itself, on any inputs. -/
def Vdp1ApplyEventTerminates : Prop :=
  ∀ (a : vdp1.Applier) (d : vdp1.Decoder) (source out chunk : Slice U8)
    (ev : vdiff_contracts.vdp1.Event),
    vdp1.apply_event a d source out chunk ev ⦃ _ _ _ => True ⦄

def Vdp1Written : Prop :=
  ∀ (a : vdp1.Applier) (out : Slice U8), vdp1.written a ⦃ n => n.val = (absApply a out).2.1 ⦄

/-- Composition across calls: the byte machine over a concatenation is the
    machine over the parts in sequence, and event application over
    concatenated events is application over the parts in sequence. -/
def Vdp1RunAppend : Prop :=
  ∀ (limits : VerifiedDiff.Spec.Vdp1.Limits) (c : VerifiedDiff.Spec.Vdp1.Control) (xs ys : List Nat),
    VerifiedDiff.Spec.Vdp1.run limits c (xs ++ ys) =
      match VerifiedDiff.Spec.Vdp1.run limits c xs with
      | .error e => .error e
      | .ok (c₁, e₁) =>
          match VerifiedDiff.Spec.Vdp1.run limits c₁ ys with
          | .error e => .error e
          | .ok (c₂, e₂) => .ok (c₂, e₁ ++ e₂)

def Vdp1ApplyEventsAppend : Prop :=
  ∀ (src : List Nat) (st : VerifiedDiff.Spec.Vdp1.ApplyState) (xs ys : List VerifiedDiff.Spec.Vdp1.Event),
    VerifiedDiff.Spec.Vdp1.applyEvents src st (xs ++ ys) =
      match VerifiedDiff.Spec.Vdp1.applyEvents src st xs with
      | .error e => .error e
      | .ok st' => VerifiedDiff.Spec.Vdp1.applyEvents src st' ys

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
        n.val = doc.header.targetLength ∧ n.val ≤ out.length ∧ out'.length = out.length ∧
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

/-! M1c reference diff. -/

/-- Every represented input terminates normally with the bounded
    specification's outcome; success leaves the output after the count unchanged. -/
def DiffRefines : Prop :=
  ∀ (source target : Slice U8) (table : Slice Usize) (out : Slice vdiff_contracts.span.Span),
    dp.diff source target table out ⦃ r table' out' =>
      table'.length = table.length ∧ out'.length = out.length ∧
      absDiff out' r = VerifiedDiff.Spec.diffBounded table.length out.length source.val target.val ∧
      (∀ k, r = .Ok k → k.val ≤ out.length ∧ out'.val.drop k.val = out.val.drop k.val) ∧
      (r = .Err .Workspace → table' = table ∧ out' = out) ⦄

def DiffTerminates : Prop :=
  ∀ (source target : Slice U8) (table : Slice Usize) (out : Slice vdiff_contracts.span.Span),
    dp.diff source target table out ⦃ _ _ _ => True ⦄

def DiffSuccess : Prop :=
  ∀ (source target : Slice U8) (table : Slice Usize) (out : Slice vdiff_contracts.span.Span),
    VerifiedDiff.Spec.cells source.length target.length ≤ table.length →
    (VerifiedDiff.Spec.diff source.val target.val).length ≤ out.length →
    dp.diff source target table out ⦃ r _ out' => ∃ k : Usize, r = .Ok k ∧
      (out'.val.take k.val).map absSpan = VerifiedDiff.Spec.diff source.val target.val ∧
      out'.val.drop k.val = out.val.drop k.val ⦄

def DiffSound : Prop :=
  ∀ (source target : Slice U8) (table : Slice Usize) (out : Slice vdiff_contracts.span.Span),
    dp.diff source target table out ⦃ r table' out' => ∀ k, r = .Ok k →
      (out'.val.take k.val).map absSpan = VerifiedDiff.Spec.diff source.val target.val ∧
      VerifiedDiff.Spec.Canonical ((out'.val.take k.val).map absSpan) ∧
      VerifiedDiff.Spec.meaning source.val
        (VerifiedDiff.Spec.planEdits target.val ((out'.val.take k.val).map absSpan)) = some target.val ∧
      (∀ Q, VerifiedDiff.Spec.meaning source.val Q = some target.val →
        VerifiedDiff.Spec.cost
          (VerifiedDiff.Spec.planEdits target.val ((out'.val.take k.val).map absSpan)) ≤
          VerifiedDiff.Spec.cost Q) ∧
      k.val ≤ out.length ∧ table'.length = table.length ∧ out'.length = out.length ∧
      out'.val.drop k.val = out.val.drop k.val ⦄

def DiffRejects : Prop :=
  ∀ (source target : Slice U8) (table : Slice Usize) (out : Slice vdiff_contracts.span.Span),
    dp.diff source target table out ⦃ r table' out' => ∀ e, r = .Err e →
      (e = .Workspace ∧ table.length < VerifiedDiff.Spec.cells source.length target.length ∧
        table' = table ∧ out' = out) ∨
      (e = .OutputCapacity ∧ VerifiedDiff.Spec.cells source.length target.length ≤ table.length ∧
        out.length < (VerifiedDiff.Spec.diff source.val target.val).length) ⦄

/-- The cell count a caller checks against its limit before allocating. -/
def DiffCells : Prop :=
  ∀ n m : Usize, dp.cells n m ⦃ r =>
    (∀ c, r = .Ok c → c.val = VerifiedDiff.Spec.cells n.val m.val) ∧
    (∀ e, r = .Err e → e = .Workspace ∧ Usize.max < VerifiedDiff.Spec.cells n.val m.val) ⦄

/-- Reconstruction (`P-02`). -/
def DiffReconstructs : Prop :=
  ∀ {α : Type} [DecidableEq α] (a b : List α),
    VerifiedDiff.Spec.meaning a (VerifiedDiff.Spec.planEdits b (VerifiedDiff.Spec.diff a b)) = some b

/-- Minimum insertion/deletion cost (`P-03`): competitors range over every script. -/
def DiffOptimal : Prop :=
  ∀ {α : Type} [DecidableEq α] (a b : List α) (Q : List (VerifiedDiff.Spec.Edit α)),
    VerifiedDiff.Spec.meaning a Q = some b →
    VerifiedDiff.Spec.cost (VerifiedDiff.Spec.planEdits b (VerifiedDiff.Spec.diff a b)) ≤
      VerifiedDiff.Spec.cost Q

/-- The recurrence computes the minimum cost, so the policy compares true
    remaining costs. -/
def DistMinimal : Prop :=
  ∀ {α : Type} [DecidableEq α] (a b : List α),
    (∃ Q, VerifiedDiff.Spec.meaning a Q = some b ∧ VerifiedDiff.Spec.cost Q = VerifiedDiff.Spec.dist a b) ∧
      ∀ Q, VerifiedDiff.Spec.meaning a Q = some b → VerifiedDiff.Spec.dist a b ≤ VerifiedDiff.Spec.cost Q

/-- `dist a b = n + m - 2 * LCS(a, b)`. -/
def DistLcs : Prop :=
  ∀ {α : Type} [DecidableEq α] (a b : List α),
    (∀ s, List.Sublist s a → List.Sublist s b →
      2 * s.length + VerifiedDiff.Spec.dist a b ≤ a.length + b.length) ∧
    ∃ s, List.Sublist s a ∧ List.Sublist s b ∧
      2 * s.length + VerifiedDiff.Spec.dist a b = a.length + b.length

/-- `dp-delete-first-v1`: keep equal symbols, otherwise take the successor
    with the smaller remaining distance, preferring deletion on a tie. -/
def DiffPolicy : Prop :=
  ∀ {α : Type} [DecidableEq α] (x y : α) (a b : List α),
    VerifiedDiff.Spec.trace (x :: a) (y :: b) =
      if x = y then .keep :: VerifiedDiff.Spec.trace a b
      else if VerifiedDiff.Spec.dist a (y :: b) ≤ VerifiedDiff.Spec.dist (x :: a) b then
        .delete :: VerifiedDiff.Spec.trace a (y :: b)
      else .insert :: VerifiedDiff.Spec.trace (x :: a) b

def DiffCanonical : Prop :=
  ∀ {α : Type} [DecidableEq α] (a b : List α), VerifiedDiff.Spec.Canonical (VerifiedDiff.Spec.diff a b)

/-- The spans consume exactly the source and produce exactly the target. -/
def DiffCovers : Prop :=
  ∀ {α : Type} [DecidableEq α] (a b : List α),
    (VerifiedDiff.Spec.expand (VerifiedDiff.Spec.diff a b)).count .keep +
        (VerifiedDiff.Spec.expand (VerifiedDiff.Spec.diff a b)).count .delete = a.length ∧
      (VerifiedDiff.Spec.expand (VerifiedDiff.Spec.diff a b)).count .keep +
        (VerifiedDiff.Spec.expand (VerifiedDiff.Spec.diff a b)).count .insert = b.length

/-- `n + m` spans always suffice. -/
def DiffLength : Prop :=
  ∀ {α : Type} [DecidableEq α] (a b : List α),
    (VerifiedDiff.Spec.diff a b).length ≤ a.length + b.length

/-! M1d specification foundation. These claims do not assert Rust refinement;
    independent review of this milestone is still pending. -/

def PlanCheck : Prop :=
  ∀ {α : Type} [DecidableEq α] (a b : List α) (spans : List VerifiedDiff.Spec.Span),
    VerifiedDiff.Spec.Plan.check a b spans = .ok () ↔ VerifiedDiff.Spec.Plan.Valid a b spans

def PlanCoverage : Prop :=
  ∀ {α : Type} (a b : List α) (spans : List VerifiedDiff.Spec.Span),
    VerifiedDiff.Spec.Plan.Reads a b spans →
      VerifiedDiff.Spec.Vdp1.sourceCount spans = a.length ∧
      VerifiedDiff.Spec.Vdp1.targetCount spans = b.length ∧
      VerifiedDiff.Spec.meaning a (VerifiedDiff.Spec.planEdits b spans) = some b

def PlanStrictOfCoverage : Prop :=
  ∀ {α : Type} (a b : List α) (spans : List VerifiedDiff.Spec.Span),
    VerifiedDiff.Spec.Vdp1.sourceCount spans = a.length →
    VerifiedDiff.Spec.Vdp1.targetCount spans = b.length →
    VerifiedDiff.Spec.meaning a (VerifiedDiff.Spec.planEdits b spans) = some b →
      VerifiedDiff.Spec.Plan.Reads a b spans

def DiffPlanValid : Prop :=
  ∀ {α : Type} [DecidableEq α] (a b : List α),
    VerifiedDiff.Spec.Plan.Valid a b (VerifiedDiff.Spec.diff a b)

def PlanLiteralScript : Prop :=
  ∀ {α : Type} (b : List α) (spans : List VerifiedDiff.Spec.Span),
    VerifiedDiff.Spec.Vdp1.targetCount spans ≤ b.length →
      VerifiedDiff.Spec.edits (VerifiedDiff.Spec.Plan.literals b spans) spans =
        VerifiedDiff.Spec.planEdits b spans

def PlanLowering : Prop :=
  ∀ (digest : List Nat → List Nat) (a b : List Nat) (spans : List VerifiedDiff.Spec.Span),
    VerifiedDiff.Spec.Plan.Valid a b spans →
      VerifiedDiff.Spec.meaning a
        (VerifiedDiff.Spec.edits (VerifiedDiff.Spec.Plan.lower digest a b spans).literals
          (VerifiedDiff.Spec.Plan.lower digest a b spans).spans) = some b

def PlanPayloadLength : Prop :=
  ∀ (digest : List Nat → List Nat) (a b : List Nat) (spans : List VerifiedDiff.Spec.Span),
    VerifiedDiff.Spec.Plan.Valid a b spans →
      (VerifiedDiff.Spec.Plan.lower digest a b spans).header.payloadLength =
        9 * spans.length + VerifiedDiff.Spec.insertLength spans

def PlanLowerValid : Prop :=
  ∀ (digest : List Nat → List Nat), VerifiedDiff.Spec.Plan.DigestShape digest →
    ∀ (limits : VerifiedDiff.Spec.Vdp1.Limits) (a b : List Nat) (spans : List VerifiedDiff.Spec.Span),
      VerifiedDiff.Spec.Plan.Valid a b spans → (∀ x ∈ b, x < 256) →
      VerifiedDiff.Spec.Plan.Admitted limits a b spans →
        VerifiedDiff.Spec.Vdp1.Valid limits (VerifiedDiff.Spec.Plan.lower digest a b spans)

def PlanLowerRoundtrip : Prop :=
  ∀ (digest : List Nat → List Nat), VerifiedDiff.Spec.Plan.DigestShape digest →
    ∀ (limits : VerifiedDiff.Spec.Vdp1.Limits) (a b : List Nat) (spans : List VerifiedDiff.Spec.Span),
      VerifiedDiff.Spec.Plan.Valid a b spans → (∀ x ∈ b, x < 256) →
      VerifiedDiff.Spec.Plan.Admitted limits a b spans →
        VerifiedDiff.Spec.Vdp1.strictDecode digest limits
          (VerifiedDiff.Spec.Plan.lower digest a b spans).encode =
            .ok (VerifiedDiff.Spec.Plan.lower digest a b spans)

def PlanLowerApply : Prop :=
  ∀ (digest : List Nat → List Nat), VerifiedDiff.Spec.Plan.DigestShape digest →
    ∀ (limits : VerifiedDiff.Spec.Vdp1.Limits) (a b : List Nat) (spans : List VerifiedDiff.Spec.Span),
      VerifiedDiff.Spec.Plan.Valid a b spans → (∀ x ∈ b, x < 256) →
      VerifiedDiff.Spec.Plan.Admitted limits a b spans →
      ∀ buffer : List Nat, b.length ≤ buffer.length →
        VerifiedDiff.Spec.Vdp1.applyEvents a (0, 0, buffer)
          (VerifiedDiff.Spec.Plan.lower digest a b spans).events =
            .ok (a.length, b.length, VerifiedDiff.Spec.write buffer 0 b)

/-! M1d Rust plan-validation slice. Encoding and spooling remain separate. -/

def ValidateRefines : Prop :=
  ∀ (source target : Slice U8) (spans : Slice vdiff_contracts.span.Span)
    (policy : vdiff_contracts.plan.PolicyId),
    plan.validate source target spans policy ⦃ r =>
      absPlanResult id r = (VerifiedDiff.Spec.Plan.check source.val target.val (spans.val.map absSpan)).map
        (fun _ => ({ source, target, spans, policy } : plan.ValidatedPlan)) ⦄

def ValidateTerminates : Prop :=
  ∀ (source target : Slice U8) (spans : Slice vdiff_contracts.span.Span)
    (policy : vdiff_contracts.plan.PolicyId), plan.validate source target spans policy ⦃ _ => True ⦄

def ValidateSuccess : Prop :=
  ∀ (source target : Slice U8) (spans : Slice vdiff_contracts.span.Span)
    (policy : vdiff_contracts.plan.PolicyId),
    VerifiedDiff.Spec.Plan.Valid source.val target.val (spans.val.map absSpan) →
    plan.validate source target spans policy ⦃ r => r = .Ok { source, target, spans, policy } ⦄

def ValidateSound : Prop :=
  ∀ (source target : Slice U8) (spans : Slice vdiff_contracts.span.Span)
    (policy : vdiff_contracts.plan.PolicyId),
    plan.validate source target spans policy ⦃ r => ∀ p, r = .Ok p →
      p.source = source ∧ p.target = target ∧ p.spans = spans ∧ p.policy = policy ∧ PlanWf p ⦄

def ValidateRejects : Prop :=
  ∀ (source target : Slice U8) (spans : Slice vdiff_contracts.span.Span)
    (policy : vdiff_contracts.plan.PolicyId),
    plan.validate source target spans policy ⦃ r => ∀ e, r = .Err e →
      VerifiedDiff.Spec.Plan.check source.val target.val (spans.val.map absSpan) = .error (absPlanError e) ⦄

def ValidatedAccessors : Prop :=
  ∀ p : plan.ValidatedPlan,
    (plan.ValidatedPlan.impl.source p ⦃ r => r = p.source ⦄) ∧
    (plan.ValidatedPlan.impl.target p ⦃ r => r = p.target ⦄) ∧
    (plan.ValidatedPlan.impl.spans p ⦃ r => r = p.spans ⦄) ∧
    (plan.ValidatedPlan.impl.policy p ⦃ r => r = p.policy ⦄)

/-! M1d encoder storage admission, independent of later byte emission. -/

def StorageRefines : Prop :=
  ∀ (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits),
    encoding.storage p limits ⦃ r => absEncodeResult absStorage r =
      VerifiedDiff.Spec.Encoding.storage Usize.max (absLimits limits) p.source.length p.target.length
        (p.spans.val.map absSpan) ⦄

def PreflightRefines : Prop :=
  ∀ (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits) (capacity : Usize),
    encoding.preflight p limits capacity ⦃ r => absEncodeResult absStorage r =
      VerifiedDiff.Spec.Encoding.preflight Usize.max (absLimits limits) p.source.length p.target.length
        (p.spans.val.map absSpan) capacity.val ⦄

def StorageTerminates : Prop :=
  ∀ (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits),
    encoding.storage p limits ⦃ _ => True ⦄

def PreflightTerminates : Prop :=
  ∀ (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits) (capacity : Usize),
    encoding.preflight p limits capacity ⦃ _ => True ⦄

def PreflightSuccess : Prop :=
  ∀ (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits) (capacity : Usize),
    p.source.length ≤ limits.source.val → p.target.length ≤ limits.target.val →
    p.spans.length ≤ limits.operations.val →
    VerifiedDiff.Spec.Plan.payloadSize (p.spans.val.map absSpan) ≤ limits.payload.val →
    144 + VerifiedDiff.Spec.Plan.payloadSize (p.spans.val.map absSpan) ≤ capacity.val →
    encoding.preflight p limits capacity ⦃ r => ∃ sizes, r = .Ok sizes ∧
      sizes.payload.val = VerifiedDiff.Spec.Plan.payloadSize (p.spans.val.map absSpan) ∧
      sizes.total.val = 144 + VerifiedDiff.Spec.Plan.payloadSize (p.spans.val.map absSpan) ⦄

def PreflightSound : Prop :=
  ∀ (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits) (capacity : Usize),
    encoding.preflight p limits capacity ⦃ r => ∀ sizes, r = .Ok sizes →
      sizes.payload.val = VerifiedDiff.Spec.Plan.payloadSize (p.spans.val.map absSpan) ∧
      sizes.total.val = 144 + VerifiedDiff.Spec.Plan.payloadSize (p.spans.val.map absSpan) ∧
      sizes.total.val ≤ capacity.val ∧
      VerifiedDiff.Spec.Plan.Admitted (absLimits limits) p.source.val p.target.val
        (p.spans.val.map absSpan) ⦄

def EncodingLength : Prop :=
  ∀ (digest : List Nat → List Nat), VerifiedDiff.Spec.Plan.DigestShape digest →
    ∀ (a b : List Nat) (spans : List VerifiedDiff.Spec.Span),
      VerifiedDiff.Spec.Plan.Valid a b spans →
      (VerifiedDiff.Spec.Plan.lower digest a b spans).encode.length =
        144 + VerifiedDiff.Spec.Plan.payloadSize spans

def StorageCharacterized : Prop :=
  ∀ (max : Nat) (limits : VerifiedDiff.Spec.Vdp1.Limits) (source target : Nat)
    (spans : List VerifiedDiff.Spec.Span) (sizes : VerifiedDiff.Spec.Encoding.Storage),
    VerifiedDiff.Spec.Encoding.storage max limits source target spans = .ok sizes ↔
      source ≤ limits.source ∧ target ≤ limits.target ∧ spans.length ≤ limits.operations ∧
      144 + VerifiedDiff.Spec.Plan.payloadSize spans ≤ max ∧
      VerifiedDiff.Spec.Plan.payloadSize spans ≤ limits.payload ∧
      sizes = ⟨VerifiedDiff.Spec.Plan.payloadSize spans, 144 + VerifiedDiff.Spec.Plan.payloadSize spans⟩

def PreflightCharacterized : Prop :=
  ∀ (max : Nat) (limits : VerifiedDiff.Spec.Vdp1.Limits) (source target : Nat)
    (spans : List VerifiedDiff.Spec.Span) (capacity : Nat) (sizes : VerifiedDiff.Spec.Encoding.Storage),
    VerifiedDiff.Spec.Encoding.preflight max limits source target spans capacity = .ok sizes ↔
      VerifiedDiff.Spec.Encoding.storage max limits source target spans = .ok sizes ∧
      sizes.total ≤ capacity


/-! M1d payload staging. Header/digest finalization is a separate obligation. -/

def SpoolRefines : Prop :=
  ∀ (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits) (out : Slice U8),
    PlanWf p → encoding.spool p limits out ⦃ r buffer =>
      (absEncodeResult absStorage r, buffer.val.map (·.val)) =
        VerifiedDiff.Spec.Encoding.spool Usize.max (absLimits limits) p.source.length
          (p.target.val.map (·.val)) (p.spans.val.map absSpan) (out.val.map (·.val)) ∧
      buffer.length = out.length ⦄

def SpoolTerminates : Prop :=
  ∀ (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits) (out : Slice U8),
    PlanWf p → encoding.spool p limits out ⦃ _ _ => True ⦄

def SpoolSuccess : Prop :=
  ∀ (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits) (out : Slice U8)
    (sizes : VerifiedDiff.Spec.Encoding.Storage), PlanWf p →
    VerifiedDiff.Spec.Encoding.preflight Usize.max (absLimits limits) p.source.length
      p.target.length (p.spans.val.map absSpan) out.length = .ok sizes →
    encoding.spool p limits out ⦃ r buffer => ∃ actual, r = .Ok actual ∧
      absStorage actual = sizes ∧
      buffer.val.map (·.val) = List.replicate 144 0 ++
        VerifiedDiff.Spec.Vdp1.payload
          (VerifiedDiff.Spec.Plan.literals (p.target.val.map (·.val)) (p.spans.val.map absSpan))
          (p.spans.val.map absSpan) ++ (out.val.map (·.val)).drop sizes.total ∧
      buffer.length = out.length ⦄

def SpoolRejects : Prop :=
  ∀ (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits) (out : Slice U8)
    (e : VerifiedDiff.Spec.Encoding.Error), PlanWf p →
    VerifiedDiff.Spec.Encoding.preflight Usize.max (absLimits limits) p.source.length
      p.target.length (p.spans.val.map absSpan) out.length = .error e →
    encoding.spool p limits out ⦃ r buffer => absEncodeResult absStorage r = .error e ∧
      buffer.val.map (·.val) = out.val.map (·.val) ∧ buffer.length = out.length ⦄

def PayloadLowering : Prop :=
  ∀ (target : List Nat) (spans : List VerifiedDiff.Spec.Span),
    VerifiedDiff.Spec.Vdp1.targetCount spans ≤ target.length →
    VerifiedDiff.Spec.Encoding.payloadFrom target spans =
      VerifiedDiff.Spec.Vdp1.payload (VerifiedDiff.Spec.Plan.literals target spans) spans

def StagingInvalidMagic : Prop :=
  ∀ (target : List Nat) (spans : List VerifiedDiff.Spec.Span),
    (VerifiedDiff.Spec.Encoding.staged target spans).head? = some 0 ∧
      VerifiedDiff.Spec.Vdp1.fixed.head? = some 86

/-! M1d finalized encoding. Provider correctness/termination is explicit. -/

def EncodeRefines : Prop :=
  ∀ {D : Type} (inst : vdiff_contracts.encoding.DigestProvider D) (provider : D)
    (digest : List Nat → List Nat), DigestProviderSpec inst provider digest →
    ∀ (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits) (out : Slice U8),
    PlanWf p → encoding.encode inst p limits out provider ⦃ r buffer =>
      (absEncodeResult absEncoded r, buffer.val.map (·.val)) =
        VerifiedDiff.Spec.Encoding.encode digest Usize.max (absLimits limits)
          (p.source.val.map (·.val)) (p.target.val.map (·.val)) (p.spans.val.map absSpan)
          (out.val.map (·.val)) ∧ buffer.length = out.length ∧ EncodedPolicy p.policy r ⦄

def EncodeTerminates : Prop :=
  ∀ {D : Type} (inst : vdiff_contracts.encoding.DigestProvider D) (provider : D)
    (digest : List Nat → List Nat), DigestProviderSpec inst provider digest →
    ∀ (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits) (out : Slice U8),
    PlanWf p → encoding.encode inst p limits out provider ⦃ _ _ => True ⦄

def EncodeSuccess : Prop :=
  ∀ {D : Type} (inst : vdiff_contracts.encoding.DigestProvider D) (provider : D)
    (digest : List Nat → List Nat), DigestProviderSpec inst provider digest →
    VerifiedDiff.Spec.Plan.DigestShape digest →
    ∀ (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits) (out : Slice U8)
    (sizes : VerifiedDiff.Spec.Encoding.Storage), PlanWf p →
    VerifiedDiff.Spec.Encoding.preflight Usize.max (absLimits limits) p.source.length
      p.target.length (p.spans.val.map absSpan) out.length = .ok sizes →
    encoding.encode inst p limits out provider ⦃ r buffer => ∃ actual, r = .Ok actual ∧
      absStorage actual.storage = sizes ∧ actual.policy = p.policy ∧
      buffer.val.map (·.val) = (VerifiedDiff.Spec.Plan.lower digest (p.source.val.map (·.val))
        (p.target.val.map (·.val)) (p.spans.val.map absSpan)).encode ++
          (out.val.map (·.val)).drop sizes.total ∧ buffer.length = out.length ⦄

def EncodeRejects : Prop :=
  ∀ {D : Type} (inst : vdiff_contracts.encoding.DigestProvider D) (provider : D)
    (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits) (out : Slice U8)
    (e : VerifiedDiff.Spec.Encoding.Error), PlanWf p →
    VerifiedDiff.Spec.Encoding.preflight Usize.max (absLimits limits) p.source.length
      p.target.length (p.spans.val.map absSpan) out.length = .error e →
    encoding.encode inst p limits out provider ⦃ r buffer => absEncodeResult absEncoded r = .error e ∧
      buffer.val.map (·.val) = out.val.map (·.val) ∧ buffer.length = out.length ⦄

def ReferenceCellsCharacterized : Prop :=
  ∀ max limit n m count : Nat,
    VerifiedDiff.Spec.Admission.referenceCells max limit n m = .ok count ↔
      VerifiedDiff.Spec.Admission.Fits max limit n m ∧ count = VerifiedDiff.Spec.cells n m

def ReferenceCellsErrors : Prop :=
  ∀ (max limit n m : Nat) (e : VerifiedDiff.Spec.Admission.Error),
    VerifiedDiff.Spec.Admission.referenceCells max limit n m = .error e ↔
      (e = .sizeOverflow ∧ max < VerifiedDiff.Spec.cells n m) ∨
      (e = .cellLimit ∧ VerifiedDiff.Spec.cells n m ≤ max ∧ limit < VerifiedDiff.Spec.cells n m)

def ReferenceCellsRefines : Prop :=
  ∀ n m limit : Usize, vdiff_kernel.admission.reference_cells n m limit ⦃ r =>
    absWorkspaceResult (·.val) r =
      VerifiedDiff.Spec.Admission.referenceCells Usize.max limit.val n.val m.val ⦄

def ReferenceCellsTerminates : Prop :=
  ∀ n m limit : Usize, vdiff_kernel.admission.reference_cells n m limit ⦃ _ => True ⦄

def ReferenceCellsSuccess : Prop :=
  ∀ n m limit : Usize,
    VerifiedDiff.Spec.Admission.Fits Usize.max limit.val n.val m.val →
    vdiff_kernel.admission.reference_cells n m limit ⦃ r => ∃ count : Usize,
      r = .Ok count ∧ count.val = VerifiedDiff.Spec.cells n.val m.val ∧ count.val ≤ limit.val ⦄

def ReferenceCellsSound : Prop :=
  ∀ n m limit : Usize, vdiff_kernel.admission.reference_cells n m limit ⦃ r =>
    ∀ count, r = .Ok count →
      count.val = VerifiedDiff.Spec.cells n.val m.val ∧ count.val ≤ limit.val ⦄

def ReferenceCellsRejects : Prop :=
  ∀ n m limit : Usize, vdiff_kernel.admission.reference_cells n m limit ⦃ r => ∀ e, r = .Err e →
      (e = .SizeOverflow ∧ Usize.max < VerifiedDiff.Spec.cells n.val m.val) ∨
      (e = .CellLimit ∧ VerifiedDiff.Spec.cells n.val m.val ≤ Usize.max ∧
        limit.val < VerifiedDiff.Spec.cells n.val m.val) ⦄

def ReferenceCellsEngine : Prop :=
  ∀ n m limit : Usize, vdiff_kernel.admission.reference_cells n m limit ⦃ r =>
    ∀ count, r = .Ok count → dp.cells n m ⦃ engineResult => engineResult = .Ok count ⦄ ⦄

def WorkspaceStorageCharacterized : Prop :=
  ∀ (max : Nat) (layout : VerifiedDiff.Spec.Workspace.Layout)
    (limits : VerifiedDiff.Spec.Workspace.Limits) (n m : Nat) (s : VerifiedDiff.Spec.Workspace.Storage),
    VerifiedDiff.Spec.Workspace.referenceStorage max layout limits n m = .ok s ↔
      VerifiedDiff.Spec.Workspace.Fits max layout limits n m ∧
      s = VerifiedDiff.Spec.Workspace.required layout n m

def BufferBytesRefines : Prop :=
  ∀ count size allocation : Usize, vdiff_kernel.workspace.buffer_bytes count size allocation ⦃ r =>
    absStorageResult (·.val) r =
      VerifiedDiff.Spec.Workspace.bufferBytes Usize.max allocation.val count.val size.val ⦄

def ReferenceStorageRefines : Prop :=
  ∀ (n m : Usize) (layout : vdiff_contracts.workspace.WorkspaceLayout)
    (limits : vdiff_contracts.workspace.WorkspaceLimits),
    vdiff_kernel.workspace.reference_storage n m layout limits ⦃ r => absStorageResult absReferenceStorage r =
      VerifiedDiff.Spec.Workspace.referenceStorage Usize.max (absWorkspaceLayout layout)
        (absWorkspaceLimits limits) n.val m.val ⦄

def ReferenceStorageTerminates : Prop :=
  ∀ (n m : Usize) (layout : vdiff_contracts.workspace.WorkspaceLayout)
    (limits : vdiff_contracts.workspace.WorkspaceLimits),
    vdiff_kernel.workspace.reference_storage n m layout limits ⦃ _ => True ⦄

def ReferenceStorageSuccess : Prop :=
  ∀ (n m : Usize) (layout : vdiff_contracts.workspace.WorkspaceLayout)
    (limits : vdiff_contracts.workspace.WorkspaceLimits),
    VerifiedDiff.Spec.Workspace.Fits Usize.max (absWorkspaceLayout layout)
      (absWorkspaceLimits limits) n.val m.val →
    vdiff_kernel.workspace.reference_storage n m layout limits ⦃ r => ∃ s,
      r = .Ok s ∧ absReferenceStorage s = VerifiedDiff.Spec.Workspace.required (absWorkspaceLayout layout) n.val m.val ⦄

def ReferenceStorageSound : Prop :=
  ∀ (n m : Usize) (layout : vdiff_contracts.workspace.WorkspaceLayout)
    (limits : vdiff_contracts.workspace.WorkspaceLimits),
    vdiff_kernel.workspace.reference_storage n m layout limits ⦃ r => ∀ s, r = .Ok s →
      VerifiedDiff.Spec.Workspace.Fits Usize.max (absWorkspaceLayout layout)
        (absWorkspaceLimits limits) n.val m.val ∧
      absReferenceStorage s = VerifiedDiff.Spec.Workspace.required (absWorkspaceLayout layout) n.val m.val ⦄

def ReferenceStorageRejects : Prop :=
  ∀ (n m : Usize) (layout : vdiff_contracts.workspace.WorkspaceLayout)
    (limits : vdiff_contracts.workspace.WorkspaceLimits),
    vdiff_kernel.workspace.reference_storage n m layout limits ⦃ r => ∀ e, r = .Err e →
      VerifiedDiff.Spec.Workspace.referenceStorage Usize.max (absWorkspaceLayout layout)
        (absWorkspaceLimits limits) n.val m.val = .error (absStorageError e) ⦄

def FuelSpecCreateOkIff : Prop :=
  ∀ (total cleanup : Nat) (s : VerifiedDiff.Spec.Fuel.Ledger),
    VerifiedDiff.Spec.Fuel.create total cleanup = .ok s ↔
      cleanup ≤ total ∧ s = ⟨total - cleanup, cleanup, 0, false, false⟩

def FuelSpecCreateValid : Prop :=
  ∀ (total cleanup max : Nat) (s : VerifiedDiff.Spec.Fuel.Ledger)
    (ht : total ≤ max) (h : VerifiedDiff.Spec.Fuel.create total cleanup = .ok s),
    VerifiedDiff.Spec.Fuel.Valid max s ∧ VerifiedDiff.Spec.Fuel.potential s = total

def FuelSpecReserveValid : Prop :=
  ∀ (s : VerifiedDiff.Spec.Fuel.Ledger) (requested minimum max : Nat)
    (h : VerifiedDiff.Spec.Fuel.Valid max s),
    VerifiedDiff.Spec.Fuel.Valid max (VerifiedDiff.Spec.Fuel.reserve s requested minimum).2 ∧
      VerifiedDiff.Spec.Fuel.potential (VerifiedDiff.Spec.Fuel.reserve s requested minimum).2 = VerifiedDiff.Spec.Fuel.potential s

def FuelSpecReserveSuccess : Prop :=
  ∀ (s : VerifiedDiff.Spec.Fuel.Ledger) (requested minimum grant : Nat) (t : VerifiedDiff.Spec.Fuel.Ledger)
    (h : VerifiedDiff.Spec.Fuel.reserve s requested minimum = (.ok grant, t)),
grant ≤ requested ∧ grant ≤ VerifiedDiff.Spec.Fuel.balance s ∧ minimum > 0 ∧
      (requested > 0 → minimum ≤ grant) ∧
      t = { s with grant, active := true }

def FuelSpecReserveExhausted : Prop :=
  ∀ (s : VerifiedDiff.Spec.Fuel.Ledger) (requested minimum : Nat)
    (ha : s.active = false) (hm : minimum > 0) (hr : requested > 0)
    (hb : VerifiedDiff.Spec.Fuel.balance s < minimum),
    VerifiedDiff.Spec.Fuel.reserve s requested minimum = (.error .exhausted, s)

def FuelSpecReserveProgress : Prop :=
  ∀ (s : VerifiedDiff.Spec.Fuel.Ledger) (requested minimum : Nat)
    (ha : s.active = false) (hm : minimum > 0)
    (hr : minimum ≤ requested) (hb : minimum ≤ VerifiedDiff.Spec.Fuel.balance s),
    VerifiedDiff.Spec.Fuel.reserve s requested minimum =
      (.ok (min requested (VerifiedDiff.Spec.Fuel.balance s)),
        { s with grant := min requested (VerifiedDiff.Spec.Fuel.balance s), active := true })

def FuelSpecReserveError : Prop :=
  ∀ (s : VerifiedDiff.Spec.Fuel.Ledger) (requested minimum : Nat) (e : VerifiedDiff.Spec.Fuel.Error) (t : VerifiedDiff.Spec.Fuel.Ledger)
    (h : VerifiedDiff.Spec.Fuel.reserve s requested minimum = (.error e, t)),
    t = s

def FuelSpecSettleValid : Prop :=
  ∀ (s : VerifiedDiff.Spec.Fuel.Ledger) (used max : Nat) (h : VerifiedDiff.Spec.Fuel.Valid max s),
    VerifiedDiff.Spec.Fuel.Valid max (VerifiedDiff.Spec.Fuel.settle s used).2 ∧ VerifiedDiff.Spec.Fuel.potential (VerifiedDiff.Spec.Fuel.settle s used).2 ≤ VerifiedDiff.Spec.Fuel.potential s

def FuelSpecSettleCharges : Prop :=
  ∀ (s : VerifiedDiff.Spec.Fuel.Ledger) (used max : Nat) (t : VerifiedDiff.Spec.Fuel.Ledger)
    (hv : VerifiedDiff.Spec.Fuel.Valid max s) (h : VerifiedDiff.Spec.Fuel.settle s used = (.ok (), t)),
    VerifiedDiff.Spec.Fuel.potential t + used = VerifiedDiff.Spec.Fuel.potential s ∧ t.active = false ∧ t.grant = 0 ∧
      t.cleaning = s.cleaning ∧
      (s.cleaning = false → t.cleanup = s.cleanup) ∧
      (s.cleaning = true → t.computation = s.computation)

def FuelSpecCleanupValid : Prop :=
  ∀ (s : VerifiedDiff.Spec.Fuel.Ledger) (max : Nat) (h : VerifiedDiff.Spec.Fuel.Valid max s),
    VerifiedDiff.Spec.Fuel.Valid max (VerifiedDiff.Spec.Fuel.startCleanup s).2 ∧ VerifiedDiff.Spec.Fuel.potential (VerifiedDiff.Spec.Fuel.startCleanup s).2 = VerifiedDiff.Spec.Fuel.potential s

def FuelSpecSettleError : Prop :=
  ∀ (s : VerifiedDiff.Spec.Fuel.Ledger) (used : Nat) (e : VerifiedDiff.Spec.Fuel.Error) (t : VerifiedDiff.Spec.Fuel.Ledger)
    (h : VerifiedDiff.Spec.Fuel.settle s used = (.error e, t)),
    t = s

def FuelSpecCleanupError : Prop :=
  ∀ (s : VerifiedDiff.Spec.Fuel.Ledger) (e : VerifiedDiff.Spec.Fuel.Error) (t : VerifiedDiff.Spec.Fuel.Ledger)
    (h : VerifiedDiff.Spec.Fuel.startCleanup s = (.error e, t)),
    t = s

def FuelSpecCleanupIrreversible : Prop :=
  ∀ (s : VerifiedDiff.Spec.Fuel.Ledger) (t : VerifiedDiff.Spec.Fuel.Ledger)
    (h : VerifiedDiff.Spec.Fuel.startCleanup s = (.ok (), t)),
    t.cleaning = true ∧ t.computation = s.computation ∧ t.cleanup = s.cleanup

def FuelSpecRunBounded : Prop :=
  ∀ (s : VerifiedDiff.Spec.Fuel.Ledger) (actions : List VerifiedDiff.Spec.Fuel.Action) (max : Nat)
    (h : VerifiedDiff.Spec.Fuel.Valid max s),
    VerifiedDiff.Spec.Fuel.Valid max (VerifiedDiff.Spec.Fuel.run s actions) ∧ VerifiedDiff.Spec.Fuel.potential (VerifiedDiff.Spec.Fuel.run s actions) ≤ VerifiedDiff.Spec.Fuel.potential s

def FuelSpecRunCleanup : Prop :=
  ∀ (s : VerifiedDiff.Spec.Fuel.Ledger) (actions : List VerifiedDiff.Spec.Fuel.Action) (h : s.cleaning = true),
    (VerifiedDiff.Spec.Fuel.run s actions).cleaning = true

def FuelNewRefines : Prop :=
  ∀ (total cleanup : Usize),
    vdiff_kernel.fuel.new_ledger total cleanup ⦃ r => absFuelResult absLedger r =
      Spec.Fuel.create total.val cleanup.val ⦄

def FuelBalanceRefines : Prop :=
  ∀ (s : vdiff_kernel.fuel.Ledger),
    vdiff_kernel.fuel.balance s ⦃ r => r.val = Spec.Fuel.balance (absLedger s) ⦄

def FuelReserveRefines : Prop :=
  ∀ (s : vdiff_kernel.fuel.Ledger) (requested minimum : Usize),
    vdiff_kernel.fuel.reserve s requested minimum ⦃ r t =>
      (absFuelResult (·.val) r, absLedger t) =
        Spec.Fuel.reserve (absLedger s) requested.val minimum.val ⦄

def FuelSettleRefines : Prop :=
  ∀ (s : vdiff_kernel.fuel.Ledger) (used : Usize)
    (hv : Spec.Fuel.Valid Usize.max (absLedger s)),
    vdiff_kernel.fuel.settle s used ⦃ r t =>
      (absFuelResult id r, absLedger t) = Spec.Fuel.settle (absLedger s) used.val ⦄

def FuelCleanupRefines : Prop :=
  ∀ (s : vdiff_kernel.fuel.Ledger),
    vdiff_kernel.fuel.start_cleanup s ⦃ r t =>
      (absFuelResult id r, absLedger t) = Spec.Fuel.startCleanup (absLedger s) ⦄

def FuelSnapshotRefines : Prop :=
  ∀ (s : vdiff_kernel.fuel.Ledger),
    vdiff_kernel.fuel.snapshot s ⦃ r => absFuelSnapshot r = absLedger s ⦄

def FuelNewSuccess : Prop :=
  ∀ (total cleanup : Usize) (hc : cleanup.val ≤ total.val),
    vdiff_kernel.fuel.new_ledger total cleanup ⦃ r => ∃ s, r = .Ok s ∧
      Spec.Fuel.Valid Usize.max (absLedger s) ∧
      Spec.Fuel.potential (absLedger s) = total.val ⦄

def FuelNewRejects : Prop :=
  ∀ (total cleanup : Usize) (hc : total.val < cleanup.val),
    vdiff_kernel.fuel.new_ledger total cleanup ⦃ r => r = .Err .CleanupLimit ⦄

def FuelReserveSuccess : Prop :=
  ∀ (s : vdiff_kernel.fuel.Ledger) (requested minimum : Usize)
    (ha : s.active = false) (hm : minimum.val > 0)
    (hr : minimum.val ≤ requested.val) (hb : minimum.val ≤ Spec.Fuel.balance (absLedger s)),
    vdiff_kernel.fuel.reserve s requested minimum ⦃ r t => ∃ grant,
      r = .Ok grant ∧ grant.val = min requested.val (Spec.Fuel.balance (absLedger s)) ∧
      absLedger t = { absLedger s with grant := grant.val, active := true } ⦄

def FuelReserveBounds : Prop :=
  ∀ (s : vdiff_kernel.fuel.Ledger) (requested minimum : Usize),
    vdiff_kernel.fuel.reserve s requested minimum ⦃ r t => ∀ grant, r = .Ok grant →
      grant.val ≤ requested.val ∧ grant.val ≤ Spec.Fuel.balance (absLedger s) ∧
      minimum.val > 0 ∧ (requested.val > 0 → minimum.val ≤ grant.val) ∧
      absLedger t = { absLedger s with grant := grant.val, active := true } ⦄

def FuelSettleCharges : Prop :=
  ∀ (s : vdiff_kernel.fuel.Ledger) (used : Usize)
    (hv : Spec.Fuel.Valid Usize.max (absLedger s)),
    vdiff_kernel.fuel.settle s used ⦃ r t =>
      Spec.Fuel.Valid Usize.max (absLedger t) ∧
      Spec.Fuel.potential (absLedger t) ≤ Spec.Fuel.potential (absLedger s) ∧
      (r = .Ok () → Spec.Fuel.potential (absLedger t) + used.val = Spec.Fuel.potential (absLedger s) ∧
        t.active = false ∧ t.grant.val = 0 ∧ t.cleaning = s.cleaning ∧
        (s.cleaning = false → t.cleanup = s.cleanup) ∧
        (s.cleaning = true → t.computation = s.computation)) ⦄

def FuelErrorsAtomic : Prop :=
  ∀ (s : vdiff_kernel.fuel.Ledger) (requested minimum used : Usize)
    (hv : Spec.Fuel.Valid Usize.max (absLedger s)),
    (vdiff_kernel.fuel.reserve s requested minimum ⦃ r t =>
      ∀ e, r = .Err e → absLedger t = absLedger s ⦄) ∧
    (vdiff_kernel.fuel.settle s used ⦃ r t =>
      ∀ e, r = .Err e → absLedger t = absLedger s ⦄) ∧
    (vdiff_kernel.fuel.start_cleanup s ⦃ r t =>
      ∀ e, r = .Err e → absLedger t = absLedger s ⦄)

open VerifiedDiff.Spec VerifiedDiff.Spec.SlicedDiff in
def SlicedSpecPartitions : Prop :=
  ∀ (capacity : Nat) (grants : List Nat) (s : State),
    partitions capacity grants s = advance capacity grants.sum s

open VerifiedDiff.Spec VerifiedDiff.Spec.SlicedDiff in
def SlicedSpecComplete : Prop :=
  ∀ (capacity fuel : Nat) (s : State) (h : rank s ≤ fuel),
    done (advance capacity fuel s).2 = true

open VerifiedDiff.Spec VerifiedDiff.Spec.SlicedDiff in
def SlicedSpecInitial : Prop :=
  ∀ {α : Type} [DecidableEq α] (a b : List α)
    (capacity fuel : Nat) (hf : cells a.length b.length + (trace a b).length ≤ fuel),
    let result := (advance capacity fuel (initial a b)).2
    done result = true ∧
      (result.failed = false ↔ (diff a b).length ≤ capacity) ∧
      (result.failed = false → runs result.past = diff a b)

def SlicedStartRefines : Prop :=
  ∀ (source target : Slice U8) (table : Slice Usize)
    (out : Slice vdiff_contracts.span.Span),
    sliced.start source target table out ⦃ r back => SlicedStartPost source target table out r back ⦄

def SlicedTerminalRefines : Prop :=
  ∀ (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (h : SessionRel s a),
    sliced.terminal s.cursor (Slice.len s.source) (Slice.len s.target) ⦃ b =>
      b = Spec.SlicedDiff.done a ⦄

def SlicedOutcomeRefines : Prop :=
  ∀ (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (h : SessionRel s a),
    sliced.outcome s.cursor (Slice.len s.source) (Slice.len s.target) ⦃ r =>
      absDiffOutcome r = Spec.SlicedDiff.outcome a ⦄

def SlicedStepRefines : Prop :=
  ∀ (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (h : SessionRel s a) (hd : Spec.SlicedDiff.done a = false),
    sliced.step s ⦃ t back => SessionFrame s t ∧
      SessionRel t (Spec.SlicedDiff.step s.out.length a) ∧ SessionBack s back ⦄

def SlicedAdvanceLoopRefines : Prop :=
  ∀ (back : Slice Usize → Slice vdiff_contracts.span.Span → Slice Usize × Slice vdiff_contracts.span.Span)
    (s : sliced.Session) (a : Spec.SlicedDiff.State) (grant used : Usize)
    (h : SessionRel s a) (hu : used.val ≤ grant.val),
    sliced.advance_loop back s.source s.target s.table s.out s.cursor grant used
      ⦃ source target table out cursor finalUsed finalBack =>
        let t : sliced.Session := ⟨source, target, table, out, cursor⟩
        let expected := Spec.SlicedDiff.advance s.out.length (grant.val - used.val) a
        SessionFrame s t ∧ SessionRel t expected.2 ∧
          finalUsed.val = used.val + expected.1 ∧ finalUsed.val ≤ grant.val ∧ finalBack = back ⦄

def SlicedAdvanceRefines : Prop :=
  ∀ (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (grant : Usize) (h : SessionRel s a),
    sliced.advance s grant ⦃ result back =>
      let expected := Spec.SlicedDiff.advance s.out.length grant.val a
      SessionFrame s result.2 ∧ SessionRel result.2 expected.2 ∧
        result.1.work_used.val = expected.1 ∧ result.1.work_used.val ≤ grant.val ∧
        absDiffOutcome result.1.outcome = Spec.SlicedDiff.outcome expected.2 ∧ SessionBack s back ⦄

def SlicedOutputRefines : Prop :=
  ∀ (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (h : SessionRel s a),
    sliced.into_output s ⦃ result restored => restored = s ∧
      result.map (fun out => out.val.map absSpan) =
        (if a.failed = false ∧ Spec.SlicedDiff.done a = true then some (Spec.runs a.past) else none) ⦄

def SlicedRunRefines : Prop :=
  ∀ (grants : List Usize) (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (h : SessionRel s a),
    runSliced grants s ⦃ used status t =>
      let expected := Spec.SlicedDiff.advance s.out.length (grants.map (·.val)).sum a
      SessionFrame s t ∧ SessionRel t expected.2 ∧ used = expected.1 ∧
        absDiffOutcome status = Spec.SlicedDiff.outcome expected.2 ⦄

def SlicedObserveRefines : Prop :=
  ∀ (grants : List Usize) (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (h : SessionRel s a),
    observeSliced grants s ⦃ observed =>
      let expected := Spec.SlicedDiff.advance s.out.length (grants.map (·.val)).sum a
      observed = (expected.1, Spec.SlicedDiff.outcome expected.2,
        if expected.2.failed = false ∧ Spec.SlicedDiff.done expected.2 = true
          then some (Spec.runs expected.2.past) else none) ⦄

def SlicedAdvanceZero : Prop :=
  ∀ (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (h : SessionRel s a),
    sliced.advance s 0#usize ⦃ r back => r.2 = s ∧ r.1.work_used.val = 0 ∧
      absDiffOutcome r.1.outcome = Spec.SlicedDiff.outcome a ∧ SessionBack s back ⦄

def SlicedAdvanceTerminal : Prop :=
  ∀ (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (grant : Usize) (h : SessionRel s a) (hd : Spec.SlicedDiff.done a = true),
    sliced.advance s grant ⦃ r back => r.2 = s ∧ r.1.work_used.val = 0 ∧
      absDiffOutcome r.1.outcome = Spec.SlicedDiff.outcome a ∧ SessionBack s back ⦄

def SlicedStartSuccess : Prop :=
  ∀ (source target : Slice U8) (table : Slice Usize)
    (out : Slice vdiff_contracts.span.Span)
    (hc : Spec.cells source.length target.length ≤ table.length),
    sliced.start source target table out ⦃ r back => ∃ s, r = .Ok s ∧
      s.source = source ∧ s.target = target ∧ s.table = table ∧ s.out = out ∧
      SessionRel s (Spec.SlicedDiff.initial source.val target.val) ∧
      (∀ t, back (.Ok t) = (t.table, t.out)) ⦄

def SlicedStartRejects : Prop :=
  ∀ (source target : Slice U8) (table : Slice Usize)
    (out : Slice vdiff_contracts.span.Span)
    (hc : table.length < Spec.cells source.length target.length),
    sliced.start source target table out ⦃ r back => r = .Err .Workspace ∧
      ∀ t, back t = (table, out) ⦄

def SlicedAdvanceProgress : Prop :=
  ∀ (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (grant : Usize) (h : SessionRel s a)
    (hg : 0 < grant.val) (hd : Spec.SlicedDiff.done a = false),
    sliced.advance s grant ⦃ r _ => 0 < r.1.work_used.val ∧ r.1.work_used.val ≤ grant.val ⦄

def SlicedPartitionsEquivalent : Prop :=
  ∀ (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (first second : List Usize) (h : SessionRel s a)
    (hs : (first.map (·.val)).sum = (second.map (·.val)).sum),
    observeSliced first s ⦃ x => observeSliced second s ⦃ y => x = y ⦄ ⦄

def SlicedRunComplete : Prop :=
  ∀ (s : sliced.Session) (grants : List Usize)
    (h : SessionRel s (Spec.SlicedDiff.initial s.source.val s.target.val))
    (hg : Spec.cells s.source.length s.target.length + (Spec.trace s.source.val s.target.val).length ≤
      (grants.map (·.val)).sum),
    observeSliced grants s ⦃ observed =>
      observed.1 ≤ (grants.map (·.val)).sum ∧
      observed.2 = if (Spec.diff s.source.val s.target.val).length ≤ s.out.length then
        (.complete (Spec.diff s.source.val s.target.val).length, some (Spec.diff s.source.val s.target.val))
      else (.failed .outputCapacity, none) ⦄

def SlicedStartObserve : Prop :=
  ∀ (source target : Slice U8) (table : Slice Usize)
    (out : Slice vdiff_contracts.span.Span) (grants : List Usize)
    (hc : Spec.cells source.length target.length ≤ table.length),
    sliced.start source target table out ⦃ r _ => ∃ s, r = .Ok s ∧
      observeSliced grants s ⦃ observed =>
        let expected := Spec.SlicedDiff.advance out.length (grants.map (·.val)).sum
          (Spec.SlicedDiff.initial source.val target.val)
        observed = (expected.1, Spec.SlicedDiff.outcome expected.2,
          if expected.2.failed = false ∧ Spec.SlicedDiff.done expected.2 = true
            then some (Spec.runs expected.2.past) else none) ⦄ ⦄

def InitializationStartRefines : Prop :=
  ∀ {Storage : Type} (cells spans : Usize) (storage : Storage),
    vdiff_kernel.initialization.start cells spans ⦃ s =>
      absInitialization s storage = Spec.Initialization.initial cells.val spans.val storage ⦄

def InitializationTerminalRefines : Prop :=
  ∀ {Storage : Type} (s : vdiff_kernel.initialization.Initialization) (storage : Storage),
    vdiff_kernel.initialization.terminal s ⦃ b => b = Spec.Initialization.done (absInitialization s storage) ⦄

def InitializationOutcomeRefines : Prop :=
  ∀ {Storage : Type} (s : vdiff_kernel.initialization.Initialization) (storage : Storage),
    vdiff_kernel.initialization.outcome s ⦃ o => absInitOutcome o = Spec.Initialization.outcome (absInitialization s storage) ⦄

def InitializationStepRefines : Prop :=
  ∀ {S Storage : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) (abstract : S → Storage)
    (perform : Spec.Initialization.Action → Storage → Bool × Storage)
    (hp : InitializationSinkSpec inst abstract perform)
    (s : vdiff_kernel.initialization.Initialization) (sink : S)
    (hd : Spec.Initialization.done (absInitialization s (abstract sink)) = false),
    vdiff_kernel.initialization.step inst s sink ⦃ t next =>
      absInitialization t (abstract next) = Spec.Initialization.step perform (absInitialization s (abstract sink)) ⦄

def InitializationLoopRefines : Prop :=
  ∀ {S Storage : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) (abstract : S → Storage)
    (perform : Spec.Initialization.Action → Storage → Bool × Storage)
    (hp : InitializationSinkSpec inst abstract perform)
    (s : vdiff_kernel.initialization.Initialization) (sink : S) (grant used : Usize)
    (hu : used.val ≤ grant.val),
    vdiff_kernel.initialization.advance_loop inst s sink grant used ⦃ t next finalUsed =>
      let expected := Spec.Initialization.advance perform (grant.val - used.val) (absInitialization s (abstract sink))
      absInitialization t (abstract next) = expected.2 ∧
        finalUsed.val = used.val + expected.1 ∧ finalUsed.val ≤ grant.val ⦄

def InitializationAdvanceRefines : Prop :=
  ∀ {S Storage : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) (abstract : S → Storage)
    (perform : Spec.Initialization.Action → Storage → Bool × Storage)
    (hp : InitializationSinkSpec inst abstract perform)
    (s : vdiff_kernel.initialization.Initialization) (sink : S) (grant : Usize),
    vdiff_kernel.initialization.advance inst s sink grant ⦃ report t next =>
      let expected := Spec.Initialization.advance perform grant.val (absInitialization s (abstract sink))
      absInitialization t (abstract next) = expected.2 ∧
        report.work_used.val = expected.1 ∧ report.work_used.val ≤ grant.val ∧
        absInitOutcome report.outcome = Spec.Initialization.outcome expected.2 ⦄

def InitializationRunRefines : Prop :=
  ∀ {S Storage : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) (abstract : S → Storage)
    (perform : Spec.Initialization.Action → Storage → Bool × Storage)
    (hp : InitializationSinkSpec inst abstract perform)
    (grants : List Usize) (s : vdiff_kernel.initialization.Initialization) (sink : S),
    runInitialization inst grants s sink ⦃ used status t next =>
      let expected := Spec.Initialization.advance perform (grants.map (·.val)).sum
        (absInitialization s (abstract sink))
      absInitialization t (abstract next) = expected.2 ∧ used = expected.1 ∧
        absInitOutcome status = Spec.Initialization.outcome expected.2 ⦄

def InitializationObserveRefines : Prop :=
  ∀ {S Storage : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) (abstract : S → Storage)
    (perform : Spec.Initialization.Action → Storage → Bool × Storage)
    (hp : InitializationSinkSpec inst abstract perform)
    (grants : List Usize) (s : vdiff_kernel.initialization.Initialization) (sink : S),
    observeInitialization inst abstract grants s sink ⦃ observed =>
      let expected := Spec.Initialization.advance perform (grants.map (·.val)).sum
        (absInitialization s (abstract sink))
      observed = (expected.1, Spec.Initialization.outcome expected.2, expected.2) ⦄

def InitializationAdvanceZero : Prop :=
  ∀ {S : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S)
    (s : vdiff_kernel.initialization.Initialization) (sink : S),
    vdiff_kernel.initialization.advance inst s sink 0#usize ⦃ report t next =>
      t = s ∧ next = sink ∧ report.work_used.val = 0 ∧
        absInitOutcome report.outcome = Spec.Initialization.outcome (absInitialization s sink) ⦄

def InitializationAdvanceTerminal : Prop :=
  ∀ {S : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S)
    (s : vdiff_kernel.initialization.Initialization) (sink : S) (grant : Usize)
    (hd : Spec.Initialization.done (absInitialization s sink) = true),
    vdiff_kernel.initialization.advance inst s sink grant ⦃ report t next =>
      t = s ∧ next = sink ∧ report.work_used.val = 0 ∧
        absInitOutcome report.outcome = Spec.Initialization.outcome (absInitialization s sink) ⦄

def InitializationAdvanceProgress : Prop :=
  ∀ {S Storage : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) (abstract : S → Storage)
    (perform : Spec.Initialization.Action → Storage → Bool × Storage)
    (hp : InitializationSinkSpec inst abstract perform)
    (s : vdiff_kernel.initialization.Initialization) (sink : S) (grant : Usize)
    (hg : 0 < grant.val) (hd : Spec.Initialization.done (absInitialization s (abstract sink)) = false),
    vdiff_kernel.initialization.advance inst s sink grant ⦃ report _ _ =>
      0 < report.work_used.val ∧ report.work_used.val ≤ grant.val ⦄

def InitializationPartitionsEquivalent : Prop :=
  ∀ {S Storage : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) (abstract : S → Storage)
    (perform : Spec.Initialization.Action → Storage → Bool × Storage)
    (hp : InitializationSinkSpec inst abstract perform)
    (s : vdiff_kernel.initialization.Initialization) (sink : S) (first second : List Usize)
    (hs : (first.map (·.val)).sum = (second.map (·.val)).sum),
    observeInitialization inst abstract first s sink ⦃ x =>
      observeInitialization inst abstract second s sink ⦃ y => x = y ⦄ ⦄

def InitializationRunComplete : Prop :=
  ∀ {S Storage : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) (abstract : S → Storage)
    (perform : Spec.Initialization.Action → Storage → Bool × Storage)
    (hp : InitializationSinkSpec inst abstract perform)
    (s : vdiff_kernel.initialization.Initialization) (sink : S) (grants : List Usize)
    (hg : Spec.Initialization.rank (absInitialization s (abstract sink)) ≤ (grants.map (·.val)).sum),
    observeInitialization inst abstract grants s sink ⦃ observed =>
      observed.1 ≤ (grants.map (·.val)).sum ∧ Spec.Initialization.done observed.2.2 = true ⦄

def InitializationStartSuccess : Prop :=
  ∀ {S Storage : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) (abstract : S → Storage)
    (perform : Spec.Initialization.Action → Storage → Bool × Storage)
    (hp : InitializationSinkSpec inst abstract perform)
    (cells spans : Usize) (sink : S) (grants : List Usize)
    (ha : Spec.Initialization.Accepts perform
      (Spec.Initialization.initial cells.val spans.val (abstract sink)).pending (abstract sink))
    (hg : cells.val + spans.val ≤ (grants.map (·.val)).sum),
    vdiff_kernel.initialization.start cells spans ⦃ s =>
      observeInitialization inst abstract grants s sink ⦃ observed =>
        observed = (cells.val + spans.val, .complete,
          ⟨[], Spec.Initialization.execute perform
            (Spec.Initialization.initial cells.val spans.val (abstract sink)).pending (abstract sink), false⟩) ⦄ ⦄

def FuelSettleReport : Prop :=
  ∀ (ledger : vdiff_kernel.fuel.Ledger) (used : Usize)
    (hv : Spec.Fuel.Valid Usize.max (absLedger ledger))
    (ha : ledger.active = true) (hb : used.val ≤ ledger.grant.val),
    vdiff_kernel.fuel.settle ledger used ⦃ result next => SettledReport ledger next used result ⦄

def SlicedSettlementBridge : Prop :=
  ∀ (ledger : vdiff_kernel.fuel.Ledger)
    (s : sliced.Session) (a : Spec.SlicedDiff.State) (grant : Usize)
    (hs : SessionRel s a) (hv : Spec.Fuel.Valid Usize.max (absLedger ledger))
    (ha : ledger.active = true) (hg : ledger.grant = grant),
    sliced.advance s grant ⦃ r _ =>
      vdiff_kernel.fuel.settle ledger r.1.work_used ⦃ result next =>
        SettledReport ledger next r.1.work_used result ⦄ ⦄

def InitializationSettlementBridge : Prop :=
  ∀ {S Storage : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) (abstract : S → Storage)
    (perform : Spec.Initialization.Action → Storage → Bool × Storage)
    (hp : InitializationSinkSpec inst abstract perform)
    (ledger : vdiff_kernel.fuel.Ledger) (s : vdiff_kernel.initialization.Initialization)
    (sink : S) (grant : Usize) (hv : Spec.Fuel.Valid Usize.max (absLedger ledger))
    (ha : ledger.active = true) (hg : ledger.grant = grant),
    vdiff_kernel.initialization.advance inst s sink grant ⦃ report _ _ =>
      vdiff_kernel.fuel.settle ledger report.work_used ⦃ result next =>
        SettledReport ledger next report.work_used result ⦄ ⦄

open Spec.Initialization in
def InitializationSpecRankDecreases : Prop :=
  ∀ {Storage : Type} (perform : Action → Storage → Bool × Storage) (s : State Storage)
    (h : done s = false),
    rank (step perform s) < rank s

open Spec.Initialization in
def InitializationSpecBounded : Prop :=
  ∀ {Storage : Type} (perform : Action → Storage → Bool × Storage) (fuel : Nat) (s : State Storage),
    (advance perform fuel s).1 ≤ fuel

open Spec.Initialization in
def InitializationSpecProgress : Prop :=
  ∀ {Storage : Type} (perform : Action → Storage → Bool × Storage) (fuel : Nat) (s : State Storage)
    (hf : 0 < fuel) (h : done s = false),
    0 < (advance perform fuel s).1

open Spec.Initialization in
def InitializationSpecPartitions : Prop :=
  ∀ {Storage : Type} (perform : Action → Storage → Bool × Storage) (grants : List Nat) (s : State Storage),
    partitions perform grants s = advance perform grants.sum s

open Spec.Initialization in
def InitializationSpecComplete : Prop :=
  ∀ {Storage : Type} (perform : Action → Storage → Bool × Storage) (fuel : Nat) (s : State Storage)
    (hf : rank s ≤ fuel),
    done (advance perform fuel s).2 = true

open Spec.Initialization in
def InitializationSpecSuccess : Prop :=
  ∀ {Storage : Type} (perform : Action → Storage → Bool × Storage)
    (pending : List Action) (storage : Storage) (fuel : Nat)
    (ha : Accepts perform pending storage) (hf : pending.length ≤ fuel),
    advance perform fuel ⟨pending, storage, false⟩ =
      (pending.length, ⟨[], execute perform pending storage, false⟩)

/-! M1e job coordinator claims: the independent Nat model (44 specification
    statements), the extracted refinements (15) and six public claims. -/

def CoordinatorSpecAdmitOkIff : Prop :=
  ∀ (job : Spec.Coordinator.JobRef) (total cleanup : Nat) (c : Spec.Coordinator.Coordinator),
    Spec.Coordinator.admit job total cleanup = .ok c ↔ cleanup ≤ total ∧ c = ⟨job, ⟨total - cleanup, cleanup, 0, false, false⟩, .preparing⟩

def CoordinatorSpecAdmitValid : Prop :=
  ∀ (job : Spec.Coordinator.JobRef) (total cleanup max : Nat) (c : Spec.Coordinator.Coordinator) (ht : total ≤ max) (h : Spec.Coordinator.admit job total cleanup = .ok c),
    Spec.Coordinator.Valid max c ∧ Spec.Fuel.potential c.ledger = total ∧ c.phase = .preparing ∧ c.job = job

def CoordinatorSpecReserveValid : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (requested minimum max : Nat) (h : Spec.Coordinator.Valid max c),
    Spec.Coordinator.Valid max (Spec.Coordinator.reserve c who requested minimum).2 ∧ Spec.Fuel.potential (Spec.Coordinator.reserve c who requested minimum).2.ledger = Spec.Fuel.potential c.ledger

def CoordinatorSpecReserveSuccess : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (requested minimum grant : Nat) (t : Spec.Coordinator.Coordinator) (h : Spec.Coordinator.reserve c who requested minimum = (.ok grant, t)),
    grant ≤ requested ∧ grant ≤ Spec.Fuel.balance c.ledger ∧ minimum > 0 ∧ (requested > 0 → minimum ≤ grant) ∧ t.phase = c.phase ∧ t.job = c.job ∧ t.ledger = { c.ledger with grant, active := true }

def CoordinatorSpecReserveTerminal : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (requested minimum : Nat) (hcorr : Spec.Coordinator.correlated c who = true) (hp : c.phase = .done ∨ c.phase = .failed),
    Spec.Coordinator.reserve c who requested minimum = (.error .terminal, c)

def CoordinatorSpecReserveCorrelation : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (requested minimum : Nat) (hcorr : Spec.Coordinator.correlated c who = false),
    Spec.Coordinator.reserve c who requested minimum = (.error .correlation, c)

def CoordinatorSpecReserveError : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (requested minimum : Nat) (e : Spec.Coordinator.Error) (t : Spec.Coordinator.Coordinator) (h : Spec.Coordinator.reserve c who requested minimum = (.error e, t)),
    t = c

def CoordinatorSpecSettleValid : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (used max : Nat) (h : Spec.Coordinator.Valid max c),
    Spec.Coordinator.Valid max (Spec.Coordinator.settle c who used).2 ∧ Spec.Fuel.potential (Spec.Coordinator.settle c who used).2.ledger ≤ Spec.Fuel.potential c.ledger

def CoordinatorSpecSettleCharges : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (used max : Nat) (t : Spec.Coordinator.Coordinator) (hv : Spec.Coordinator.Valid max c) (h : Spec.Coordinator.settle c who used = (.ok (), t)),
    Spec.Fuel.potential t.ledger + used = Spec.Fuel.potential c.ledger ∧ t.phase = c.phase ∧ t.job = c.job ∧ t.ledger.active = false ∧ t.ledger.grant = 0 ∧ t.ledger.cleaning = c.ledger.cleaning ∧ (c.ledger.cleaning = false → t.ledger.cleanup = c.ledger.cleanup) ∧ (c.ledger.cleaning = true → t.ledger.computation = c.ledger.computation)

def CoordinatorSpecSettleError : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (used : Nat) (e : Spec.Coordinator.Error) (t : Spec.Coordinator.Coordinator) (h : Spec.Coordinator.settle c who used = (.error e, t)),
    t = c

def CoordinatorSpecEnterSuccess : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (prev dst : Spec.Coordinator.Phase) (hcorr : Spec.Coordinator.correlated c who = true) (hp : c.phase = prev) (ha : c.ledger.active = false),
    Spec.Coordinator.enter c who prev dst = (.ok (), { c with phase := dst })

def CoordinatorSpecEnterWrongPhase : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (prev dst : Spec.Coordinator.Phase) (hcorr : Spec.Coordinator.correlated c who = true) (hp : c.phase != prev),
    Spec.Coordinator.enter c who prev dst = (.error .phase, c)

def CoordinatorSpecEnterBlocked : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (prev dst : Spec.Coordinator.Phase) (hcorr : Spec.Coordinator.correlated c who = true) (hp : c.phase = prev) (ha : c.ledger.active = true),
    Spec.Coordinator.enter c who prev dst = (.error (.fuel .activeGrant), c)

def CoordinatorSpecEnterCorrelation : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (prev dst : Spec.Coordinator.Phase) (hcorr : Spec.Coordinator.correlated c who = false),
    Spec.Coordinator.enter c who prev dst = (.error .correlation, c)

def CoordinatorSpecEnterError : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (prev dst : Spec.Coordinator.Phase) (e : Spec.Coordinator.Error) (t : Spec.Coordinator.Coordinator) (h : Spec.Coordinator.enter c who prev dst = (.error e, t)),
    t = c

def CoordinatorSpecEnterValid : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (prev dst : Spec.Coordinator.Phase) (max : Nat) (h : Spec.Coordinator.Valid max c),
    Spec.Coordinator.Valid max (Spec.Coordinator.enter c who prev dst).2 ∧ Spec.Fuel.potential (Spec.Coordinator.enter c who prev dst).2.ledger = Spec.Fuel.potential c.ledger

def CoordinatorSpecCleanupSuccess : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (hcorr : Spec.Coordinator.correlated c who = true) (hp : c.phase ≠ .done) (ha : c.ledger.active = false),
    Spec.Coordinator.startCleanup c who = (.ok (), { c with ledger := { c.ledger with cleaning := true }, phase := .cleaning })

def CoordinatorSpecCleanupIdempotent : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (hcorr : Spec.Coordinator.correlated c who = true) (hp : c.phase = .cleaning) (hcl : c.ledger.cleaning = true) (ha : c.ledger.active = false),
    Spec.Coordinator.startCleanup c who = (.ok (), c)

def CoordinatorSpecCleanupTerminal : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (hcorr : Spec.Coordinator.correlated c who = true) (hp : c.phase = .done),
    Spec.Coordinator.startCleanup c who = (.error .terminal, c)

def CoordinatorSpecCleanupError : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (e : Spec.Coordinator.Error) (t : Spec.Coordinator.Coordinator) (h : Spec.Coordinator.startCleanup c who = (.error e, t)),
    t = c

def CoordinatorSpecCleanupValid : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (max : Nat) (h : Spec.Coordinator.Valid max c),
    Spec.Coordinator.Valid max (Spec.Coordinator.startCleanup c who).2 ∧ Spec.Fuel.potential (Spec.Coordinator.startCleanup c who).2.ledger = Spec.Fuel.potential c.ledger

def CoordinatorSpecFailLatches : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (hcorr : Spec.Coordinator.correlated c who = true) (hp : Spec.Coordinator.computation c.phase = true) (ha : c.ledger.active = false),
    Spec.Coordinator.fail c who = (.ok (), { c with phase := .failed })

def CoordinatorSpecFailIdempotent : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (hcorr : Spec.Coordinator.correlated c who = true) (hp : c.phase = .failed) (ha : c.ledger.active = false),
    Spec.Coordinator.fail c who = (.ok (), c)

def CoordinatorSpecFailRejects : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (hcorr : Spec.Coordinator.correlated c who = true) (hp : Spec.Coordinator.computation c.phase = false) (hne : c.phase != .failed),
    Spec.Coordinator.fail c who = (.error .phase, c)

def CoordinatorSpecFailBlocked : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (hcorr : Spec.Coordinator.correlated c who = true) (hp : Spec.Coordinator.computation c.phase = true) (ha : c.ledger.active = true),
    Spec.Coordinator.fail c who = (.error (.fuel .activeGrant), c)

def CoordinatorSpecFailBlocksReserve : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (requested minimum : Nat) (hcorr : Spec.Coordinator.correlated c who = true) (hp : c.phase = .failed),
    Spec.Coordinator.reserve c who requested minimum = (.error .terminal, c)

def CoordinatorSpecFailError : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (e : Spec.Coordinator.Error) (t : Spec.Coordinator.Coordinator) (h : Spec.Coordinator.fail c who = (.error e, t)),
    t = c

def CoordinatorSpecFailValid : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (max : Nat) (h : Spec.Coordinator.Valid max c),
    Spec.Coordinator.Valid max (Spec.Coordinator.fail c who).2 ∧ Spec.Fuel.potential (Spec.Coordinator.fail c who).2.ledger = Spec.Fuel.potential c.ledger

def CoordinatorSpecFinishSuccess : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (hcorr : Spec.Coordinator.correlated c who = true) (hp : c.phase = .cleaning) (ha : c.ledger.active = false),
    Spec.Coordinator.finish c who = (.ok (), { c with phase := .done })

def CoordinatorSpecFinishError : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (e : Spec.Coordinator.Error) (t : Spec.Coordinator.Coordinator) (h : Spec.Coordinator.finish c who = (.error e, t)),
    t = c

def CoordinatorSpecFinishValid : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (max : Nat) (h : Spec.Coordinator.Valid max c),
    Spec.Coordinator.Valid max (Spec.Coordinator.finish c who).2 ∧ Spec.Fuel.potential (Spec.Coordinator.finish c who).2.ledger = Spec.Fuel.potential c.ledger

def CoordinatorSpecTerminalIdentity : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (requested minimum used : Nat) (hcorr : Spec.Coordinator.correlated c who = true) (hp : c.phase = .done) (ha : c.ledger.active = false),
    Spec.Coordinator.reserve c who requested minimum = (.error .terminal, c) ∧ Spec.Coordinator.settle c who used = (.error (.fuel .noGrant), c) ∧ Spec.Coordinator.enterDiffing c who = (.error .phase, c) ∧ Spec.Coordinator.enterChecking c who = (.error .phase, c) ∧ Spec.Coordinator.enterEncoding c who = (.error .phase, c) ∧ Spec.Coordinator.startCleanup c who = (.error .terminal, c) ∧ Spec.Coordinator.fail c who = (.error .phase, c) ∧ Spec.Coordinator.finish c who = (.error .phase, c)

def CoordinatorSpecReservePhase : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (requested minimum : Nat),
    (Spec.Coordinator.reserve c who requested minimum).2.phase = c.phase

def CoordinatorSpecSettlePhase : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (who : Spec.Coordinator.JobRef) (used : Nat),
    (Spec.Coordinator.settle c who used).2.phase = c.phase

def CoordinatorSpecNextValid : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (a : Spec.Coordinator.Action) (max : Nat) (h : Spec.Coordinator.Valid max c),
    Spec.Coordinator.Valid max (Spec.Coordinator.next c a) ∧ Spec.Fuel.potential (Spec.Coordinator.next c a).ledger ≤ Spec.Fuel.potential c.ledger

def CoordinatorSpecRunBounded : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (actions : List Spec.Coordinator.Action) (max : Nat) (h : Spec.Coordinator.Valid max c),
    Spec.Coordinator.Valid max (Spec.Coordinator.run c actions) ∧ Spec.Fuel.potential (Spec.Coordinator.run c actions).ledger ≤ Spec.Fuel.potential c.ledger

def CoordinatorSpecNextCleaning : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (a : Spec.Coordinator.Action) (h : c.ledger.cleaning = true),
    (Spec.Coordinator.next c a).ledger.cleaning = true

def CoordinatorSpecRunCleanup : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (actions : List Spec.Coordinator.Action) (h : c.ledger.cleaning = true),
    (Spec.Coordinator.run c actions).ledger.cleaning = true

def CoordinatorSpecNextDone : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (a : Spec.Coordinator.Action) (h : c.phase = .done),
    (Spec.Coordinator.next c a).phase = .done

def CoordinatorSpecRunDone : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (actions : List Spec.Coordinator.Action) (h : c.phase = .done),
    (Spec.Coordinator.run c actions).phase = .done

def CoordinatorSpecNextFailed : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (a : Spec.Coordinator.Action) (h : c.phase = .failed),
    (Spec.Coordinator.next c a).phase = .failed ∨ (Spec.Coordinator.next c a).phase = .cleaning

def CoordinatorSpecNextCleaningPhase : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (a : Spec.Coordinator.Action) (h : c.phase = .cleaning),
    (Spec.Coordinator.next c a).phase = .cleaning ∨ (Spec.Coordinator.next c a).phase = .done

def CoordinatorSpecRunCleaningPhase : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (actions : List Spec.Coordinator.Action) (h : c.phase = .cleaning),
    (Spec.Coordinator.run c actions).phase = .cleaning ∨ (Spec.Coordinator.run c actions).phase = .done

def CoordinatorSpecRunFailed : Prop :=
  ∀ (c : Spec.Coordinator.Coordinator) (actions : List Spec.Coordinator.Action) (h : c.phase = .failed),
    (Spec.Coordinator.run c actions).phase = .failed ∨ (Spec.Coordinator.run c actions).phase = .cleaning ∨ (Spec.Coordinator.run c actions).phase = .done

def CoordinatorPhaseEqSpec : Prop :=
  ∀ (a b : vdiff_contracts.coordinator.Phase),
    vdiff_contracts.coordinator.phase_eq a b ⦃ r => r = decide (absCoordinatorPhase a = absCoordinatorPhase b) ⦄

def CoordinatorComputationPhaseSpec : Prop :=
  ∀ (p : vdiff_contracts.coordinator.Phase),
    vdiff_contracts.coordinator.computation_phase p ⦃ r => r = Spec.Coordinator.computation (absCoordinatorPhase p) ⦄

def CoordinatorCorrelatedSpec : Prop :=
  ∀ (c : vdiff_kernel.coordinator.Coordinator) (who : vdiff_contracts.coordinator.JobRef),
    vdiff_kernel.coordinator.correlated c who ⦃ r => r = Spec.Coordinator.correlated (absCoordinator c) (absJobRef who) ⦄

def CoordinatorActiveSpec : Prop :=
  ∀ (c : vdiff_kernel.coordinator.Coordinator),
    vdiff_kernel.coordinator.active c ⦃ r => r = (absLedger c.ledger).active ⦄

def CoordinatorAdmitRefines : Prop :=
  ∀ (job : vdiff_contracts.coordinator.JobRef) (total cleanup : Usize),
    vdiff_kernel.coordinator.admit job total cleanup ⦃ r => absCoordinatorResult absCoordinator r = Spec.Coordinator.admit (absJobRef job) total.val cleanup.val ⦄

def CoordinatorReserveRefines : Prop :=
  ∀ (c : vdiff_kernel.coordinator.Coordinator) (who : vdiff_contracts.coordinator.JobRef) (requested minimum : Usize),
    vdiff_kernel.coordinator.reserve c who requested minimum ⦃ r t => (absCoordinatorResult (·.val) r, absCoordinator t) = Spec.Coordinator.reserve (absCoordinator c) (absJobRef who) requested.val minimum.val ⦄

def CoordinatorSettleRefines : Prop :=
  ∀ (c : vdiff_kernel.coordinator.Coordinator) (who : vdiff_contracts.coordinator.JobRef) (used : Usize) (hv : Spec.Coordinator.Valid Usize.max (absCoordinator c)),
    vdiff_kernel.coordinator.settle c who used ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = Spec.Coordinator.settle (absCoordinator c) (absJobRef who) used.val ⦄

def CoordinatorEnterRefines : Prop :=
  ∀ (c : vdiff_kernel.coordinator.Coordinator) (who : vdiff_contracts.coordinator.JobRef) (prev dst : vdiff_contracts.coordinator.Phase),
    vdiff_kernel.coordinator.enter c who prev dst ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = Spec.Coordinator.enter (absCoordinator c) (absJobRef who) (absCoordinatorPhase prev) (absCoordinatorPhase dst) ⦄

def CoordinatorEnterDiffingRefines : Prop :=
  ∀ (c : vdiff_kernel.coordinator.Coordinator) (who : vdiff_contracts.coordinator.JobRef),
    vdiff_kernel.coordinator.enter_diffing c who ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = Spec.Coordinator.enterDiffing (absCoordinator c) (absJobRef who) ⦄

def CoordinatorEnterCheckingRefines : Prop :=
  ∀ (c : vdiff_kernel.coordinator.Coordinator) (who : vdiff_contracts.coordinator.JobRef),
    vdiff_kernel.coordinator.enter_checking c who ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = Spec.Coordinator.enterChecking (absCoordinator c) (absJobRef who) ⦄

def CoordinatorEnterEncodingRefines : Prop :=
  ∀ (c : vdiff_kernel.coordinator.Coordinator) (who : vdiff_contracts.coordinator.JobRef),
    vdiff_kernel.coordinator.enter_encoding c who ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = Spec.Coordinator.enterEncoding (absCoordinator c) (absJobRef who) ⦄

def CoordinatorStartCleanupRefines : Prop :=
  ∀ (c : vdiff_kernel.coordinator.Coordinator) (who : vdiff_contracts.coordinator.JobRef),
    vdiff_kernel.coordinator.start_cleanup c who ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = Spec.Coordinator.startCleanup (absCoordinator c) (absJobRef who) ⦄

def CoordinatorFailRefines : Prop :=
  ∀ (c : vdiff_kernel.coordinator.Coordinator) (who : vdiff_contracts.coordinator.JobRef),
    vdiff_kernel.coordinator.fail c who ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = Spec.Coordinator.fail (absCoordinator c) (absJobRef who) ⦄

def CoordinatorFinishRefines : Prop :=
  ∀ (c : vdiff_kernel.coordinator.Coordinator) (who : vdiff_contracts.coordinator.JobRef),
    vdiff_kernel.coordinator.finish c who ⦃ r t => (absCoordinatorResult id r, absCoordinator t) = Spec.Coordinator.finish (absCoordinator c) (absJobRef who) ⦄

def CoordinatorSnapshotRefines : Prop :=
  ∀ (c : vdiff_kernel.coordinator.Coordinator),
    vdiff_kernel.coordinator.snapshot c ⦃ r => absCoordinatorSnapshot r = Spec.Coordinator.observe (absCoordinator c) ⦄

def CoordinatorAdmitSuccess : Prop :=
  ∀ (job : vdiff_contracts.coordinator.JobRef) (total cleanup : Usize) (hc : cleanup.val ≤ total.val),
    vdiff_kernel.coordinator.admit job total cleanup ⦃ r => ∃ c, r = .Ok c ∧
      Spec.Coordinator.Valid Usize.max (absCoordinator c) ∧
      Spec.Fuel.potential (absLedger c.ledger) = total.val ∧
      (absCoordinator c).phase = .preparing ∧
      (absCoordinator c).job = absJobRef job ⦄

def CoordinatorAdmitRejects : Prop :=
  ∀ (job : vdiff_contracts.coordinator.JobRef) (total cleanup : Usize) (hc : total.val < cleanup.val),
    vdiff_kernel.coordinator.admit job total cleanup ⦃ r => r = .Err .CleanupLimit ⦄

def CoordinatorReserveSuccess : Prop :=
  ∀ (c : vdiff_kernel.coordinator.Coordinator) (who : vdiff_contracts.coordinator.JobRef)
    (requested minimum : Usize)
    (hc : Spec.Coordinator.correlated (absCoordinator c) (absJobRef who) = true)
    (hd : (absCoordinator c).phase ≠ .done) (hf : (absCoordinator c).phase ≠ .failed)
    (ha : c.ledger.active = false) (hm : minimum.val > 0)
    (hr : minimum.val ≤ requested.val) (hb : minimum.val ≤ Spec.Fuel.balance (absLedger c.ledger)),
    vdiff_kernel.coordinator.reserve c who requested minimum ⦃ r t => ∃ grant,
      r = .Ok grant ∧ grant.val = min requested.val (Spec.Fuel.balance (absLedger c.ledger)) ∧
      absLedger t.ledger = { absLedger c.ledger with grant := grant.val, active := true } ∧
      (absCoordinator t).phase = (absCoordinator c).phase ⦄

def CoordinatorReserveBounds : Prop :=
  ∀ (c : vdiff_kernel.coordinator.Coordinator) (who : vdiff_contracts.coordinator.JobRef)
    (requested minimum : Usize),
    vdiff_kernel.coordinator.reserve c who requested minimum ⦃ r t => ∀ grant, r = .Ok grant →
      grant.val ≤ requested.val ∧ grant.val ≤ Spec.Fuel.balance (absLedger c.ledger) ∧
      minimum.val > 0 ∧ (requested.val > 0 → minimum.val ≤ grant.val) ∧
      (absCoordinator t).phase = (absCoordinator c).phase ∧
      absLedger t.ledger = { absLedger c.ledger with grant := grant.val, active := true } ⦄

def CoordinatorSettleCharges : Prop :=
  ∀ (c : vdiff_kernel.coordinator.Coordinator) (who : vdiff_contracts.coordinator.JobRef)
    (used : Usize) (hv : Spec.Coordinator.Valid Usize.max (absCoordinator c)),
    vdiff_kernel.coordinator.settle c who used ⦃ r t => r = .Ok () →
      Spec.Fuel.potential (absLedger t.ledger) + used.val = Spec.Fuel.potential (absLedger c.ledger) ∧
      (absCoordinator t).phase = (absCoordinator c).phase ∧
      t.ledger.active = false ∧ t.ledger.grant.val = 0 ∧
      t.ledger.cleaning = c.ledger.cleaning ∧
      (c.ledger.cleaning = false → t.ledger.cleanup = c.ledger.cleanup) ∧
      (c.ledger.cleaning = true → t.ledger.computation = c.ledger.computation) ⦄

def CoordinatorErrorsAtomic : Prop :=
  ∀ (c : vdiff_kernel.coordinator.Coordinator) (who : vdiff_contracts.coordinator.JobRef)
    (requested minimum used : Usize) (prev dst : vdiff_contracts.coordinator.Phase)
    (hv : Spec.Coordinator.Valid Usize.max (absCoordinator c)),
    (vdiff_kernel.coordinator.reserve c who requested minimum ⦃ r t =>
      ∀ e, r = .Err e → absCoordinator t = absCoordinator c ⦄) ∧
    (vdiff_kernel.coordinator.settle c who used ⦃ r t =>
      ∀ e, r = .Err e → absCoordinator t = absCoordinator c ⦄) ∧
    (vdiff_kernel.coordinator.enter c who prev dst ⦃ r t =>
      ∀ e, r = .Err e → absCoordinator t = absCoordinator c ⦄) ∧
    (vdiff_kernel.coordinator.start_cleanup c who ⦃ r t =>
      ∀ e, r = .Err e → absCoordinator t = absCoordinator c ⦄) ∧
    (vdiff_kernel.coordinator.fail c who ⦃ r t =>
      ∀ e, r = .Err e → absCoordinator t = absCoordinator c ⦄) ∧
    (vdiff_kernel.coordinator.finish c who ⦃ r t =>
      ∀ e, r = .Err e → absCoordinator t = absCoordinator c ⦄)

/-! M1e bounded strict checking (ADR 0013): refinement claims. -/

def CheckingTerminalSpec : Prop :=
  ∀ (source target : Slice U8) (spans : Slice vdiff_contracts.span.Span) (c : plan.Cursor),
    plan.terminal c ⦃ b => b = Spec.Checking.terminal (absCursor source target spans c) ⦄

def CheckingStartSpec : Prop :=
  ∀ (source target : Slice U8) (spans : Slice vdiff_contracts.span.Span) (policy : vdiff_contracts.plan.PolicyId),
    plan.start source target spans policy ⦃ s => s.source = source ∧ s.target = target ∧ s.spans = spans ∧ s.policy = policy ∧ absSession s = Spec.Checking.initial (spans.val.map absSpan) source.val target.val ∧ Good source target spans s.cursor ⦄

def CheckingFinishSpec : Prop :=
  ∀ (source target : Slice U8) (spans : Slice vdiff_contracts.span.Span) (c : plan.Cursor) (hg : Good source target spans c) (hi : c.index.val = spans.val.length) (hc : c.comparing = false) (he : c.error = none) (hd : c.complete = false),
    plan.finish source target c ⦃ c' => absCursor source target spans c' = Spec.Checking.finishCoverage (absCursor source target spans c) ∧ c'.index = c.index ∧ c'.s = c.s ∧ c'.t = c.t ∧ c'.comparing = c.comparing ⦄

def CheckingCompareSpec : Prop :=
  ∀ (source target : Slice U8) (spans : Slice vdiff_contracts.span.Span) (c : plan.Cursor) (hg : Good source target spans c) (hc : c.comparing = true) (he : c.error = none) (hd : c.complete = false),
    plan.compare source target spans c ⦃ c' => absCursor source target spans c' = Spec.Checking.compareByte (absCursor source target spans c) ∧ c'.index.val ≤ spans.val.length ∧ c'.s.val ≤ source.val.length ∧ c'.t.val ≤ target.val.length ⦄

def CheckingInspectSpec : Prop :=
  ∀ (source target : Slice U8) (spans : Slice vdiff_contracts.span.Span) (c : plan.Cursor) (hg : Good source target spans c) (hidx : c.index.val < spans.val.length) (hc : c.comparing = false) (he : c.error = none) (hd : c.complete = false),
    plan.inspect source target spans c ⦃ c' => absCursor source target spans c' = Spec.Checking.inspectSpan (absCursor source target spans c) ∧ c'.index.val ≤ spans.val.length ∧ c'.s.val ≤ source.val.length ∧ c'.t.val ≤ target.val.length ⦄

def CheckingUnitSpec : Prop :=
  ∀ (s : plan.CheckSession) (hg : Good s.source s.target s.spans s.cursor),
    plan.unit s ⦃ s' => s'.source = s.source ∧ s'.target = s.target ∧ s'.spans = s.spans ∧ s'.policy = s.policy ∧ absSession s' = Spec.Checking.step (absSession s) ∧ Good s'.source s'.target s'.spans s'.cursor ⦄

def CheckingOutcomeSpec : Prop :=
  ∀ (source target : Slice U8) (spans : Slice vdiff_contracts.span.Span) (c : plan.Cursor),
    plan.outcome c ⦃ o => absOutcome o = if Spec.Checking.terminal (absCursor source target spans c) then some (Spec.Checking.meaning (absCursor source target spans c)) else none ⦄

def CheckingConcludeSpec : Prop :=
  ∀ (s : plan.CheckSession) (ht : Spec.Checking.terminal (absSession s) = true),
    plan.conclude s ⦃ r => absPlanResult id r = (Spec.Checking.meaning (absSession s)).map (fun _ => ({ source := s.source, target := s.target, spans := s.spans, policy := s.policy } : plan.ValidatedPlan)) ⦄

def CheckingValidateLoopAux : Prop :=
  ∀ (n : ℕ),
    ∀ (src tgt : Slice U8) (sp : Slice vdiff_contracts.span.Span) (pol : vdiff_contracts.plan.PolicyId) (c : plan.Cursor), Good src tgt sp c → Spec.Checking.rank (absCursor src tgt sp c) ≤ n → plan.validate_loop src tgt sp pol c ⦃ r => r.1 = src ∧ r.2.1 = tgt ∧ r.2.2.1 = sp ∧ r.2.2.2.1 = pol ∧ Spec.Checking.terminal (absCursor src tgt sp r.2.2.2.2) = true ∧ Spec.Checking.meaning (absCursor src tgt sp r.2.2.2.2) = Spec.Checking.meaning (absCursor src tgt sp c) ∧ Good src tgt sp r.2.2.2.2 ⦄

def CheckingAdvanceLoopAux : Prop :=
  ∀ (k : ℕ),
    ∀ (grant used : Usize) (src tgt : Slice U8) (sp : Slice vdiff_contracts.span.Span) (pol : vdiff_contracts.plan.PolicyId) (c : plan.Cursor), Good src tgt sp c → grant.val - used.val = k → used.val ≤ grant.val → plan.advance_loop grant src tgt sp pol c used ⦃ r => r.1 = src ∧ r.2.1 = tgt ∧ r.2.2.1 = sp ∧ r.2.2.2.1 = pol ∧ r.2.2.2.2.2.val = used.val + (Spec.Slicing.drive Spec.Checking.step Spec.Checking.terminal k (absCursor src tgt sp c)).1 ∧ absCursor src tgt sp r.2.2.2.2.1 = (Spec.Slicing.drive Spec.Checking.step Spec.Checking.terminal k (absCursor src tgt sp c)).2 ∧ Good src tgt sp r.2.2.2.2.1 ⦄

def CheckingAdvanceSpec : Prop :=
  ∀ (s : plan.CheckSession) (grant : Usize) (hg : Good s.source s.target s.spans s.cursor),
    plan.advance s grant ⦃ (rep, s') => rep.work_used.val = (Spec.Slicing.drive Spec.Checking.step Spec.Checking.terminal grant.val (absSession s)).1 ∧ absSession s' = (Spec.Slicing.drive Spec.Checking.step Spec.Checking.terminal grant.val (absSession s)).2 ∧ absOutcome rep.outcome = (if Spec.Checking.terminal (absSession s') then some (Spec.Checking.meaning (absSession s')) else none) ∧ Good s'.source s'.target s'.spans s'.cursor ∧ s'.source = s.source ∧ s'.target = s.target ∧ s'.spans = s.spans ∧ s'.policy = s.policy ⦄

def CheckingIntoPlanSpec : Prop :=
  ∀ (s : plan.CheckSession),
    plan.into_plan s ⦃ r => r.isSome = Spec.Checking.terminal (absSession s) ∧ ∀ res, r = some res → absPlanResult id res = (Spec.Checking.meaning (absSession s)).map (fun _ => ({ source := s.source, target := s.target, spans := s.spans, policy := s.policy } : plan.ValidatedPlan)) ⦄

/-! M1e bounded strict checking (ADR 0013): specification claims. -/

def CheckingSpecRun : Prop :=
  ∀ {α : Type} [DecidableEq α] (spans : List Spec.Span) (a b : List α) (fuel : ℕ),
    Spec.Checking.rank (Spec.Checking.initial spans a b) ≤ fuel →
    Spec.Checking.terminal (Spec.Slicing.drive Spec.Checking.step Spec.Checking.terminal fuel
      (Spec.Checking.initial spans a b)).2 = true ∧
    Spec.Checking.meaning (Spec.Slicing.drive Spec.Checking.step Spec.Checking.terminal fuel
      (Spec.Checking.initial spans a b)).2 = Spec.Plan.check a b spans

def CheckingSpecOkIff : Prop :=
  ∀ {α : Type} [DecidableEq α] (spans : List Spec.Span) (a b : List α) (fuel : ℕ),
    Spec.Checking.rank (Spec.Checking.initial spans a b) ≤ fuel →
    (Spec.Checking.meaning (Spec.Slicing.drive Spec.Checking.step Spec.Checking.terminal fuel
      (Spec.Checking.initial spans a b)).2 = .ok () ↔ Spec.Plan.Valid a b spans)

def CheckingSpecPartitions : Prop :=
  ∀ {α : Type} [DecidableEq α] (grants₁ grants₂ : List ℕ) (st : Spec.Checking.State α),
    grants₁.sum = grants₂.sum →
    Spec.Slicing.partition Spec.Checking.step Spec.Checking.terminal grants₁ st =
      Spec.Slicing.partition Spec.Checking.step Spec.Checking.terminal grants₂ st

def CheckingSpecCompletes : Prop :=
  ∀ {α : Type} [DecidableEq α] (grants : List ℕ) (st : Spec.Checking.State α),
    Spec.Checking.Inv st → Spec.Checking.rank st ≤ grants.sum →
    Spec.Checking.terminal (Spec.Slicing.partition Spec.Checking.step Spec.Checking.terminal
      grants st).2 = true ∧
    Spec.Checking.meaning (Spec.Slicing.partition Spec.Checking.step Spec.Checking.terminal
      grants st).2 = Spec.Checking.meaning st ∧
    (Spec.Slicing.partition Spec.Checking.step Spec.Checking.terminal grants st).1 ≤
      Spec.Checking.rank st

def CheckingSpecBounded : Prop :=
  ∀ {α : Type} [DecidableEq α] (fuel : ℕ) (st : Spec.Checking.State α),
    (Spec.Slicing.drive Spec.Checking.step Spec.Checking.terminal fuel st).1 ≤ fuel

def CheckingSpecStep : Prop :=
  ∀ {α : Type} [DecidableEq α] (st : Spec.Checking.State α),
    Spec.Checking.Inv st → Spec.Checking.terminal st = false →
    Spec.Checking.Inv (Spec.Checking.step st) ∧
    Spec.Checking.rank (Spec.Checking.step st) < Spec.Checking.rank st ∧
    Spec.Checking.meaning (Spec.Checking.step st) = Spec.Checking.meaning st

def CheckingAdvanceBounded : Prop :=
  ∀ (s : plan.CheckSession) (grant : Usize),
    Good s.source s.target s.spans s.cursor →
    plan.advance s grant ⦃ (rep, _) => rep.work_used.val ≤ grant.val ⦄

def CheckingPartitionsEquivalent : Prop :=
  ∀ (grants₁ grants₂ : List ℕ) (st : Spec.Checking.State U8),
    grants₁.sum = grants₂.sum →
    Spec.Slicing.partition Spec.Checking.step Spec.Checking.terminal grants₁ st =
      Spec.Slicing.partition Spec.Checking.step Spec.Checking.terminal grants₂ st


end VerifiedDiff.Statements
