import VerifiedDiff.Refinement.Apply
import VerifiedDiff.Refinement.Diff
import VerifiedDiff.Refinement.Normalization
import VerifiedDiff.Refinement.Vdp1Apply
import VerifiedDiff.Spec.Cost
import VerifiedDiff.Proofs.Plan
import VerifiedDiff.Refinement.Plan
import VerifiedDiff.Refinement.Checking
import VerifiedDiff.Refinement.Encoding
import VerifiedDiff.Refinement.Spool
import VerifiedDiff.Refinement.Admission
import VerifiedDiff.Refinement.Workspace
import VerifiedDiff.Refinement.Initialization
import VerifiedDiff.Refinement.Preparation
import VerifiedDiff.Refinement.Fuel
import VerifiedDiff.Refinement.SlicedDiff
import VerifiedDiff.Refinement.Finalize
import VerifiedDiff.Refinement.Coordinator

open Aeneas Aeneas.Std Result WP VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust
open VerifiedDiff.Refinement

namespace VerifiedDiff

/-- Every represented program terminates with either success or a typed Rust
    error. There is no model-level panic, failed check, or divergence. -/
theorem apply_terminates (source : Slice U8)
    (program : vdiff_contracts.patch.PatchProgram) (out : Slice U8) :
    apply.apply source program out ⦃ _ _ => True ⦄ := by
  apply spec_mono (apply_refines source program out)
  simp

/-- Nonvacuous success: semantic validity and enough capacity imply success,
    the exact target bytes, and preservation of the unused output region. -/
theorem apply_success (source : Slice U8)
    (program : vdiff_contracts.patch.PatchProgram) (out : Slice U8) (target : List U8)
    (valid : Spec.ProgramValid source.val program.literals.val
      (program.operations.val.map absOp) target)
    (capacity : target.length ≤ out.length) :
    apply.apply source program out
      ⦃ result buffer => absResult (fun n => n.val) result = .ok target.length ∧
        buffer.val = target ++ out.val.drop target.length ⦄ := by
  apply spec_mono (apply_refines source program out)
  rintro ⟨result, buffer⟩ h
  have hs := Spec.run_success source.val program.literals.val
    (program.operations.val.map absOp) 0 0 out.val target (by omega)
    (by simpa using valid) (by simpa using capacity)
  simp only [Spec.apply] at h
  rw [hs] at h
  simpa [Spec.write] using h

/-- Success is sound even without a validity assumption. The returned prefix
    has the unbounded edit meaning, which requires complete source consumption. -/
theorem apply_sound (source : Slice U8)
    (program : vdiff_contracts.patch.PatchProgram) (out : Slice U8) :
    apply.apply source program out
      ⦃ result buffer => ∀ n, result = .Ok n →
        Spec.ProgramValid source.val program.literals.val (program.operations.val.map absOp)
          (buffer.val.take n.val) ∧
        n.val ≤ out.length ∧ buffer.length = out.length ∧
        buffer.val.drop n.val = out.val.drop n.val ⦄ := by
  apply spec_mono (apply_refines source program out)
  rintro ⟨result, buffer⟩ h n he
  have hs := Spec.run_sound source.val program.literals.val
    (program.operations.val.map absOp) 0 0 out.val buffer.val n.val (by omega) (by omega)
    (by simpa [Spec.apply, he, absResult] using h.symm)
  obtain ⟨target, valid, hlen, hout, hcap⟩ := hs
  simp only [Nat.zero_add, List.drop_zero] at valid hlen
  have hwrite := Spec.write_length out.val target 0 (by omega)
  simp only [Slice.length]
  rw [hout]
  simp only [Spec.write, List.take_zero, List.nil_append, Nat.zero_add] at *
  simpa [← hlen, Slice.length] using And.intro valid (And.intro hcap hwrite)

/-- Normalization terminates with a result or a typed error for every
    represented span slice. -/
theorem normalize_terminates (spans : Slice vdiff_contracts.span.Span) :
    normalize.normalize spans ⦃ _ _ => True ⦄ := by
  apply spec_mono (normalize_refines spans)
  simp

/-- Nonvacuous success: if the input has no empty span and every canonical span
    fits in `usize`, the Rust normalizer returns exactly that canonical program
    as the suffix after `start`, and leaves the entries before `start` unchanged. -/
theorem normalize_success (spans : Slice vdiff_contracts.span.Span) (canonical : List Spec.Span)
    (normalizes : Spec.normalize (spans.val.map absSpan) = some canonical)
    (fits : ∀ s ∈ canonical, s.count ≤ Usize.max) :
    normalize.normalize spans
      ⦃ result buffer => ∃ start : Usize, result = .Ok start ∧
        start.val + canonical.length = spans.length ∧
        (buffer.val.drop start.val).map absSpan = canonical ∧
        buffer.val.take start.val = spans.val.take start.val ⦄ := by
  apply spec_mono (normalize_refines spans)
  rintro ⟨result, buffer⟩ ⟨h, hlen, hframe⟩
  rw [Spec.normalizeBounded_success normalizes fits] at h
  cases result with
  | Err e => simp [absNormalized] at h
  | Ok start =>
    simp only [absNormalized, Except.ok.injEq] at h
    obtain ⟨hstart, htake⟩ := hframe start rfl
    refine ⟨start, rfl, ?_, h, htake⟩
    have := congrArg List.length h
    simp only [List.length_map, List.length_drop] at this
    simp only [Slice.length] at hlen hstart ⊢
    omega

/-- Success is sound without a precondition: the returned suffix is the
    canonical form of the input, and the entries before it are unchanged. -/
theorem normalize_sound (spans : Slice vdiff_contracts.span.Span) :
    normalize.normalize spans
      ⦃ result buffer => ∀ start, result = .Ok start →
        Spec.normalize (spans.val.map absSpan) = some ((buffer.val.drop start.val).map absSpan) ∧
        start.val ≤ spans.length ∧ buffer.length = spans.length ∧
        buffer.val.take start.val = spans.val.take start.val ⦄ := by
  apply spec_mono (normalize_refines spans)
  rintro ⟨result, buffer⟩ ⟨h, hlen, hframe⟩ start hs
  subst hs
  simp only [absNormalized] at h
  exact ⟨Spec.normalizeBounded_sound h.symm, (hframe start rfl).1, hlen, (hframe start rfl).2⟩

/-- The M1a evidence for the Rust normalizer: every successful output is
    canonical, keeps the per-symbol operation sequence, has the byte meaning
    and edit cost of its input, and is a fixed point of normalization. -/
theorem normalize_preserves (spans : Slice vdiff_contracts.span.Span) :
    normalize.normalize spans
      ⦃ result buffer => ∀ start, result = .Ok start →
        Spec.Canonical ((buffer.val.drop start.val).map absSpan) ∧
        Spec.normalize ((buffer.val.drop start.val).map absSpan) =
          some ((buffer.val.drop start.val).map absSpan) ∧
        Spec.expand ((buffer.val.drop start.val).map absSpan) = Spec.expand (spans.val.map absSpan) ∧
        (∀ source literals : List U8,
          Spec.insertLength (spans.val.map absSpan) ≤ literals.length →
          Spec.meaning source (Spec.edits literals ((buffer.val.drop start.val).map absSpan)) =
            Spec.meaning source (Spec.edits literals (spans.val.map absSpan))) ∧
        (∀ literals : List U8,
          Spec.cost (Spec.edits literals ((buffer.val.drop start.val).map absSpan)) =
            Spec.cost (Spec.edits literals (spans.val.map absSpan))) ⦄ := by
  apply spec_mono (normalize_sound spans)
  rintro ⟨result, buffer⟩ h start hs
  have hn := (h start hs).1
  exact ⟨Spec.normalize_canonical hn, Spec.normalize_idempotent hn, Spec.normalize_expand hn,
    fun source literals hl => Spec.normalize_meaning hn source literals hl,
    fun literals => Spec.normalize_cost hn literals⟩

/-- Rust idempotence: a canonical span slice is returned unchanged with start 0. -/
theorem normalize_fixed (spans : Slice vdiff_contracts.span.Span)
    (canonical : Spec.Canonical (spans.val.map absSpan)) :
    normalize.normalize spans ⦃ result buffer => result = .Ok 0#usize ∧ buffer = spans ⦄ := by
  have fits : ∀ s ∈ spans.val.map absSpan, s.count ≤ Usize.max := by
    intro s hs
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hs
    simp only [absSpan]
    scalar_tac
  have hb := Spec.normalizeBounded_success (Spec.normalize_of_canonical canonical) fits
  apply spec_mono (normalize_refines spans)
  rintro ⟨result, buffer⟩ ⟨h, hlen, hframe⟩
  rw [hb] at h
  cases result with
  | Err e => simp [absNormalized] at h
  | Ok start =>
    simp only [absNormalized, Except.ok.injEq] at h
    have hl := congrArg List.length h
    simp only [List.length_map, List.length_drop] at hl
    have hs := (hframe start rfl).1
    have h0 : start.val = 0 := by simp only [Slice.length] at hlen hs; omega
    refine ⟨by simp only [core.result.Result.Ok.injEq]; exact UScalar.eq_of_val_eq (by simp [h0]), ?_⟩
    rw [h0, List.drop_zero] at h
    exact Slice.ext buffer spans (List.map_injective_iff.mpr absSpan_injective h)

/-- Declarative rejection: an empty span always yields a typed error, and
    without empty spans a canonical span longer than `usize::MAX` yields
    `LengthOverflow`. With `normalize_success`, the Rust normalizer succeeds
    exactly when neither defect is present. -/
theorem normalize_rejects (spans : Slice vdiff_contracts.span.Span) :
    normalize.normalize spans
      ⦃ result _ =>
        ((∃ s ∈ spans.val.map absSpan, s.count = 0) → ∃ e, result = .Err e) ∧
        (∀ canonical, Spec.normalize (spans.val.map absSpan) = some canonical →
          (∃ t ∈ canonical, Usize.max < t.count) → result = .Err .LengthOverflow) ⦄ := by
  apply spec_mono (normalize_refines spans)
  rintro ⟨result, buffer⟩ ⟨h, -, -⟩
  refine ⟨fun hz => ?_, fun canonical hn big => ?_⟩
  · cases result with
    | Err e => exact ⟨e, rfl⟩
    | Ok start =>
      simp only [absNormalized] at h
      have := Spec.normalizeBounded_sound h.symm
      rw [(Spec.normalize_eq_none _).mpr hz] at this
      cases this
  · have fits : ∀ s ∈ spans.val.map absSpan, s.count ≤ Usize.max := by
      intro s hs
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hs
      simp only [absSpan]
      scalar_tac
    rw [Spec.normalizeBounded_overflow fits hn big] at h
    cases result with
    | Ok start => simp [absNormalized] at h
    | Err e => cases e <;> simp_all [absNormalized, absNormalizeError]

/-! VDP1 in-memory application. -/

theorem u8_bytes_lt (bytes : List U8) : ∀ b ∈ bytes.map (·.val), b < 256 := by
  intro b hb
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hb
  have := x.hBounds
  simp at this ⊢
  omega

/-- Applying a patch always terminates with a target length or a typed error. -/
theorem apply_patch_terminates (source patch out : Slice U8) (limits : vdiff_contracts.vdp1.Limits) :
    vdp1.apply_patch source patch out limits ⦃ _ _ => True ⦄ := by
  apply spec_mono (apply_patch_spec source patch out limits)
  simp

/-- Nonvacuous success: the encoding of a valid document, applied to a source
    of the declared length with enough staging, yields exactly the document's
    byte meaning and leaves the rest of the staging buffer unchanged. -/
theorem apply_patch_success (source patch out : Slice U8) (limits : vdiff_contracts.vdp1.Limits)
    (doc : Spec.Vdp1.Document) (valid : Spec.Vdp1.Valid (absLimits limits) doc)
    (encoded : doc.encode = patch.val.map (·.val))
    (sourceLength : source.length = doc.header.sourceLength)
    (capacity : doc.header.targetLength ≤ out.length) :
    vdp1.apply_patch source patch out limits ⦃ r out' => ∃ target : List Nat,
      Spec.meaning (source.val.map (·.val)) (Spec.edits doc.literals doc.spans) = some target ∧
      (∃ n : Usize, r = .Ok n ∧ n.val = target.length) ∧
      out'.val.map (·.val) = target ++ (out.val.map (·.val)).drop target.length ⦄ := by
  apply spec_mono (apply_patch_spec source patch out limits)
  rintro ⟨r, out'⟩ hpost
  obtain ⟨c0, hrun0, -⟩ := Spec.Vdp1.run_encode_events valid
  rw [encoded] at hrun0
  obtain ⟨target, hmeaning, -, happ⟩ := Spec.Vdp1.apply_document valid (source.val.map (·.val))
    (out.val.map (·.val)) (by simpa using sourceLength) (by simpa using capacity)
  refine ⟨target, hmeaning, ?_⟩
  rcases r with n | (e | e)
  · obtain ⟨c, evs, hrun, -, s, happ'⟩ := hpost
    rw [hrun0] at hrun
    simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨-, rfl⟩ := hrun
    rw [happ] at happ'
    simp only [Except.ok.injEq, Prod.mk.injEq] at happ'
    obtain ⟨-, hn, hout⟩ := happ'
    refine ⟨⟨n, rfl, hn.symm⟩, ?_⟩
    rw [← hout]
    simp [Spec.write]
  · have := Spec.Vdp1.decode_complete valid
    rw [encoded] at this
    simp only [DriverPost] at hpost
    rw [this] at hpost
    cases hpost
  · obtain ⟨k, c, evs, hrunk, happk⟩ := hpost
    rw [← List.take_append_drop k (patch.val.map (·.val))] at hrun0
    obtain ⟨e₂, -, hev⟩ := Spec.Vdp1.run_prefix hrunk hrun0
    rw [hev, Spec.Vdp1.applyEvents_append, happk] at happ
    cases happ

/-- Success is sound without a precondition: the patch decodes to a document
    whose byte meaning on the source is the returned prefix, whose declared
    target length is the returned length, the prefix fits the unchanged staging
    length, and the rest of staging is unchanged. -/
theorem apply_patch_sound (source patch out : Slice U8) (limits : vdiff_contracts.vdp1.Limits) :
    vdp1.apply_patch source patch out limits ⦃ r out' => ∀ n, r = .Ok n →
      ∃ doc, Spec.Vdp1.decode (absLimits limits) (patch.val.map (·.val)) = .ok doc ∧
        n.val = doc.header.targetLength ∧ n.val ≤ out.length ∧ out'.length = out.length ∧
        Spec.meaning (source.val.map (·.val)) (Spec.edits doc.literals doc.spans) =
          some ((out'.val.map (·.val)).take n.val) ∧
        (out'.val.map (·.val)).drop n.val = (out.val.map (·.val)).drop n.val ⦄ := by
  apply spec_mono (apply_patch_spec source patch out limits)
  rintro ⟨r, out'⟩ hpost n rfl
  obtain ⟨c, evs, hrun, hfin, s, happ⟩ := hpost
  have hb := Spec.Vdp1.applyEvents_bounds _ _ _ _ _ _ (Nat.zero_le _) happ
  simp only [List.length_map] at hb
  have hn' : n.val ≤ out.length := by have := hb.1; have := hb.2; simp only [Slice.length]; omega
  have hlen' : out'.length = out.length := hb.2
  have hdecode : Spec.Vdp1.decode (absLimits limits) (patch.val.map (·.val)) =
      .ok ⟨c.header, Spec.Vdp1.spansOf evs, Spec.Vdp1.literalsOf evs⟩ := by
    simp only [Spec.Vdp1.decode, hrun, hfin]
  set doc : Spec.Vdp1.Document := ⟨c.header, Spec.Vdp1.spansOf evs, Spec.Vdp1.literalsOf evs⟩
  obtain ⟨valid, encoded⟩ := Spec.Vdp1.decode_sound (u8_bytes_lt patch.val) hdecode
  obtain ⟨c0, hrun0, -⟩ := Spec.Vdp1.run_encode_events valid
  rw [encoded, hrun] at hrun0
  simp only [Except.ok.injEq, Prod.mk.injEq] at hrun0
  obtain ⟨-, hev⟩ := hrun0
  rw [hev] at happ
  have hhdr := Spec.Vdp1.applyEvents_header_ok (by simpa [Spec.Vdp1.Document.events] using happ)
  obtain ⟨target, hmeaning, htlen, happ2⟩ := Spec.Vdp1.apply_document valid (source.val.map (·.val))
    (out.val.map (·.val)) hhdr.1.symm hhdr.2
  rw [happ2] at happ
  simp only [Except.ok.injEq, Prod.mk.injEq] at happ
  obtain ⟨-, hn, hout⟩ := happ
  refine ⟨doc, hdecode, by omega, hn', hlen', ?_, ?_⟩
  · rw [← hout, ← hn]
    simpa [Spec.write] using hmeaning
  · rw [← hout, ← hn]
    simp [Spec.write]

/-- A decoding error is the error of decoding the complete patch. -/
theorem apply_patch_decode_error (source patch out : Slice U8) (limits : vdiff_contracts.vdp1.Limits) :
    vdp1.apply_patch source patch out limits ⦃ r _ => ∀ e, r = .Err (.Decode e) →
      Spec.Vdp1.decode (absLimits limits) (patch.val.map (·.val)) = .error (absDecodeError e) ⦄ := by
  apply spec_mono (apply_patch_spec source patch out limits)
  rintro ⟨r, out'⟩ hpost e rfl
  exact hpost

/-! M1c reference diff. -/

/-- The reference diff terminates normally on every represented input. -/
theorem diff_terminates (source target : Slice U8) (table : Slice Usize)
    (out : Slice vdiff_contracts.span.Span) :
    dp.diff source target table out ⦃ _ _ _ => True ⦄ := by
  apply spec_mono (diff_refines source target table out)
  simp

/-- Nonvacuous success: a table of `cells n m` entries and room for the
    script's spans yield exactly the `dp-delete-first-v1` script, leaving the
    output after it unchanged. By `Spec.diff_length_le`, `n + m` spans suffice. -/
theorem diff_success (source target : Slice U8) (table : Slice Usize)
    (out : Slice vdiff_contracts.span.Span)
    (workspace : Spec.cells source.length target.length ≤ table.length)
    (capacity : (Spec.diff source.val target.val).length ≤ out.length) :
    dp.diff source target table out ⦃ r _ out' => ∃ k : Usize, r = .Ok k ∧
      (out'.val.take k.val).map absSpan = Spec.diff source.val target.val ∧
      out'.val.drop k.val = out.val.drop k.val ⦄ := by
  apply spec_mono (diff_refines source target table out)
  rintro ⟨r, table', out'⟩ ⟨-, -, h, hframe, -⟩
  have hb : Spec.diffBounded table.length out.length source.val target.val =
      .ok (Spec.diff source.val target.val) := by
    simp only [Spec.diffBounded]
    rw [if_neg (by simpa using workspace), if_neg (by omega)]
  rw [hb] at h
  rcases r with k | e
  · simp only [absDiff, Except.ok.injEq] at h
    exact ⟨k, rfl, h, (hframe k rfl).2⟩
  · simp [absDiff] at h

/-- Success is sound without a precondition: the returned spans are the
    `dp-delete-first-v1` script; they are canonical, reconstruct the target
    from the source, and cost no more than any script that does. The count
    fits the output, whose length and remaining entries are unchanged. -/
theorem diff_sound (source target : Slice U8) (table : Slice Usize)
    (out : Slice vdiff_contracts.span.Span) :
    dp.diff source target table out ⦃ r table' out' => ∀ k, r = .Ok k →
      (out'.val.take k.val).map absSpan = Spec.diff source.val target.val ∧
      Spec.Canonical ((out'.val.take k.val).map absSpan) ∧
      Spec.meaning source.val (Spec.planEdits target.val ((out'.val.take k.val).map absSpan)) =
        some target.val ∧
      (∀ Q, Spec.meaning source.val Q = some target.val →
        Spec.cost (Spec.planEdits target.val ((out'.val.take k.val).map absSpan)) ≤ Spec.cost Q) ∧
      k.val ≤ out.length ∧ table'.length = table.length ∧ out'.length = out.length ∧
      out'.val.drop k.val = out.val.drop k.val ⦄ := by
  apply spec_mono (diff_refines source target table out)
  rintro ⟨r, table', out'⟩ ⟨ht, ho, h, hframe, -⟩ k rfl
  have hs : (out'.val.take k.val).map absSpan = Spec.diff source.val target.val := by
    simp only [absDiff, Spec.diffBounded] at h
    split at h
    · cases h
    · split at h
      · cases h
      · simpa using h
  obtain ⟨hk, hd⟩ := hframe k rfl
  rw [hs]
  exact ⟨rfl, Spec.diff_canonical _ _, Spec.diff_meaning _ _, fun _ hq => Spec.diff_optimal hq,
    hk, ht, ho, hd⟩

/-- Rejection is exact: `Workspace` when the table has fewer than `cells n m`
    entries, checked first and before any write, and `OutputCapacity` when the
    table suffices but the script has more spans than the output. -/
theorem diff_rejects (source target : Slice U8) (table : Slice Usize)
    (out : Slice vdiff_contracts.span.Span) :
    dp.diff source target table out ⦃ r table' out' => ∀ e, r = .Err e →
      (e = .Workspace ∧ table.length < Spec.cells source.length target.length ∧
        table' = table ∧ out' = out) ∨
      (e = .OutputCapacity ∧ Spec.cells source.length target.length ≤ table.length ∧
        out.length < (Spec.diff source.val target.val).length) ⦄ := by
  apply spec_mono (diff_refines source target table out)
  rintro ⟨r, table', out'⟩ ⟨-, -, h, -, hw⟩ e rfl
  simp only [absDiff, Spec.diffBounded] at h
  split at h
  · rename_i hlt
    simp only [Except.error.injEq] at h
    left
    cases e
    · exact ⟨rfl, hlt, hw rfl⟩
    · simp [absDiffError] at h
  · split at h
    · rename_i hge hlt
      simp only [Except.error.injEq] at h
      right
      cases e <;> simp_all [absDiffError]
    · cases h

/-- The cell count a caller checks against its limit before allocating. -/
theorem cells_count (n m : Usize) :
    dp.cells n m ⦃ r =>
      (∀ c, r = .Ok c → c.val = Spec.cells n.val m.val) ∧
      (∀ e, r = .Err e → e = .Workspace ∧ Usize.max < Spec.cells n.val m.val) ⦄ :=
  cells_spec n m

theorem validate_plan_terminates (source target : Slice U8)
    (spans : Slice vdiff_contracts.span.Span) (policy : vdiff_contracts.plan.PolicyId) :
    plan.validate source target spans policy ⦃ _ => True ⦄ := by
  apply spec_mono (validate_refines source target spans policy)
  simp

/-- Every strictly valid canonical plan succeeds, with the original inputs
    and caller-supplied policy bound into the returned private handle. -/
theorem validate_plan_success (source target : Slice U8)
    (spans : Slice vdiff_contracts.span.Span) (policy : vdiff_contracts.plan.PolicyId)
    (valid : Spec.Plan.Valid source.val target.val (spans.val.map absSpan)) :
    plan.validate source target spans policy ⦃ r =>
      r = .Ok { source, target, spans, policy } ⦄ := by
  apply spec_mono (validate_refines source target spans policy)
  intro r h
  rw [(Spec.Plan.check_ok_iff _ _ _).mpr valid] at h
  cases r <;> simp_all [absPlanResult, Except.map]

/-- Every success binds the original inputs and establishes reconstruction.
    Policy labels carry no additional evidence or optimality claim. -/
theorem validate_plan_sound (source target : Slice U8)
    (spans : Slice vdiff_contracts.span.Span) (policy : vdiff_contracts.plan.PolicyId) :
    plan.validate source target spans policy ⦃ r => ∀ p, r = .Ok p →
      p.source = source ∧ p.target = target ∧ p.spans = spans ∧ p.policy = policy ∧ PlanWf p ⦄ := by
  apply spec_mono (validate_refines source target spans policy)
  intro r h p he
  rw [he] at h
  cases hc : Spec.Plan.check source.val target.val (spans.val.map absSpan) with
  | error e => simp [hc, absPlanResult, Except.map] at h
  | ok u =>
    cases u
    simp only [hc, absPlanResult, Except.map, Except.ok.injEq, id_eq] at h
    subst p
    exact ⟨rfl, rfl, rfl, rfl, (Spec.Plan.check_ok_iff _ _ _).mp hc⟩

/-- Error kinds and precedence are exactly those of the strict checker. -/
theorem validate_plan_rejects (source target : Slice U8)
    (spans : Slice vdiff_contracts.span.Span) (policy : vdiff_contracts.plan.PolicyId) :
    plan.validate source target spans policy ⦃ r => ∀ e, r = .Err e →
      Spec.Plan.check source.val target.val (spans.val.map absSpan) = .error (absPlanError e) ⦄ := by
  apply spec_mono (validate_refines source target spans policy)
  intro r h e he
  rw [he] at h
  cases hc : Spec.Plan.check source.val target.val (spans.val.map absSpan) <;>
    simp_all [absPlanResult, Except.map]


/-! Encoder storage admission. These claims do not claim encoded output. -/

theorem storage_terminates (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits) :
    encoding.storage p limits ⦃ _ => True ⦄ := by
  apply spec_mono (storage_refines p limits)
  simp

theorem preflight_terminates (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits)
    (capacity : Usize) : encoding.preflight p limits capacity ⦃ _ => True ⦄ := by
  apply spec_mono (preflight_refines p limits capacity)
  simp

/-- Exact success without a validity precondition: the Rust type binds the
    inputs, while storage admission is independent of plan semantics. -/
theorem preflight_success (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits)
    (capacity : Usize)
    (hs : p.source.length ≤ limits.source.val) (ht : p.target.length ≤ limits.target.val)
    (ho : p.spans.length ≤ limits.operations.val)
    (hp : Spec.Plan.payloadSize (p.spans.val.map absSpan) ≤ limits.payload.val)
    (hc : 144 + Spec.Plan.payloadSize (p.spans.val.map absSpan) ≤ capacity.val) :
    encoding.preflight p limits capacity ⦃ r => ∃ sizes, r = .Ok sizes ∧
      sizes.payload.val = Spec.Plan.payloadSize (p.spans.val.map absSpan) ∧
      sizes.total.val = 144 + Spec.Plan.payloadSize (p.spans.val.map absSpan) ⦄ := by
  apply spec_mono (preflight_refines p limits capacity)
  intro r h
  have hstorage : Spec.Encoding.storage Usize.max (absLimits limits) p.source.length
      p.target.length (p.spans.val.map absSpan) =
        .ok ⟨Spec.Plan.payloadSize (p.spans.val.map absSpan),
          144 + Spec.Plan.payloadSize (p.spans.val.map absSpan)⟩ := by
    apply (Spec.Encoding.storage_ok_iff _ _ _ _ _ _).mpr
    exact ⟨hs, ht, by simpa [Slice.length, absLimits] using ho, by scalar_tac, hp, rfl⟩
  have hflight := (Spec.Encoding.preflight_ok_iff _ _ _ _ _ capacity.val _).mpr ⟨hstorage, hc⟩
  rw [hflight] at h
  cases r with
  | Err e => simp [absEncodeResult] at h
  | Ok sizes =>
    simp only [absEncodeResult, Except.ok.injEq, absStorage, Spec.Encoding.Storage.mk.injEq] at h
    exact ⟨sizes, rfl, h⟩

/-- Every accepted capacity covers the complete header and payload; all VDP1
    representability constraints and caller quotas hold for the bound inputs. -/
theorem preflight_sound (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits)
    (capacity : Usize) : encoding.preflight p limits capacity ⦃ r => ∀ sizes, r = .Ok sizes →
      sizes.payload.val = Spec.Plan.payloadSize (p.spans.val.map absSpan) ∧
      sizes.total.val = 144 + Spec.Plan.payloadSize (p.spans.val.map absSpan) ∧
      sizes.total.val ≤ capacity.val ∧
      Spec.Plan.Admitted (absLimits limits) p.source.val p.target.val (p.spans.val.map absSpan) ⦄ := by
  apply spec_mono (preflight_refines p limits capacity)
  intro r h sizes he
  rw [he] at h
  simp only [absEncodeResult] at h
  obtain ⟨hst, hcap⟩ := (Spec.Encoding.preflight_ok_iff _ _ _ _ _ _ _).mp h.symm
  obtain ⟨hs, ht, ho, hm, hp, heq⟩ := (Spec.Encoding.storage_ok_iff _ _ _ _ _ _).mp hst
  simp only [absStorage, Spec.Encoding.Storage.mk.injEq] at heq
  refine ⟨heq.1, heq.2, hcap, ?_⟩
  have hmax : Usize.max < 2^64 := by
    rcases Usize.bounds_eq with h32 | h64 <;> simp_all [U32.max_eq, U64.max_eq]
  refine ⟨?_, ?_, ?_, by omega, hs, ht, ho, hp⟩
  all_goals try simp only [List.length_map]
  all_goals scalar_tac


/-- Staging terminates for every handle produced by the strict validator,
    including all admission errors. -/
theorem spool_terminates (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits)
    (out : Slice U8) (wf : PlanWf p) : encoding.spool p limits out ⦃ _ _ => True ⦄ := by
  apply spec_mono (spool_refines p limits out wf)
  simp

/-- Exact payload bytes and untouched suffix; the entire header is invalidated.
    Admission is the independent, already-characterized preflight predicate. -/
theorem spool_success (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits)
    (out : Slice U8) (sizes : Spec.Encoding.Storage) (wf : PlanWf p)
    (ha : Spec.Encoding.preflight Usize.max (absLimits limits) p.source.length
      p.target.length (p.spans.val.map absSpan) out.length = .ok sizes) :
    encoding.spool p limits out ⦃ r buffer => ∃ actual, r = .Ok actual ∧
      absStorage actual = sizes ∧ buffer.val.map (·.val) = List.replicate 144 0 ++
        Spec.Vdp1.payload
          (Spec.Plan.literals (p.target.val.map (·.val)) (p.spans.val.map absSpan))
          (p.spans.val.map absSpan) ++ (out.val.map (·.val)).drop sizes.total ∧
      buffer.length = out.length ⦄ := by
  apply spec_mono (spool_refines p limits out wf)
  rintro ⟨r, buffer⟩ ⟨he, hl⟩
  have ha' : Spec.Encoding.preflight Usize.max (absLimits limits) p.source.length
      (p.target.val.map (·.val)).length (p.spans.val.map absSpan)
      (out.val.map (·.val)).length = .ok sizes := by simpa using ha
  simp only [Spec.Encoding.spool, ha', Prod.mk.injEq] at he
  have ht : Spec.Vdp1.targetCount (p.spans.val.map absSpan) ≤ (p.target.val.map (·.val)).length := by
    simpa using Nat.le_of_eq wf.2.sound.2.1
  have hs := (Spec.Encoding.preflight_ok_iff _ _ _ _ _ _ _).mp ha
  have hsize := ((Spec.Encoding.storage_ok_iff _ _ _ _ _ _).mp hs.1).2.2.2.2.2
  cases r with
  | Err e => simp [absEncodeResult] at he
  | Ok actual =>
    refine ⟨actual, rfl, ?_, ?_, hl⟩
    · simpa [absEncodeResult] using he.1
    · rw [he.2]
      simp only [Spec.write, List.take_zero, List.nil_append, Nat.zero_add,
        Spec.Encoding.staged_length _ _ ht]
      rw [hsize]
      rfl

/-- Every admission error preserves every byte, including any prior header. -/
theorem spool_rejects (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits)
    (out : Slice U8) (e : Spec.Encoding.Error) (wf : PlanWf p)
    (ha : Spec.Encoding.preflight Usize.max (absLimits limits) p.source.length
      p.target.length (p.spans.val.map absSpan) out.length = .error e) :
    encoding.spool p limits out ⦃ r buffer => absEncodeResult absStorage r = .error e ∧
      buffer.val.map (·.val) = out.val.map (·.val) ∧ buffer.length = out.length ⦄ := by
  apply spec_mono (spool_refines p limits out wf)
  rintro ⟨r, buffer⟩ ⟨he, hl⟩
  have ha' : Spec.Encoding.preflight Usize.max (absLimits limits) p.source.length
      (p.target.val.map (·.val)).length (p.spans.val.map absSpan)
      (out.val.map (·.val)).length = .error e := by simpa using ha
  simp only [Spec.Encoding.spool, ha', Prod.mk.injEq] at he
  exact ⟨he.1, he.2, hl⟩

/-- Provider termination is an explicit assumption, never an encoder axiom. -/
theorem encode_terminates {D : Type} (inst : vdiff_contracts.encoding.DigestProvider D)
    (provider : D) (digest : List Nat → List Nat) (hp : DigestProviderSpec inst provider digest)
    (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits) (out : Slice U8)
    (wf : PlanWf p) : encoding.encode inst p limits out provider ⦃ _ _ => True ⦄ := by
  apply spec_mono (encode_refines inst provider digest hp p limits out wf)
  simp

/-- Every admitted valid plan succeeds with the complete independent document
    encoding, exact detached metadata, and untouched spare capacity. -/
theorem encode_success {D : Type} (inst : vdiff_contracts.encoding.DigestProvider D)
    (provider : D) (digest : List Nat → List Nat) (hp : DigestProviderSpec inst provider digest)
    (hd : Spec.Plan.DigestShape digest) (p : plan.ValidatedPlan)
    (limits : vdiff_contracts.vdp1.Limits) (out : Slice U8) (sizes : Spec.Encoding.Storage)
    (wf : PlanWf p)
    (ha : Spec.Encoding.preflight Usize.max (absLimits limits) p.source.length
      p.target.length (p.spans.val.map absSpan) out.length = .ok sizes) :
    encoding.encode inst p limits out provider ⦃ r buffer => ∃ actual, r = .Ok actual ∧
      absStorage actual.storage = sizes ∧ actual.policy = p.policy ∧
      buffer.val.map (·.val) = (Spec.Plan.lower digest (p.source.val.map (·.val))
        (p.target.val.map (·.val)) (p.spans.val.map absSpan)).encode ++
          (out.val.map (·.val)).drop sizes.total ∧ buffer.length = out.length ⦄ := by
  apply spec_mono (encode_refines inst provider digest hp p limits out wf)
  rintro ⟨r, buffer⟩ ⟨he, hl, hpolicy⟩
  have hv : Spec.Plan.Valid (p.source.val.map (·.val)) (p.target.val.map (·.val))
      (p.spans.val.map absSpan) := ⟨wf.1, wf.2.map (·.val)⟩
  rw [Spec.Encoding.encode_success digest hd _ _ _ _ _ _ sizes hv (by simpa using ha)] at he
  cases r with
  | Err e => simp [absEncodeResult] at he
  | Ok actual =>
    have hx := Prod.mk.inj he
    exact ⟨actual, rfl, Except.ok.inj hx.1, hpolicy, hx.2, hl⟩

/-- Rejection does not require any provider contract: no digest is evaluated. -/
theorem encode_rejects {D : Type} (inst : vdiff_contracts.encoding.DigestProvider D)
    (provider : D) (p : plan.ValidatedPlan) (limits : vdiff_contracts.vdp1.Limits)
    (out : Slice U8) (e : Spec.Encoding.Error) (wf : PlanWf p)
    (ha : Spec.Encoding.preflight Usize.max (absLimits limits) p.source.length
      p.target.length (p.spans.val.map absSpan) out.length = .error e) :
    encoding.encode inst p limits out provider ⦃ r buffer =>
      absEncodeResult absEncoded r = .error e ∧ buffer.val.map (·.val) = out.val.map (·.val) ∧
      buffer.length = out.length ⦄ := by
  unfold encoding.encode
  step with spool_rejects p limits out e wf ha
  cases r with
  | Ok sizes => simp [absEncodeResult] at r_post
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    step*
    exact ⟨r_post, r_post1, r_post2⟩

/-- Pure cell admission always returns normally, including rejection. -/
theorem reference_cells_terminates (n m limit : Usize) :
    vdiff_kernel.admission.reference_cells n m limit ⦃ _ => True ⦄ := by
  apply spec_mono (reference_cells_refines n m limit)
  simp

/-- Inclusive limits admit every representable table that fits the quota. -/
theorem reference_cells_success (n m limit : Usize)
    (fits : Spec.Admission.Fits Usize.max limit.val n.val m.val) :
    vdiff_kernel.admission.reference_cells n m limit ⦃ r => ∃ count : Usize,
      r = .Ok count ∧ count.val = Spec.cells n.val m.val ∧ count.val ≤ limit.val ⦄ := by
  apply spec_mono (reference_cells_refines n m limit)
  intro r h
  have hs := (Spec.Admission.referenceCells_ok_iff Usize.max limit.val n.val m.val
    (Spec.cells n.val m.val)).mpr ⟨fits, rfl⟩
  rw [hs] at h
  cases r with
  | Ok count =>
    simp only [absWorkspaceResult, Except.ok.injEq] at h
    exact ⟨count, rfl, h, h ▸ fits.2⟩
  | Err e => simp [absWorkspaceResult] at h

/-- A successful request is the exact table size and obeys the caller's quota. -/
theorem reference_cells_sound (n m limit : Usize) :
    vdiff_kernel.admission.reference_cells n m limit ⦃ r => ∀ count, r = .Ok count →
      count.val = Spec.cells n.val m.val ∧ count.val ≤ limit.val ⦄ := by
  apply spec_mono (reference_cells_refines n m limit)
  intro r h count he
  rw [he] at h
  simp only [absWorkspaceResult] at h
  obtain ⟨hf, hc⟩ := (Spec.Admission.referenceCells_ok_iff _ _ _ _ _).mp h.symm
  exact ⟨hc, hc ▸ hf.2⟩

/-- Overflow precedes quota rejection, including when both fail. -/
theorem reference_cells_rejects (n m limit : Usize) :
    vdiff_kernel.admission.reference_cells n m limit ⦃ r => ∀ e, r = .Err e →
      (e = .SizeOverflow ∧ Usize.max < Spec.cells n.val m.val) ∨
      (e = .CellLimit ∧ Spec.cells n.val m.val ≤ Usize.max ∧ limit.val < Spec.cells n.val m.val) ⦄ := by
  apply spec_mono (reference_cells_refines n m limit)
  intro r h e he
  rw [he] at h
  simp only [absWorkspaceResult] at h
  have herr := (Spec.Admission.referenceCells_error_iff _ _ _ _ _).mp h.symm
  cases e <;> simpa [absWorkspaceError] using herr

/-- Kernel admission and the separate engine agree on the exact table count. -/
theorem reference_cells_engine (n m limit : Usize) :
    vdiff_kernel.admission.reference_cells n m limit ⦃ r => ∀ count, r = .Ok count →
      dp.cells n m ⦃ engineResult => engineResult = .Ok count ⦄ ⦄ := by
  apply spec_mono (reference_cells_sound n m limit)
  intro r h count he
  obtain ⟨hc, _⟩ := h count he
  apply spec_mono (cells_spec n m)
  intro engineResult hengine
  cases engineResult with
  | Ok actual =>
    have ha := hengine.1 actual rfl
    have heq : actual = count := UScalar.eq_of_val_eq (ha.trans hc.symm)
    rw [heq]
  | Err e =>
    have hover := (hengine.2 e rfl).2
    have hrep : count.val ≤ Usize.max := by scalar_tac
    omega

/-- Admission returns normally for every represented layout, limit and length. -/
theorem reference_storage_terminates (n m : Usize)
    (layout : vdiff_contracts.workspace.WorkspaceLayout)
    (limits : vdiff_contracts.workspace.WorkspaceLimits) :
    vdiff_kernel.workspace.reference_storage n m layout limits ⦃ _ => True ⦄ := by
  apply spec_mono (reference_storage_refines n m layout limits)
  simp

/-- Every request fitting all inclusive bounds succeeds with the exact storage. -/
theorem reference_storage_success (n m : Usize)
    (layout : vdiff_contracts.workspace.WorkspaceLayout)
    (limits : vdiff_contracts.workspace.WorkspaceLimits)
    (fits : Spec.Workspace.Fits Usize.max (absWorkspaceLayout layout)
      (absWorkspaceLimits limits) n.val m.val) :
    vdiff_kernel.workspace.reference_storage n m layout limits ⦃ r => ∃ s,
      r = .Ok s ∧ absReferenceStorage s = Spec.Workspace.required (absWorkspaceLayout layout) n.val m.val ⦄ := by
  apply spec_mono (reference_storage_refines n m layout limits)
  intro r h
  have hs := (Spec.Workspace.referenceStorage_ok_iff Usize.max (absWorkspaceLayout layout)
    (absWorkspaceLimits limits) n.val m.val _).mpr ⟨fits, rfl⟩
  rw [hs] at h
  cases r with
  | Ok s => exact ⟨s, rfl, by simpa only [absStorageResult, Except.ok.injEq] using h⟩
  | Err e => simp [absStorageResult] at h

/-- Success establishes all quotas and both allocation bounds, with exact fields. -/
theorem reference_storage_sound (n m : Usize)
    (layout : vdiff_contracts.workspace.WorkspaceLayout)
    (limits : vdiff_contracts.workspace.WorkspaceLimits) :
    vdiff_kernel.workspace.reference_storage n m layout limits ⦃ r => ∀ s, r = .Ok s →
      Spec.Workspace.Fits Usize.max (absWorkspaceLayout layout) (absWorkspaceLimits limits) n.val m.val ∧
      absReferenceStorage s = Spec.Workspace.required (absWorkspaceLayout layout) n.val m.val ⦄ := by
  apply spec_mono (reference_storage_refines n m layout limits)
  intro r h s he
  rw [he] at h
  exact (Spec.Workspace.referenceStorage_ok_iff _ _ _ _ _ _).mp h.symm

/-- Typed rejection follows the specification's deterministic precedence. -/
theorem reference_storage_rejects (n m : Usize)
    (layout : vdiff_contracts.workspace.WorkspaceLayout)
    (limits : vdiff_contracts.workspace.WorkspaceLimits) :
    vdiff_kernel.workspace.reference_storage n m layout limits ⦃ r => ∀ e, r = .Err e →
      Spec.Workspace.referenceStorage Usize.max (absWorkspaceLayout layout)
        (absWorkspaceLimits limits) n.val m.val = .error (absStorageError e) ⦄ := by
  apply spec_mono (reference_storage_refines n m layout limits)
  intro r h e he
  rw [he] at h
  exact h.symm

theorem fuel_new_success (total cleanup : Usize) (hc : cleanup.val ≤ total.val) :
    vdiff_kernel.fuel.new_ledger total cleanup ⦃ r => ∃ s, r = .Ok s ∧
      Spec.Fuel.Valid Usize.max (absLedger s) ∧
      Spec.Fuel.potential (absLedger s) = total.val ⦄ := by
  apply spec_mono (fuel_new_refines total cleanup)
  intro r h
  have hs : Spec.Fuel.create total.val cleanup.val =
      .ok ⟨total.val - cleanup.val, cleanup.val, 0, false, false⟩ := by
    simp [Spec.Fuel.create, Nat.not_lt.mpr hc]
  cases r with
  | Err e => simp [absFuelResult, hs] at h
  | Ok s =>
    refine ⟨s, rfl, ?_⟩
    exact Spec.Fuel.create_valid total.val cleanup.val Usize.max (absLedger s)
      (by scalar_tac) h.symm

theorem fuel_new_rejects (total cleanup : Usize) (hc : total.val < cleanup.val) :
    vdiff_kernel.fuel.new_ledger total cleanup ⦃ r => r = .Err .CleanupLimit ⦄ := by
  apply spec_mono (fuel_new_refines total cleanup)
  intro r h
  cases r with
  | Ok s => simp [absFuelResult, Spec.Fuel.create, hc] at h
  | Err e => cases e <;> simp_all [absFuelResult, absFuelError, Spec.Fuel.create]

theorem fuel_reserve_success (s : vdiff_kernel.fuel.Ledger) (requested minimum : Usize)
    (ha : s.active = false) (hm : minimum.val > 0)
    (hr : minimum.val ≤ requested.val) (hb : minimum.val ≤ Spec.Fuel.balance (absLedger s)) :
    vdiff_kernel.fuel.reserve s requested minimum ⦃ r t => ∃ grant,
      r = .Ok grant ∧ grant.val = min requested.val (Spec.Fuel.balance (absLedger s)) ∧
      absLedger t = { absLedger s with grant := grant.val, active := true } ⦄ := by
  apply spec_mono (fuel_reserve_refines s requested minimum)
  rintro ⟨r, t⟩ h
  have hs := Spec.Fuel.reserve_progress (absLedger s) requested.val minimum.val ha hm hr hb
  rw [hs] at h
  cases r with
  | Err e => simp [absFuelResult] at h
  | Ok grant =>
    simp only [absFuelResult, Prod.mk.injEq, Except.ok.injEq] at h
    have hg : grant.val = min requested.val (Spec.Fuel.balance (absLedger s)) := by
      simpa using h.1
    exact ⟨grant, rfl, hg, by simpa [hg] using h.2⟩

theorem fuel_reserve_bounds (s : vdiff_kernel.fuel.Ledger) (requested minimum : Usize) :
    vdiff_kernel.fuel.reserve s requested minimum ⦃ r t => ∀ grant, r = .Ok grant →
      grant.val ≤ requested.val ∧ grant.val ≤ Spec.Fuel.balance (absLedger s) ∧
      minimum.val > 0 ∧ (requested.val > 0 → minimum.val ≤ grant.val) ∧
      absLedger t = { absLedger s with grant := grant.val, active := true } ⦄ := by
  apply spec_mono (fuel_reserve_refines s requested minimum)
  rintro ⟨r, t⟩ h grant hr
  subst r
  exact Spec.Fuel.reserve_success (absLedger s) requested.val minimum.val grant.val
    (absLedger t) h.symm

theorem fuel_settle_charges (s : vdiff_kernel.fuel.Ledger) (used : Usize)
    (hv : Spec.Fuel.Valid Usize.max (absLedger s)) :
    vdiff_kernel.fuel.settle s used ⦃ r t =>
      Spec.Fuel.Valid Usize.max (absLedger t) ∧
      Spec.Fuel.potential (absLedger t) ≤ Spec.Fuel.potential (absLedger s) ∧
      (r = .Ok () → Spec.Fuel.potential (absLedger t) + used.val = Spec.Fuel.potential (absLedger s) ∧
        t.active = false ∧ t.grant.val = 0 ∧ t.cleaning = s.cleaning ∧
        (s.cleaning = false → t.cleanup = s.cleanup) ∧
        (s.cleaning = true → t.computation = s.computation)) ⦄ := by
  apply spec_mono (fuel_settle_refines s used hv)
  rintro ⟨r, t⟩ h
  have ht : (Spec.Fuel.settle (absLedger s) used.val).2 = absLedger t :=
    congrArg Prod.snd h.symm
  have valid := Spec.Fuel.settle_valid (absLedger s) used.val Usize.max hv
  rw [ht] at valid
  refine ⟨valid.1, valid.2, ?_⟩
  intro hr
  subst r
  have hc := Spec.Fuel.settle_charges (absLedger s) used.val Usize.max (absLedger t) hv h.symm
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, ?_, ?_⟩
  · intro hs; exact UScalar.eq_of_val_eq (hc.2.2.2.2.1 hs)
  · intro hs; exact UScalar.eq_of_val_eq (hc.2.2.2.2.2 hs)

theorem fuel_errors_atomic (s : vdiff_kernel.fuel.Ledger) (requested minimum used : Usize)
    (hv : Spec.Fuel.Valid Usize.max (absLedger s)) :
    (vdiff_kernel.fuel.reserve s requested minimum ⦃ r t =>
      ∀ e, r = .Err e → absLedger t = absLedger s ⦄) ∧
    (vdiff_kernel.fuel.settle s used ⦃ r t =>
      ∀ e, r = .Err e → absLedger t = absLedger s ⦄) ∧
    (vdiff_kernel.fuel.start_cleanup s ⦃ r t =>
      ∀ e, r = .Err e → absLedger t = absLedger s ⦄) := by
  refine ⟨?_, ?_, ?_⟩
  · apply spec_mono (fuel_reserve_refines s requested minimum)
    rintro ⟨r, t⟩ h e he
    subst r
    exact Spec.Fuel.reserve_error _ _ _ _ _ h.symm
  · apply spec_mono (fuel_settle_refines s used hv)
    rintro ⟨r, t⟩ h e he
    subst r
    exact Spec.Fuel.settle_error _ _ _ _ h.symm
  · apply spec_mono (fuel_cleanup_refines s)
    rintro ⟨r, t⟩ h e he
    subst r
    exact Spec.Fuel.cleanup_error _ _ _ h.symm

/-- Every sufficiently sized table yields a bound, initially unchanged session. -/
theorem sliced_start_success (source target : Slice U8) (table : Slice Usize)
    (out : Slice vdiff_contracts.span.Span)
    (hc : Spec.cells source.length target.length ≤ table.length) :
    sliced.start source target table out ⦃ r back => ∃ s, r = .Ok s ∧
      s.source = source ∧ s.target = target ∧ s.table = table ∧ s.out = out ∧
      SessionRel s (Spec.SlicedDiff.initial source.val target.val) ∧
      (∀ t, back (.Ok t) = (t.table, t.out)) ⦄ := by
  apply spec_mono (sliced_start_refines source target table out)
  rintro ⟨r, back⟩ h
  cases r with
  | Err e => have he := h.2.1; omega
  | Ok s => exact ⟨s, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      fun t => h.2.2.2.2.2 (.Ok t)⟩

theorem sliced_start_rejects (source target : Slice U8) (table : Slice Usize)
    (out : Slice vdiff_contracts.span.Span)
    (hc : table.length < Spec.cells source.length target.length) :
    sliced.start source target table out ⦃ r back => r = .Err .Workspace ∧
      ∀ t, back t = (table, out) ⦄ := by
  apply spec_mono (sliced_start_refines source target table out)
  rintro ⟨r, back⟩ h
  cases r with
  | Err e => exact ⟨congrArg _ h.1, h.2.2⟩
  | Ok s =>
    have he := h.2.2.2.2.1.cells
    rw [h.1, h.2.1, h.2.2.1] at he
    omega

theorem sliced_advance_progress (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (grant : Usize) (h : SessionRel s a)
    (hg : 0 < grant.val) (hd : Spec.SlicedDiff.done a = false) :
    sliced.advance s grant ⦃ r _ => 0 < r.1.work_used.val ∧ r.1.work_used.val ≤ grant.val ⦄ := by
  apply spec_mono (sliced_advance_refines s a grant h)
  rintro ⟨r, back⟩ ⟨_, _, hu, hb, _⟩
  exact ⟨hu ▸ Spec.SlicedDiff.advance_progress s.out.length grant.val a hg hd, hb⟩

/-- Equal sums of grants give exactly the same reported work, final outcome and
    optional completed script, for arbitrary finite sequences of actual calls. -/
theorem sliced_partitions_equivalent (s : sliced.Session) (a : Spec.SlicedDiff.State)
    (first second : List Usize) (h : SessionRel s a)
    (hs : (first.map (·.val)).sum = (second.map (·.val)).sum) :
    observeSliced first s ⦃ x => observeSliced second s ⦃ y => x = y ⦄ ⦄ := by
  apply spec_mono (sliced_observe_refines first s a h)
  intro x hx
  apply spec_mono (sliced_observe_refines second s a h)
  intro y hy
  rw [hx, hy, hs]

/-- Enough total fuel completes with the exact established policy script, or
    precisely an output-capacity failure; the bound includes every DP cell. -/
theorem sliced_run_complete (s : sliced.Session) (grants : List Usize)
    (h : SessionRel s (Spec.SlicedDiff.initial s.source.val s.target.val))
    (hg : Spec.cells s.source.length s.target.length + (Spec.trace s.source.val s.target.val).length ≤
      (grants.map (·.val)).sum) :
    observeSliced grants s ⦃ observed =>
      observed.1 ≤ (grants.map (·.val)).sum ∧
      observed.2 = if (Spec.diff s.source.val s.target.val).length ≤ s.out.length then
        (.complete (Spec.diff s.source.val s.target.val).length, some (Spec.diff s.source.val s.target.val))
      else (.failed .outputCapacity, none) ⦄ := by
  apply spec_mono (sliced_observe_refines grants s _ h)
  intro observed he
  rw [he]
  refine ⟨Spec.SlicedDiff.advance_bounded _ _ _, ?_⟩
  obtain ⟨hd, hf, hp⟩ := Spec.SlicedDiff.initial_complete s.source.val s.target.val s.out.length
    (grants.map (·.val)).sum hg
  by_cases hc : (Spec.diff s.source.val s.target.val).length ≤ s.out.length
  · have hn := hf.mpr hc
    simp [Spec.SlicedDiff.outcome, hn, hd, hp hn, hc]
  · have hn : (Spec.SlicedDiff.advance s.out.length (grants.map (·.val)).sum
        (Spec.SlicedDiff.initial s.source.val s.target.val)).2.failed = true := by
      cases hb : (Spec.SlicedDiff.advance s.out.length (grants.map (·.val)).sum
        (Spec.SlicedDiff.initial s.source.val s.target.val)).2.failed <;> simp_all
    simp [Spec.SlicedDiff.outcome, hn, hc]

/-- Construction followed by any finite sequence of public advances and output
    extraction refines the independent semantic state machine, including yields. -/
theorem sliced_start_observe (source target : Slice U8) (table : Slice Usize)
    (out : Slice vdiff_contracts.span.Span) (grants : List Usize)
    (hc : Spec.cells source.length target.length ≤ table.length) :
    sliced.start source target table out ⦃ r _ => ∃ s, r = .Ok s ∧
      observeSliced grants s ⦃ observed =>
        let expected := Spec.SlicedDiff.advance out.length (grants.map (·.val)).sum
          (Spec.SlicedDiff.initial source.val target.val)
        observed = (expected.1, Spec.SlicedDiff.outcome expected.2,
          if expected.2.failed = false ∧ Spec.SlicedDiff.done expected.2 = true
            then some (Spec.runs expected.2.past) else none) ⦄ ⦄ := by
  apply spec_mono (sliced_start_success source target table out hc)
  rintro ⟨r, back⟩ ⟨s, hr, hs, ht, htab, ho, hrel, _⟩
  refine ⟨s, hr, ?_⟩
  have hh := sliced_observe_refines grants s _ hrel
  simpa only [ho] using hh

theorem initialization_advance_progress {S Storage : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) (abstract : S → Storage)
    (perform : Spec.Initialization.Action → Storage → Bool × Storage)
    (hp : InitializationSinkSpec inst abstract perform)
    (s : vdiff_kernel.initialization.Initialization) (sink : S) (grant : Usize)
    (hg : 0 < grant.val) (hd : Spec.Initialization.done (absInitialization s (abstract sink)) = false) :
    vdiff_kernel.initialization.advance inst s sink grant ⦃ report _ _ =>
      0 < report.work_used.val ∧ report.work_used.val ≤ grant.val ⦄ := by
  apply spec_mono (initialization_advance_refines inst abstract perform hp s sink grant)
  rintro ⟨report, t, next⟩ ⟨_, hu, hb, _⟩
  exact ⟨hu ▸ Spec.Initialization.advance_progress perform grant.val _ hg hd, hb⟩

/-- Equal total grants preserve the complete abstract provider state as well as
    reported work and status. No native-width bound on the sum is needed. -/
theorem initialization_partitions_equivalent {S Storage : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) (abstract : S → Storage)
    (perform : Spec.Initialization.Action → Storage → Bool × Storage)
    (hp : InitializationSinkSpec inst abstract perform)
    (s : vdiff_kernel.initialization.Initialization) (sink : S) (first second : List Usize)
    (hs : (first.map (·.val)).sum = (second.map (·.val)).sum) :
    observeInitialization inst abstract first s sink ⦃ x =>
      observeInitialization inst abstract second s sink ⦃ y => x = y ⦄ ⦄ := by
  apply spec_mono (initialization_observe_refines inst abstract perform hp first s sink)
  intro x hx
  apply spec_mono (initialization_observe_refines inst abstract perform hp second s sink)
  intro y hy
  rw [hx, hy, hs]

/-- Every finite preparation reaches success or latched failure within its
    remaining action count, assuming normally returning provider methods. -/
theorem initialization_run_complete {S Storage : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) (abstract : S → Storage)
    (perform : Spec.Initialization.Action → Storage → Bool × Storage)
    (hp : InitializationSinkSpec inst abstract perform)
    (s : vdiff_kernel.initialization.Initialization) (sink : S) (grants : List Usize)
    (hg : Spec.Initialization.rank (absInitialization s (abstract sink)) ≤ (grants.map (·.val)).sum) :
    observeInitialization inst abstract grants s sink ⦃ observed =>
      observed.1 ≤ (grants.map (·.val)).sum ∧ Spec.Initialization.done observed.2.2 = true ⦄ := by
  apply spec_mono (initialization_observe_refines inst abstract perform hp grants s sink)
  intro observed he
  rw [he]
  exact ⟨Spec.Initialization.advance_bounded _ _ _, Spec.Initialization.advance_complete _ _ _ hg⟩

/-- Nonvacuous success from construction: an accepting provider initializes
    every requested slot in order, with exactly one charged unit per slot. -/
theorem initialization_start_success {S Storage : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) (abstract : S → Storage)
    (perform : Spec.Initialization.Action → Storage → Bool × Storage)
    (hp : InitializationSinkSpec inst abstract perform)
    (cells spans : Usize) (sink : S) (grants : List Usize)
    (ha : Spec.Initialization.Accepts perform
      (Spec.Initialization.initial cells.val spans.val (abstract sink)).pending (abstract sink))
    (hg : cells.val + spans.val ≤ (grants.map (·.val)).sum) :
    vdiff_kernel.initialization.start cells spans ⦃ s =>
      observeInitialization inst abstract grants s sink ⦃ observed =>
        observed = (cells.val + spans.val, .complete,
          ⟨[], Spec.Initialization.execute perform
            (Spec.Initialization.initial cells.val spans.val (abstract sink)).pending (abstract sink), false⟩) ⦄ ⦄ := by
  let* ⟨s, hs⟩ ← initialization_start_refines cells spans (abstract sink)
  apply spec_mono (initialization_observe_refines inst abstract perform hp grants s sink)
  intro observed he
  rw [hs] at he
  have hh := Spec.Initialization.accepts_success perform
    (Spec.Initialization.initial cells.val spans.val (abstract sink)).pending (abstract sink)
    (grants.map (·.val)).sum ha (by simpa [Spec.Initialization.initial] using hg)
  simp only [Spec.Initialization.initial] at hh he
  rw [hh] at he
  simpa [Spec.Initialization.initial, Spec.Initialization.outcome] using he

/-- Admission with a cleanup reserve within the total yields a valid preparing
    coordinator whose computation and cleanup balances sum to the total. -/
theorem coordinator_admit_success (job : vdiff_contracts.coordinator.JobRef)
    (total cleanup : Usize) (hc : cleanup.val ≤ total.val) :
    vdiff_kernel.coordinator.admit job total cleanup ⦃ r => ∃ c, r = .Ok c ∧
      Spec.Coordinator.Valid Usize.max (absCoordinator c) ∧
      Spec.Fuel.potential (absLedger c.ledger) = total.val ∧
      (absCoordinator c).phase = .preparing ∧
      (absCoordinator c).job = absJobRef job ⦄ := by
  apply spec_mono (coordinator_admit_refines job total cleanup)
  intro r h
  have hs : Spec.Coordinator.admit (absJobRef job) total.val cleanup.val =
      .ok ⟨absJobRef job, ⟨total.val - cleanup.val, cleanup.val, 0, false, false⟩, .preparing⟩ := by
    simp [Spec.Coordinator.admit, Spec.Fuel.create, Nat.not_lt.mpr hc]
  rw [hs] at h
  cases r with
  | Err e => simp [absCoordinatorResult] at h
  | Ok c =>
    refine ⟨c, rfl, ?_⟩
    simp only [absCoordinatorResult, Except.ok.injEq] at h
    have hok : Spec.Coordinator.admit (absJobRef job) total.val cleanup.val =
        .ok (absCoordinator c) := by
      rw [hs, h]
    exact Spec.Coordinator.admit_valid (absJobRef job) total.val cleanup.val
      Usize.max (absCoordinator c) (by scalar_tac) hok

theorem coordinator_admit_rejects (job : vdiff_contracts.coordinator.JobRef)
    (total cleanup : Usize) (hc : total.val < cleanup.val) :
    vdiff_kernel.coordinator.admit job total cleanup ⦃ r => r = .Err .CleanupLimit ⦄ := by
  apply spec_mono (coordinator_admit_refines job total cleanup)
  intro r h
  cases r with
  | Ok s => simp [absCoordinatorResult, Spec.Coordinator.admit, Spec.Fuel.create, hc] at h
  | Err e => cases e <;> simp_all [absCoordinatorResult, absCoordinatorError, Spec.Coordinator.admit, Spec.Fuel.create]

theorem coordinator_reserve_success (c : vdiff_kernel.coordinator.Coordinator)
    (who : vdiff_contracts.coordinator.JobRef) (requested minimum : Usize)
    (hc : Spec.Coordinator.correlated (absCoordinator c) (absJobRef who) = true)
    (hd : (absCoordinator c).phase ≠ .done) (hf : (absCoordinator c).phase ≠ .failed)
    (ha : c.ledger.active = false) (hm : minimum.val > 0)
    (hr : minimum.val ≤ requested.val) (hb : minimum.val ≤ Spec.Fuel.balance (absLedger c.ledger)) :
    vdiff_kernel.coordinator.reserve c who requested minimum ⦃ r t => ∃ grant,
      r = .Ok grant ∧ grant.val = min requested.val (Spec.Fuel.balance (absLedger c.ledger)) ∧
      absLedger t.ledger = { absLedger c.ledger with grant := grant.val, active := true } ∧
      (absCoordinator t).phase = (absCoordinator c).phase ⦄ := by
  have ha' : (absLedger c.ledger).active = false := by simp [absLedger, ha]
  have hp := Spec.Fuel.reserve_progress (absLedger c.ledger) requested.val minimum.val ha' hm hr hb
  have hl : (absCoordinator c).ledger = absLedger c.ledger := rfl
  have hs : Spec.Coordinator.reserve (absCoordinator c) (absJobRef who) requested.val minimum.val =
      (.ok (min requested.val (Spec.Fuel.balance (absLedger c.ledger))),
        { absCoordinator c with ledger := { absLedger c.ledger with
          grant := min requested.val (Spec.Fuel.balance (absLedger c.ledger)), active := true } }) := by
    simp [Spec.Coordinator.reserve, hc, hd, hf, hl, hp]
  apply spec_mono (coordinator_reserve_refines c who requested minimum)
  rintro ⟨r, t⟩ h
  rw [hs] at h
  cases r with
  | Err e => simp [absCoordinatorResult] at h
  | Ok grant =>
    simp only [absCoordinatorResult, Prod.mk.injEq] at h
    obtain ⟨hg, ht⟩ := h
    have hgv : grant.val = min requested.val (Spec.Fuel.balance (absLedger c.ledger)) := by
      simpa using hg
    refine ⟨grant, rfl, hgv, ?_, ?_⟩
    · have hl' := congrArg Spec.Coordinator.Coordinator.ledger ht
      rw [← hgv] at hl'
      simpa [absCoordinator] using hl'
    · have hph := congrArg Spec.Coordinator.Coordinator.phase ht
      simpa [absCoordinator] using hph

theorem coordinator_reserve_bounds (c : vdiff_kernel.coordinator.Coordinator)
    (who : vdiff_contracts.coordinator.JobRef) (requested minimum : Usize) :
    vdiff_kernel.coordinator.reserve c who requested minimum ⦃ r t => ∀ grant, r = .Ok grant →
      grant.val ≤ requested.val ∧ grant.val ≤ Spec.Fuel.balance (absLedger c.ledger) ∧
      minimum.val > 0 ∧ (requested.val > 0 → minimum.val ≤ grant.val) ∧
      (absCoordinator t).phase = (absCoordinator c).phase ∧
      absLedger t.ledger = { absLedger c.ledger with grant := grant.val, active := true } ⦄ := by
  apply spec_mono (coordinator_reserve_refines c who requested minimum)
  rintro ⟨r, t⟩ h grant hr
  subst hr
  have hs := Spec.Coordinator.reserve_success (absCoordinator c) (absJobRef who)
    requested.val minimum.val grant.val (absCoordinator t) h.symm
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.2⟩

theorem coordinator_settle_charges (c : vdiff_kernel.coordinator.Coordinator)
    (who : vdiff_contracts.coordinator.JobRef) (used : Usize)
    (hv : Spec.Coordinator.Valid Usize.max (absCoordinator c)) :
    vdiff_kernel.coordinator.settle c who used ⦃ r t => r = .Ok () →
      Spec.Fuel.potential (absLedger t.ledger) + used.val = Spec.Fuel.potential (absLedger c.ledger) ∧
      (absCoordinator t).phase = (absCoordinator c).phase ∧
      t.ledger.active = false ∧ t.ledger.grant.val = 0 ∧
      t.ledger.cleaning = c.ledger.cleaning ∧
      (c.ledger.cleaning = false → t.ledger.cleanup = c.ledger.cleanup) ∧
      (c.ledger.cleaning = true → t.ledger.computation = c.ledger.computation) ⦄ := by
  apply spec_mono (coordinator_settle_refines c who used hv)
  rintro ⟨r, t⟩ h hr
  subst hr
  have hc := Spec.Coordinator.settle_charges (absCoordinator c) (absJobRef who) used.val
    Usize.max (absCoordinator t) hv h.symm
  exact ⟨hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
    fun hs => UScalar.eq_of_val_eq (hc.2.2.2.2.2.2.1 hs),
    fun hs => UScalar.eq_of_val_eq (hc.2.2.2.2.2.2.2 hs)⟩

theorem coordinator_errors_atomic (c : vdiff_kernel.coordinator.Coordinator)
    (who : vdiff_contracts.coordinator.JobRef) (requested minimum used : Usize)
    (prev dst : vdiff_contracts.coordinator.Phase)
    (hv : Spec.Coordinator.Valid Usize.max (absCoordinator c)) :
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
      ∀ e, r = .Err e → absCoordinator t = absCoordinator c ⦄) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply spec_mono (coordinator_reserve_refines c who requested minimum)
    rintro ⟨r, t⟩ h e he
    subst he
    exact Spec.Coordinator.reserve_error _ _ _ _ _ _ h.symm
  · apply spec_mono (coordinator_settle_refines c who used hv)
    rintro ⟨r, t⟩ h e he
    subst he
    exact Spec.Coordinator.settle_error _ _ _ _ _ h.symm
  · apply spec_mono (coordinator_enter_refines c who prev dst)
    rintro ⟨r, t⟩ h e he
    subst he
    exact Spec.Coordinator.enter_error _ _ _ _ _ _ h.symm
  · apply spec_mono (coordinator_start_cleanup_refines c who)
    rintro ⟨r, t⟩ h e he
    subst he
    exact Spec.Coordinator.cleanup_error _ _ _ _ h.symm
  · apply spec_mono (coordinator_fail_refines c who)
    rintro ⟨r, t⟩ h e he
    subst he
    exact Spec.Coordinator.fail_error _ _ _ _ h.symm
  · apply spec_mono (coordinator_finish_refines c who)
    rintro ⟨r, t⟩ h e he
    subst he
    exact Spec.Coordinator.finish_error _ _ _ _ h.symm

/-- A grant bounds the work charged to the checker, and the charged work is exactly
    the specification's bounded work for that grant. -/
theorem checking_advance_bounded (s : plan.CheckSession) (grant : Usize)
    (hg : Good s.source s.target s.spans s.cursor) :
    plan.advance s grant ⦃ (rep, _) => rep.work_used.val ≤ grant.val ⦄ := by
  apply spec_mono (checking_advance_spec s grant hg)
  rintro ⟨rep, s'⟩ h
  show rep.work_used.val ≤ grant.val
  rw [h.1]
  exact Spec.Checking.drive_bounded grant.val (absSession s)

/-- Two grant partitions with the same total leave the specification's machine in the
    same state and charge the same work, so the strict result does not depend on
    how the work was split. -/
theorem checking_partitions_equivalent (grants₁ grants₂ : List ℕ) (st : Spec.Checking.State U8)
    (h : grants₁.sum = grants₂.sum) :
    Spec.Slicing.partition Spec.Checking.step Spec.Checking.terminal grants₁ st =
      Spec.Slicing.partition Spec.Checking.step Spec.Checking.terminal grants₂ st :=
  Spec.Checking.partitions_eq grants₁ grants₂ st h


end VerifiedDiff
