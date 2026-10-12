import VerifiedDiff.Refinement.Vdp1
import VerifiedDiff.Refinement.Apply

open Aeneas Aeneas.Std Result WP
open VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust

namespace VerifiedDiff.Refinement

open VerifiedDiff.Spec.Vdp1 (applyEvent applyEvents)

theorem write_map {α β} (f : α → β) (buffer bytes : List α) (d : Nat) :
    (Spec.write buffer d bytes).map f = Spec.write (buffer.map f) d (bytes.map f) := by
  simp [Spec.write, List.map_take, List.map_drop]

@[step] theorem applier_spec : vdp1.applier ⦃ a => a.source.val = 0 ∧ a.target.val = 0 ⦄ := by
  unfold vdp1.applier; simp

@[step] theorem check_header_spec (d : vdp1.Decoder) (a : vdp1.Applier) (source out : Slice U8)
    (wf : Wf d) (hfull : d.header_len.val = 144) :
    vdp1.check_header d source out ⦃ r =>
      applyEvent (source.val.map (·.val)) (absApply a out) (.header (absControl d).header) =
        match r with
        | .Ok () => .ok (absApply a out)
        | .Err e => .error (absApplyError e) ⦄ := by
  obtain ⟨hs, ht, -, -, -, -, -, -, -⟩ := wf_full wf hfull
  unfold vdp1.check_header
  step* <;> simp only [absApply, applyEvent, hs, ht, List.length_map, absApplyError] <;>
    simp_all

@[step] theorem apply_span_spec (a : vdp1.Applier) (source out : Slice U8)
    (s : vdiff_contracts.span.Span) :
    vdp1.apply_span a source out s ⦃ r a' out' =>
      applyEvent (source.val.map (·.val)) (absApply a out) (.span (absSpan s)) =
        match r with
        | .Ok () => .ok (absApply a' out')
        | .Err e => .error (absApplyError e) ⦄ := by
  unfold vdp1.apply_span
  rcases s with ⟨k, n⟩
  cases k <;> simp only <;> step* <;>
    simp_all [absApply, absSpan, absKind, applyEvent, absApplyError, write_map, List.map_take,
      List.map_drop]

@[step] theorem apply_literal_spec (a : vdp1.Applier) (out chunk : Slice U8) (start len : Usize)
    (src : List Nat) (hc : start.val + len.val ≤ chunk.length) (ha : a.target.val ≤ out.length) :
    vdp1.apply_literal a out chunk start len ⦃ r a' out' =>
      applyEvents src (absApply a out)
          (((chunk.val.drop start.val).take len.val).map fun b => .literal b.val) =
        match r with
        | .Ok () => .ok (absApply a' out')
        | .Err e => .error (absApplyError e) ⦄ := by
  have hmap : (((chunk.val.drop start.val).take len.val).map fun b => Spec.Vdp1.Event.literal b.val) =
      ((((chunk.val.drop start.val).take len.val).map (·.val)).map Spec.Vdp1.Event.literal) := by
    simp [List.map_map, Function.comp_def]
  have hlen : (((chunk.val.drop start.val).take len.val).map (·.val)).length = len.val := by
    simp; scalar_tac
  unfold vdp1.apply_literal
  step*
  · rw [hmap]
    simp only [absApply]
    rw [Spec.Vdp1.applyEvents_literals _ _ _ _ _ (by rw [hlen]; simp; scalar_tac), hlen, out1_post]
    simp [write_map, List.map_take, List.map_drop, i2_post]
  · rw [hmap]
    simp only [absApply]
    rw [Spec.Vdp1.applyEvents_literals_error _ _ _ _ _ (by simp; scalar_tac) (by rw [hlen]; simp; scalar_tac)]
    rfl

theorem apply_event_eq (a : vdp1.Applier) (d : vdp1.Decoder) (source out chunk : Slice U8)
    (ev : vdiff_contracts.vdp1.Event) (i k : Nat) (wf : Wf d) (ha : ApplierWf a out)
    (hk : k ≤ chunk.length) (hshape : EventShape i k d (some ev)) :
    vdp1.apply_event a d source out chunk ev ⦃ r a' out' =>
      applyEvents (source.val.map (·.val)) (absApply a out) (absEvent chunk.val d.header_bytes ev) =
        match r with
        | .Ok () => .ok (absApply a' out')
        | .Err e => .error (absApplyError e) ⦄ := by
  unfold vdp1.apply_event
  rcases ev with h | s | ⟨start, len⟩
  · obtain ⟨hfull, hhdr⟩ := hshape
    simp only
    apply WP.spec_bind (check_header_spec d a source out wf hfull)
    intro r hr
    simp only [WP.spec_ok]
    simp only [absEvent, applyEvents]
    rw [hhdr, hr]
    cases r <;> rfl
  · simp only
    apply spec_mono (apply_span_spec a source out s)
    rintro ⟨r, a', out'⟩ h
    simp only [absEvent, applyEvents]
    rw [h]
    cases r <;> rfl
  · simp only
    exact apply_literal_spec a out chunk start len _ (by have := hshape.2; omega) ha

/-- Applying an event that `next` reported, with the decoder `next` returned, to
    the staging buffer the applier is used with: the specification's event
    application, and the applier stays well formed for the same buffer. -/
@[step] theorem apply_event_spec (a : vdp1.Applier) (d : vdp1.Decoder) (source out chunk : Slice U8)
    (ev : vdiff_contracts.vdp1.Event) (i k : Nat) (wf : Wf d) (ha : ApplierWf a out)
    (hk : k ≤ chunk.length) (hshape : EventShape i k d (some ev)) :
    vdp1.apply_event a d source out chunk ev ⦃ r a' out' =>
      match r with
      | .Ok () => ApplierWf a' out' ∧ out'.length = out.length ∧
          applyEvents (source.val.map (·.val)) (absApply a out) (absEvent chunk.val d.header_bytes ev) =
            .ok (absApply a' out')
      | .Err e => applyEvents (source.val.map (·.val)) (absApply a out)
          (absEvent chunk.val d.header_bytes ev) = .error (absApplyError e) ⦄ := by
  apply spec_mono (apply_event_eq a d source out chunk ev i k wf ha hk hshape)
  rintro ⟨r, a', out'⟩ h
  rcases r with ⟨⟩ | e
  · have hb := Spec.Vdp1.applyEvents_bounds _ _ _ _ _ _ (by simpa [absApply, ApplierWf] using ha) h
    simp only [absApply, List.length_map] at hb
    exact ⟨hb.1, hb.2, h⟩
  · exact h

/-- The applier is total by itself: `apply_event` terminates without panicking
    on any inputs, including events and decoders that `next` did not produce. -/
theorem apply_event_terminates (a : vdp1.Applier) (d : vdp1.Decoder) (source out chunk : Slice U8)
    (ev : vdiff_contracts.vdp1.Event) :
    vdp1.apply_event a d source out chunk ev ⦃ _ _ _ => True ⦄ := by
  unfold vdp1.apply_event
  rcases ev with h | s | ⟨start, len⟩
  · simp only
    unfold vdp1.check_header
    step*
    split
    · simp
    · step*
      split <;> simp
  · simp only
    apply spec_mono (apply_span_spec a source out s)
    simp
  · simp only
    unfold vdp1.apply_literal
    step*

/-- A fresh applier is at the start of the source and of any staging buffer. -/
theorem applier_init : vdp1.applier ⦃ a => ∀ out : Slice U8, ApplierWf a out ∧
    absApply a out = (0, 0, out.val.map (·.val)) ⦄ := by
  unfold vdp1.applier
  simp [ApplierWf, absApply]

/-- `written` reports the applier's staging position. -/
@[step] theorem written_spec (a : vdp1.Applier) (out : Slice U8) :
    vdp1.written a ⦃ n => n.val = (absApply a out).2.1 ⦄ := by
  unfold vdp1.written
  simp [absApply]

theorem patch_step_spec (d : vdp1.Decoder) (a : vdp1.Applier) (source out patch : Slice U8)
    (at' : Usize) (wf : Wf d) (ha : a.target.val ≤ out.length) (hat : at'.val ≤ patch.length) :
    vdp1.patch_step d a source out patch at' ⦃ r d' a' out' => d'.limits = d.limits ∧
      match r with
      | .Ok k => Wf d' ∧ at'.val ≤ k.val ∧ k.val ≤ patch.length ∧
          (at'.val < patch.length → at'.val < k.val) ∧ a'.target.val ≤ out'.length ∧
          ∃ evs, Spec.Vdp1.run (absLimits d.limits) (absControl d)
              (((patch.val.drop at'.val).take (k.val - at'.val)).map (·.val)) = .ok (absControl d', evs) ∧
            applyEvents (source.val.map (·.val)) (absApply a out) evs = .ok (absApply a' out')
      | .Err (.Decode e) => ∃ k, at'.val ≤ k ∧ k ≤ patch.length ∧
          Spec.Vdp1.run (absLimits d.limits) (absControl d)
            (((patch.val.drop at'.val).take (k - at'.val)).map (·.val)) = .error (absDecodeError e)
      | .Err (.Apply e) => ∃ k c evs, at'.val ≤ k ∧ k ≤ patch.length ∧
          Spec.Vdp1.run (absLimits d.limits) (absControl d)
            (((patch.val.drop at'.val).take (k - at'.val)).map (·.val)) = .ok (c, evs) ∧
          applyEvents (source.val.map (·.val)) (absApply a out) evs = .error (absApplyError e) ⦄ := by
  unfold vdp1.patch_step vdp1.next_at
  apply WP.spec_bind (next_loop_spec d patch at' wf hat)
  rintro ⟨r, d1⟩ ⟨hlim, hr⟩
  rcases r with ⟨k, ev⟩ | e
  · obtain ⟨hwf1, hk1, hk2, hpos, hnone, hshape, hrun⟩ := hr
    rcases ev with _ | ev
    · step*
      refine ⟨hlim, hwf1, hk1, hk2, hpos, ha, [], ?_, rfl⟩
      simpa [absEvents] using hrun
    · apply WP.spec_bind (apply_event_spec a d1 source out patch ev at'.val k.val hwf1 ha hk2 hshape)
      rintro ⟨r1, a1, out1⟩ happ
      rcases r1 with ⟨⟩ | e
      · obtain ⟨ha1, -, happ⟩ := happ
        step*
        refine ⟨hlim, hwf1, hk1, hk2, hpos, ha1, absEvent patch.val d1.header_bytes ev,
          by simpa [absEvents] using hrun, happ⟩
      · step*
        exact ⟨hlim, k.val, _, _, hk1, hk2, by simpa [absEvents] using hrun, happ⟩
  · step*

theorem take_split {α} (l : List α) (i k : Nat) (h : i ≤ k) :
    l.take k = l.take i ++ (l.drop i).take (k - i) := by
  rw [← List.take_add, Nat.add_sub_cancel' h]

theorem apply_patch_loop_spec (source patch out : Slice U8) (d : vdp1.Decoder) (a : vdp1.Applier)
    (i : Usize) (O0 : List Nat) (wf : Wf d) (ha : a.target.val ≤ out.length)
    (hi : i.val ≤ patch.length)
    (hinv : ∃ evs, Spec.Vdp1.run (absLimits d.limits) .initial ((patch.val.take i.val).map (·.val)) =
        .ok (absControl d, evs) ∧
      applyEvents (source.val.map (·.val)) (0, 0, O0) evs = .ok (absApply a out)) :
    vdp1.apply_patch_loop source patch out d a i ⦃ r out' =>
      DriverPost (absLimits d.limits) (source.val.map (·.val)) O0 (patch.val.map (·.val)) r out' ⦄ := by
  obtain ⟨evs, hrun, happ⟩ := hinv
  unfold vdp1.apply_patch_loop
  dsimp only
  split
  · rename_i hlt
    apply WP.spec_bind (patch_step_spec d a source out patch i wf ha hi)
    rintro ⟨r, d1, a1, out1⟩ ⟨hlim, hr⟩
    rcases r with k | (e | e)
    · obtain ⟨hwf1, hk1, hk2, hpos, ha1, evs2, hrun2, happ2⟩ := hr
      have hmono := apply_patch_loop_spec source patch out1 d1 a1 k O0 hwf1 ha1 hk2 ⟨evs ++ evs2, ?_, ?_⟩
      · rw [hlim] at hmono; exact hmono
      · rw [hlim, take_split patch.val i.val k.val hk1, List.map_append, Spec.Vdp1.run_append, hrun]
        simp only
        rw [hrun2]
      · rw [Spec.Vdp1.applyEvents_append, happ]
        exact happ2
    · obtain ⟨k, hk1, hk2, hrun2⟩ := hr
      step*
      simp only [DriverPost]
      unfold Spec.Vdp1.decode
      rw [show patch.val.map (·.val) = (patch.val.take k).map (·.val) ++ (patch.val.drop k).map (·.val) by
        rw [← List.map_append, List.take_append_drop],
        take_split patch.val i.val k hk1, List.map_append, Spec.Vdp1.run_append, Spec.Vdp1.run_append, hrun]
      simp only
      rw [hrun2]
    · obtain ⟨k, c, evs2, hk1, hk2, hrun2, happ2⟩ := hr
      step*
      simp only [DriverPost]
      refine ⟨k, c, evs ++ evs2, ?_, ?_⟩
      · rw [← List.map_take, take_split patch.val i.val k hk1, List.map_append, Spec.Vdp1.run_append, hrun]
        simp only
        rw [hrun2]
      · rw [Spec.Vdp1.applyEvents_append, happ]
        exact happ2
  · rename_i hge
    have hend : i.val = patch.length := by scalar_tac
    rw [hend, List.take_of_length_le (le_refl _)] at hrun
    apply WP.spec_bind (finish_refines d wf)
    rintro r hr
    rcases r with ⟨⟩ | e
    · step*
      exact ⟨absControl d, evs, hrun, hr.symm, a.source.val, happ⟩
    · step*
      simp only [DriverPost, Spec.Vdp1.decode, hrun, ← hr]
termination_by patch.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem apply_patch_spec (source patch out : Slice U8) (limits : vdiff_contracts.vdp1.Limits) :
    vdp1.apply_patch source patch out limits ⦃ r out' =>
      DriverPost (absLimits limits) (source.val.map (·.val)) (out.val.map (·.val))
        (patch.val.map (·.val)) r out' ⦄ := by
  unfold vdp1.apply_patch
  apply WP.spec_bind (decoder_spec limits)
  rintro d ⟨hlim, hwf, hinit⟩
  apply WP.spec_bind applier_spec
  rintro a ⟨hs, ht⟩
  have := apply_patch_loop_spec source patch out d a 0#usize (out.val.map (·.val)) hwf
    (by simp [ht]) (by simp) ⟨[], by simp [hinit, Spec.Vdp1.run], by simp [absApply, hs, ht, applyEvents]⟩
  rw [hlim] at this
  exact this

end VerifiedDiff.Refinement
