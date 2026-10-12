import VerifiedDiff.Refinement.Abstraction
import VerifiedDiff.Proofs.Initialization

open Aeneas Aeneas.Std Result WP
open VerifiedDiffRust VerifiedDiffRust.vdiff_kernel

namespace VerifiedDiff.Refinement

@[step] theorem initialization_start_refines (cells spans : Usize) (storage : Storage) :
    initialization.start cells spans ⦃ s =>
      absInitialization s storage = Spec.Initialization.initial cells.val spans.val storage ⦄ := by
  simp [initialization.start, WP.spec_ok, absInitialization, Spec.Initialization.initial]

theorem initialization_empty (s : initialization.Initialization) (storage : Storage) :
    (absInitialization s storage).pending.isEmpty = (s.cells.val == 0 && s.spans.val == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [absInitialization]

@[step] theorem initialization_terminal_refines (s : initialization.Initialization) (storage : Storage) :
    initialization.terminal s ⦃ b => b = Spec.Initialization.done (absInitialization s storage) ⦄ := by
  unfold Spec.Initialization.done
  rw [initialization_empty]
  unfold initialization.terminal
  step* <;> simp_all [absInitialization]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, beq_iff_eq]
  constructor <;> intro h <;> scalar_tac

@[step] theorem initialization_outcome_refines (s : initialization.Initialization) (storage : Storage) :
    initialization.outcome s ⦃ o => absInitOutcome o = Spec.Initialization.outcome (absInitialization s storage) ⦄ := by
  unfold Spec.Initialization.outcome
  rw [initialization_empty]
  unfold initialization.outcome
  step* <;> simp_all [absInitialization, absInitOutcome]
  all_goals scalar_tac

@[step] theorem initialization_step_refines {S Storage : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) (abstract : S → Storage)
    (perform : Spec.Initialization.Action → Storage → Bool × Storage)
    (hp : InitializationSinkSpec inst abstract perform)
    (s : initialization.Initialization) (sink : S)
    (hd : Spec.Initialization.done (absInitialization s (abstract sink)) = false) :
    initialization.step inst s sink ⦃ t next =>
      absInitialization t (abstract next) = Spec.Initialization.step perform (absInitialization s (abstract sink)) ⦄ := by
  have hf : s.failed = false := by simpa [Spec.Initialization.done, absInitialization] using (Bool.or_eq_false_iff.mp hd).1
  have hn : s.cells.val > 0 ∨ s.spans.val > 0 := by
    unfold Spec.Initialization.done at hd
    rw [initialization_empty] at hd
    simp only [absInitialization, hf, Bool.false_or, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hd
    omega
  unfold initialization.step
  split
  · have hc : 0 < s.cells.val := by scalar_tac
    have he : s.cells.val = (s.cells.val - 1) + 1 := by omega
    have hr : List.replicate s.cells.val Spec.Initialization.Action.cell =
        .cell :: List.replicate (s.cells.val - 1) .cell := by
      conv_lhs => rw [he]
      rw [List.replicate_succ]
    clear he
    let* ⟨accepted, next, heffect⟩ ← hp.1 sink
    unfold Spec.Initialization.step absInitialization
    rw [hr]
    simp only [hf, Bool.false_eq_true, ↓reduceIte, List.cons_append, ← heffect]
    split
    · let* ⟨cells, hcells, _⟩ ← Usize.sub_spec
      simp_all [absInitialization, WP.spec_ok]
    · simp_all [absInitialization, WP.spec_ok]
  · have hc : s.cells.val = 0 := by scalar_tac
    have hs : 0 < s.spans.val := by omega
    have he : s.spans.val = (s.spans.val - 1) + 1 := by omega
    have hr : List.replicate s.spans.val Spec.Initialization.Action.span =
        .span :: List.replicate (s.spans.val - 1) .span := by
      conv_lhs => rw [he]
      rw [List.replicate_succ]
    clear he
    let* ⟨accepted, next, heffect⟩ ← hp.2 sink
    unfold Spec.Initialization.step absInitialization
    simp only [hc, List.replicate_zero, List.nil_append, hr, hf, Bool.false_eq_true, ↓reduceIte, ← heffect]
    split
    · let* ⟨spans, hspans, _⟩ ← Usize.sub_spec
      simp_all [absInitialization, WP.spec_ok]
    · simp_all [absInitialization, WP.spec_ok]

theorem initialization_loop_refines {S Storage : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) (abstract : S → Storage)
    (perform : Spec.Initialization.Action → Storage → Bool × Storage)
    (hp : InitializationSinkSpec inst abstract perform)
    (s : initialization.Initialization) (sink : S) (grant used : Usize)
    (hu : used.val ≤ grant.val) :
    initialization.advance_loop inst s sink grant used ⦃ t next finalUsed =>
      let expected := Spec.Initialization.advance perform (grant.val - used.val) (absInitialization s (abstract sink))
      absInitialization t (abstract next) = expected.2 ∧
        finalUsed.val = used.val + expected.1 ∧ finalUsed.val ≤ grant.val ⦄ := by
  unfold initialization.advance_loop
  split
  · have hlt : used.val < grant.val := by scalar_tac
    let* ⟨terminal, ht⟩ ← initialization_terminal_refines s (abstract sink)
    split
    · have hd : Spec.Initialization.done (absInitialization s (abstract sink)) = true := by simp_all
      have he := Spec.Initialization.advance_terminal perform (grant.val - used.val) _ hd
      simp [WP.spec_ok, he, hu]
    · have hd : Spec.Initialization.done (absInitialization s (abstract sink)) = false := by simp_all
      let* ⟨t, next, hstep⟩ ← initialization_step_refines inst abstract perform hp s sink hd
      let* ⟨used1, hu1⟩ ← Usize.add_spec
      have hbound : used1.val ≤ grant.val := by omega
      have hfuel : grant.val - used.val = (grant.val - used1.val) + 1 := by omega
      have he : Spec.Initialization.advance perform (grant.val - used.val) (absInitialization s (abstract sink)) =
          let q := Spec.Initialization.advance perform (grant.val - used1.val)
            (Spec.Initialization.step perform (absInitialization s (abstract sink)))
          (q.1 + 1, q.2) := by
        rw [hfuel]
        simp [Spec.Initialization.advance, Spec.Slicing.drive, hd]
      let* ⟨result, storage, finalUsed, hr, hused, hfinal⟩ ←
        initialization_loop_refines inst abstract perform hp t next grant used1 hbound
      rw [hstep] at hr hused
      rw [he]
      exact ⟨hr, by dsimp only; omega, hfinal⟩
  · have heq : used.val = grant.val := by scalar_tac
    simp [WP.spec_ok, heq, Spec.Initialization.advance_zero]
termination_by grant.val - used.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem initialization_advance_refines {S Storage : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) (abstract : S → Storage)
    (perform : Spec.Initialization.Action → Storage → Bool × Storage)
    (hp : InitializationSinkSpec inst abstract perform)
    (s : initialization.Initialization) (sink : S) (grant : Usize) :
    initialization.advance inst s sink grant ⦃ report t next =>
      let expected := Spec.Initialization.advance perform grant.val (absInitialization s (abstract sink))
      absInitialization t (abstract next) = expected.2 ∧
        report.work_used.val = expected.1 ∧ report.work_used.val ≤ grant.val ∧
        absInitOutcome report.outcome = Spec.Initialization.outcome expected.2 ⦄ := by
  unfold initialization.advance
  let* ⟨t, next, used, ht, hu, hbound⟩ ← initialization_loop_refines inst abstract perform hp s sink grant 0#usize (by scalar_tac)
  simp only [UScalar.val, Nat.sub_zero, Nat.zero_add] at ht hu
  let* ⟨o, ho⟩ ← initialization_outcome_refines t (abstract next)
  exact ⟨ht, hu, hbound, by rw [ho, ht]; rfl⟩

theorem initialization_advance_zero {S : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S)
    (s : initialization.Initialization) (sink : S) :
    initialization.advance inst s sink 0#usize ⦃ report t next =>
      t = s ∧ next = sink ∧ report.work_used.val = 0 ∧
        absInitOutcome report.outcome = Spec.Initialization.outcome (absInitialization s sink) ⦄ := by
  unfold initialization.advance initialization.advance_loop
  split
  · scalar_tac
  · let* ⟨o, ho⟩ ← initialization_outcome_refines s sink
    exact ⟨by scalar_tac, ho⟩

theorem initialization_advance_terminal {S : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S)
    (s : initialization.Initialization) (sink : S) (grant : Usize)
    (hd : Spec.Initialization.done (absInitialization s sink) = true) :
    initialization.advance inst s sink grant ⦃ report t next =>
      t = s ∧ next = sink ∧ report.work_used.val = 0 ∧
        absInitOutcome report.outcome = Spec.Initialization.outcome (absInitialization s sink) ⦄ := by
  unfold initialization.advance initialization.advance_loop
  split
  · let* ⟨b, hb⟩ ← initialization_terminal_refines s sink
    rw [hd] at hb
    subst b
    simp only [↓reduceIte]
    let* ⟨o, ho⟩ ← initialization_outcome_refines s sink
    exact ⟨by scalar_tac, ho⟩
  · let* ⟨o, ho⟩ ← initialization_outcome_refines s sink
    exact ⟨by scalar_tac, ho⟩

theorem initialization_run_refines {S Storage : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) (abstract : S → Storage)
    (perform : Spec.Initialization.Action → Storage → Bool × Storage)
    (hp : InitializationSinkSpec inst abstract perform)
    (grants : List Usize) (s : initialization.Initialization) (sink : S) :
    runInitialization inst grants s sink ⦃ used status t next =>
      let expected := Spec.Initialization.advance perform (grants.map (·.val)).sum
        (absInitialization s (abstract sink))
      absInitialization t (abstract next) = expected.2 ∧ used = expected.1 ∧
        absInitOutcome status = Spec.Initialization.outcome expected.2 ⦄ := by
  induction grants generalizing s sink with
  | nil =>
    unfold runInitialization
    let* ⟨report, t, next, ht, hu, _, ho⟩ ← initialization_advance_refines inst abstract perform hp s sink 0#usize
    exact ⟨ht, hu, ho⟩
  | cons grant rest ih =>
    unfold runInitialization
    let* ⟨report, t, next, ht, hu, _, ho⟩ ← initialization_advance_refines inst abstract perform hp s sink grant
    let* ⟨used, status, u, final, ht', hu', ho'⟩ ← ih t next
    rw [ht] at ht' hu' ho'
    have he := Spec.Slicing.compose (Spec.Initialization.step perform) Spec.Initialization.done
      grant.val (rest.map (·.val)).sum (absInitialization s (abstract sink))
    change Spec.Initialization.advance perform _ _ = _ at he
    simp only [List.map_cons, List.sum_cons, he]
    exact ⟨ht', by rw [hu, hu']; rfl, ho'⟩

theorem initialization_observe_refines {S Storage : Type}
    (inst : vdiff_contracts.initialization.InitializationSink S) (abstract : S → Storage)
    (perform : Spec.Initialization.Action → Storage → Bool × Storage)
    (hp : InitializationSinkSpec inst abstract perform)
    (grants : List Usize) (s : initialization.Initialization) (sink : S) :
    observeInitialization inst abstract grants s sink ⦃ observed =>
      let expected := Spec.Initialization.advance perform (grants.map (·.val)).sum
        (absInitialization s (abstract sink))
      observed = (expected.1, Spec.Initialization.outcome expected.2, expected.2) ⦄ := by
  unfold observeInitialization
  let* ⟨used, status, t, next, ht, hu, ho⟩ ← initialization_run_refines inst abstract perform hp grants s sink
  simp [hu, ho, ht]

end VerifiedDiff.Refinement
