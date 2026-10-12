-- Generated from conformance/initialization.tsv by tools/fixtures.py.
import VerifiedDiff.Public

open Aeneas Aeneas.Std Result WP VerifiedDiffRust
open VerifiedDiff VerifiedDiff.Refinement

namespace VerifiedDiff.InitializationFixtures

abbrev History := List (Spec.Initialization.Action × Bool)

def perform (failAfter : Option Nat) (action : Spec.Initialization.Action)
    (history : History) : Bool × History :=
  let accepted := failAfter != some history.length
  (accepted, history ++ [(action, accepted)])

def provider (failAfter : Option Nat) : vdiff_contracts.initialization.InitializationSink History :=
  ⟨fun h => ok (perform failAfter .cell h), fun h => ok (perform failAfter .span h)⟩

theorem provider_spec (failAfter : Option Nat) :
    InitializationSinkSpec (provider failAfter) id (perform failAfter) := by
  constructor <;> intro h <;> simp [InitializationSinkSpec, provider, perform, WP.spec_ok]

def count (action : Spec.Initialization.Action) (history : History) : Nat :=
  (history.filter (fun entry => entry.1 == action && entry.2)).length

namespace empty
def failAfter : Option Nat := none
def s0 : Spec.Initialization.State History := Spec.Initialization.initial 0 0 []
def s1 := (Spec.Initialization.advance (perform failAfter) 0 s0).2
theorem report0 : (Spec.Initialization.advance (perform failAfter) 0 s0).1 = 0 ∧
    Spec.Initialization.outcome s1 = .complete := by decide
def s2 := (Spec.Initialization.advance (perform failAfter) 1 s1).2
theorem report1 : (Spec.Initialization.advance (perform failAfter) 1 s1).1 = 0 ∧
    Spec.Initialization.outcome s2 = .complete := by decide
def s3 := (Spec.Initialization.advance (perform failAfter) 9 s2).2
theorem report2 : (Spec.Initialization.advance (perform failAfter) 9 s2).1 = 0 ∧
    Spec.Initialization.outcome s3 = .complete := by decide
theorem final_effects : count .cell s3.storage = 0 ∧
    count .span s3.storage = 0 ∧ s3.storage.length = 0 := by decide
def grants : List Usize := [0#usize, 1#usize, 9#usize]
theorem rust_observes : vdiff_kernel.initialization.start 0#usize 0#usize ⦃ s =>
    observeInitialization (provider failAfter) id grants s [] ⦃ o => o = (0, .complete, s3) ⦄ ⦄ := by
  let* ⟨s, hs⟩ ← initialization_start_refines 0#usize 0#usize ([] : History)
  apply spec_mono (initialization_observe_refines (provider failAfter) id (perform failAfter)
    (provider_spec failAfter) grants s [])
  intro o ho
  simp only [id_eq] at ho
  rw [hs] at ho
  rw [ho]
  decide
end empty

namespace zero_only
def failAfter : Option Nat := none
def s0 : Spec.Initialization.State History := Spec.Initialization.initial 2 2 []
def s1 := (Spec.Initialization.advance (perform failAfter) 0 s0).2
theorem report0 : (Spec.Initialization.advance (perform failAfter) 0 s0).1 = 0 ∧
    Spec.Initialization.outcome s1 = .yielded := by decide
def s2 := (Spec.Initialization.advance (perform failAfter) 0 s1).2
theorem report1 : (Spec.Initialization.advance (perform failAfter) 0 s1).1 = 0 ∧
    Spec.Initialization.outcome s2 = .yielded := by decide
theorem final_effects : count .cell s2.storage = 0 ∧
    count .span s2.storage = 0 ∧ s2.storage.length = 0 := by decide
def grants : List Usize := [0#usize, 0#usize]
theorem rust_observes : vdiff_kernel.initialization.start 2#usize 2#usize ⦃ s =>
    observeInitialization (provider failAfter) id grants s [] ⦃ o => o = (0, .yielded, s2) ⦄ ⦄ := by
  let* ⟨s, hs⟩ ← initialization_start_refines 2#usize 2#usize ([] : History)
  apply spec_mono (initialization_observe_refines (provider failAfter) id (perform failAfter)
    (provider_spec failAfter) grants s [])
  intro o ho
  simp only [id_eq] at ho
  rw [hs] at ho
  rw [ho]
  decide
end zero_only

namespace cells_only
def failAfter : Option Nat := none
def s0 : Spec.Initialization.State History := Spec.Initialization.initial 2 0 []
def s1 := (Spec.Initialization.advance (perform failAfter) 1 s0).2
theorem report0 : (Spec.Initialization.advance (perform failAfter) 1 s0).1 = 1 ∧
    Spec.Initialization.outcome s1 = .yielded := by decide
def s2 := (Spec.Initialization.advance (perform failAfter) 1 s1).2
theorem report1 : (Spec.Initialization.advance (perform failAfter) 1 s1).1 = 1 ∧
    Spec.Initialization.outcome s2 = .complete := by decide
def s3 := (Spec.Initialization.advance (perform failAfter) 9 s2).2
theorem report2 : (Spec.Initialization.advance (perform failAfter) 9 s2).1 = 0 ∧
    Spec.Initialization.outcome s3 = .complete := by decide
theorem final_effects : count .cell s3.storage = 2 ∧
    count .span s3.storage = 0 ∧ s3.storage.length = 2 := by decide
def grants : List Usize := [1#usize, 1#usize, 9#usize]
theorem rust_observes : vdiff_kernel.initialization.start 2#usize 0#usize ⦃ s =>
    observeInitialization (provider failAfter) id grants s [] ⦃ o => o = (2, .complete, s3) ⦄ ⦄ := by
  let* ⟨s, hs⟩ ← initialization_start_refines 2#usize 0#usize ([] : History)
  apply spec_mono (initialization_observe_refines (provider failAfter) id (perform failAfter)
    (provider_spec failAfter) grants s [])
  intro o ho
  simp only [id_eq] at ho
  rw [hs] at ho
  rw [ho]
  decide
end cells_only

namespace spans_only
def failAfter : Option Nat := none
def s0 : Spec.Initialization.State History := Spec.Initialization.initial 0 2 []
def s1 := (Spec.Initialization.advance (perform failAfter) 1 s0).2
theorem report0 : (Spec.Initialization.advance (perform failAfter) 1 s0).1 = 1 ∧
    Spec.Initialization.outcome s1 = .yielded := by decide
def s2 := (Spec.Initialization.advance (perform failAfter) 1 s1).2
theorem report1 : (Spec.Initialization.advance (perform failAfter) 1 s1).1 = 1 ∧
    Spec.Initialization.outcome s2 = .complete := by decide
def s3 := (Spec.Initialization.advance (perform failAfter) 9 s2).2
theorem report2 : (Spec.Initialization.advance (perform failAfter) 9 s2).1 = 0 ∧
    Spec.Initialization.outcome s3 = .complete := by decide
theorem final_effects : count .cell s3.storage = 0 ∧
    count .span s3.storage = 2 ∧ s3.storage.length = 2 := by decide
def grants : List Usize := [1#usize, 1#usize, 9#usize]
theorem rust_observes : vdiff_kernel.initialization.start 0#usize 2#usize ⦃ s =>
    observeInitialization (provider failAfter) id grants s [] ⦃ o => o = (2, .complete, s3) ⦄ ⦄ := by
  let* ⟨s, hs⟩ ← initialization_start_refines 0#usize 2#usize ([] : History)
  apply spec_mono (initialization_observe_refines (provider failAfter) id (perform failAfter)
    (provider_spec failAfter) grants s [])
  intro o ho
  simp only [id_eq] at ho
  rw [hs] at ho
  rw [ho]
  decide
end spans_only

namespace phase_split
def failAfter : Option Nat := none
def s0 : Spec.Initialization.State History := Spec.Initialization.initial 2 3 []
def s1 := (Spec.Initialization.advance (perform failAfter) 1 s0).2
theorem report0 : (Spec.Initialization.advance (perform failAfter) 1 s0).1 = 1 ∧
    Spec.Initialization.outcome s1 = .yielded := by decide
def s2 := (Spec.Initialization.advance (perform failAfter) 1 s1).2
theorem report1 : (Spec.Initialization.advance (perform failAfter) 1 s1).1 = 1 ∧
    Spec.Initialization.outcome s2 = .yielded := by decide
def s3 := (Spec.Initialization.advance (perform failAfter) 1 s2).2
theorem report2 : (Spec.Initialization.advance (perform failAfter) 1 s2).1 = 1 ∧
    Spec.Initialization.outcome s3 = .yielded := by decide
def s4 := (Spec.Initialization.advance (perform failAfter) 0 s3).2
theorem report3 : (Spec.Initialization.advance (perform failAfter) 0 s3).1 = 0 ∧
    Spec.Initialization.outcome s4 = .yielded := by decide
def s5 := (Spec.Initialization.advance (perform failAfter) 2 s4).2
theorem report4 : (Spec.Initialization.advance (perform failAfter) 2 s4).1 = 2 ∧
    Spec.Initialization.outcome s5 = .complete := by decide
theorem final_effects : count .cell s5.storage = 2 ∧
    count .span s5.storage = 3 ∧ s5.storage.length = 5 := by decide
def grants : List Usize := [1#usize, 1#usize, 1#usize, 0#usize, 2#usize]
theorem rust_observes : vdiff_kernel.initialization.start 2#usize 3#usize ⦃ s =>
    observeInitialization (provider failAfter) id grants s [] ⦃ o => o = (5, .complete, s5) ⦄ ⦄ := by
  let* ⟨s, hs⟩ ← initialization_start_refines 2#usize 3#usize ([] : History)
  apply spec_mono (initialization_observe_refines (provider failAfter) id (perform failAfter)
    (provider_spec failAfter) grants s [])
  intro o ho
  simp only [id_eq] at ho
  rw [hs] at ho
  rw [ho]
  decide
end phase_split

namespace large_grant
def failAfter : Option Nat := none
def s0 : Spec.Initialization.State History := Spec.Initialization.initial 3 2 []
def s1 := (Spec.Initialization.advance (perform failAfter) 100 s0).2
theorem report0 : (Spec.Initialization.advance (perform failAfter) 100 s0).1 = 5 ∧
    Spec.Initialization.outcome s1 = .complete := by decide
def s2 := (Spec.Initialization.advance (perform failAfter) 1 s1).2
theorem report1 : (Spec.Initialization.advance (perform failAfter) 1 s1).1 = 0 ∧
    Spec.Initialization.outcome s2 = .complete := by decide
theorem final_effects : count .cell s2.storage = 3 ∧
    count .span s2.storage = 2 ∧ s2.storage.length = 5 := by decide
def grants : List Usize := [100#usize, 1#usize]
theorem rust_observes : vdiff_kernel.initialization.start 3#usize 2#usize ⦃ s =>
    observeInitialization (provider failAfter) id grants s [] ⦃ o => o = (5, .complete, s2) ⦄ ⦄ := by
  let* ⟨s, hs⟩ ← initialization_start_refines 3#usize 2#usize ([] : History)
  apply spec_mono (initialization_observe_refines (provider failAfter) id (perform failAfter)
    (provider_spec failAfter) grants s [])
  intro o ho
  simp only [id_eq] at ho
  rw [hs] at ho
  rw [ho]
  decide
end large_grant

namespace fail_first
def failAfter : Option Nat := some 0
def s0 : Spec.Initialization.State History := Spec.Initialization.initial 2 2 []
def s1 := (Spec.Initialization.advance (perform failAfter) 0 s0).2
theorem report0 : (Spec.Initialization.advance (perform failAfter) 0 s0).1 = 0 ∧
    Spec.Initialization.outcome s1 = .yielded := by decide
def s2 := (Spec.Initialization.advance (perform failAfter) 1 s1).2
theorem report1 : (Spec.Initialization.advance (perform failAfter) 1 s1).1 = 1 ∧
    Spec.Initialization.outcome s2 = .failed := by decide
def s3 := (Spec.Initialization.advance (perform failAfter) 1 s2).2
theorem report2 : (Spec.Initialization.advance (perform failAfter) 1 s2).1 = 0 ∧
    Spec.Initialization.outcome s3 = .failed := by decide
def s4 := (Spec.Initialization.advance (perform failAfter) 9 s3).2
theorem report3 : (Spec.Initialization.advance (perform failAfter) 9 s3).1 = 0 ∧
    Spec.Initialization.outcome s4 = .failed := by decide
theorem final_effects : count .cell s4.storage = 0 ∧
    count .span s4.storage = 0 ∧ s4.storage.length = 1 := by decide
def grants : List Usize := [0#usize, 1#usize, 1#usize, 9#usize]
theorem rust_observes : vdiff_kernel.initialization.start 2#usize 2#usize ⦃ s =>
    observeInitialization (provider failAfter) id grants s [] ⦃ o => o = (1, .failed, s4) ⦄ ⦄ := by
  let* ⟨s, hs⟩ ← initialization_start_refines 2#usize 2#usize ([] : History)
  apply spec_mono (initialization_observe_refines (provider failAfter) id (perform failAfter)
    (provider_spec failAfter) grants s [])
  intro o ho
  simp only [id_eq] at ho
  rw [hs] at ho
  rw [ho]
  decide
end fail_first

namespace fail_cell
def failAfter : Option Nat := some 1
def s0 : Spec.Initialization.State History := Spec.Initialization.initial 3 2 []
def s1 := (Spec.Initialization.advance (perform failAfter) 1 s0).2
theorem report0 : (Spec.Initialization.advance (perform failAfter) 1 s0).1 = 1 ∧
    Spec.Initialization.outcome s1 = .yielded := by decide
def s2 := (Spec.Initialization.advance (perform failAfter) 3 s1).2
theorem report1 : (Spec.Initialization.advance (perform failAfter) 3 s1).1 = 1 ∧
    Spec.Initialization.outcome s2 = .failed := by decide
def s3 := (Spec.Initialization.advance (perform failAfter) 2 s2).2
theorem report2 : (Spec.Initialization.advance (perform failAfter) 2 s2).1 = 0 ∧
    Spec.Initialization.outcome s3 = .failed := by decide
theorem final_effects : count .cell s3.storage = 1 ∧
    count .span s3.storage = 0 ∧ s3.storage.length = 2 := by decide
def grants : List Usize := [1#usize, 3#usize, 2#usize]
theorem rust_observes : vdiff_kernel.initialization.start 3#usize 2#usize ⦃ s =>
    observeInitialization (provider failAfter) id grants s [] ⦃ o => o = (2, .failed, s3) ⦄ ⦄ := by
  let* ⟨s, hs⟩ ← initialization_start_refines 3#usize 2#usize ([] : History)
  apply spec_mono (initialization_observe_refines (provider failAfter) id (perform failAfter)
    (provider_spec failAfter) grants s [])
  intro o ho
  simp only [id_eq] at ho
  rw [hs] at ho
  rw [ho]
  decide
end fail_cell

namespace fail_phase
def failAfter : Option Nat := some 2
def s0 : Spec.Initialization.State History := Spec.Initialization.initial 2 3 []
def s1 := (Spec.Initialization.advance (perform failAfter) 2 s0).2
theorem report0 : (Spec.Initialization.advance (perform failAfter) 2 s0).1 = 2 ∧
    Spec.Initialization.outcome s1 = .yielded := by decide
def s2 := (Spec.Initialization.advance (perform failAfter) 1 s1).2
theorem report1 : (Spec.Initialization.advance (perform failAfter) 1 s1).1 = 1 ∧
    Spec.Initialization.outcome s2 = .failed := by decide
def s3 := (Spec.Initialization.advance (perform failAfter) 3 s2).2
theorem report2 : (Spec.Initialization.advance (perform failAfter) 3 s2).1 = 0 ∧
    Spec.Initialization.outcome s3 = .failed := by decide
theorem final_effects : count .cell s3.storage = 2 ∧
    count .span s3.storage = 0 ∧ s3.storage.length = 3 := by decide
def grants : List Usize := [2#usize, 1#usize, 3#usize]
theorem rust_observes : vdiff_kernel.initialization.start 2#usize 3#usize ⦃ s =>
    observeInitialization (provider failAfter) id grants s [] ⦃ o => o = (3, .failed, s3) ⦄ ⦄ := by
  let* ⟨s, hs⟩ ← initialization_start_refines 2#usize 3#usize ([] : History)
  apply spec_mono (initialization_observe_refines (provider failAfter) id (perform failAfter)
    (provider_spec failAfter) grants s [])
  intro o ho
  simp only [id_eq] at ho
  rw [hs] at ho
  rw [ho]
  decide
end fail_phase

namespace fail_span
def failAfter : Option Nat := some 2
def s0 : Spec.Initialization.State History := Spec.Initialization.initial 1 3 []
def s1 := (Spec.Initialization.advance (perform failAfter) 1 s0).2
theorem report0 : (Spec.Initialization.advance (perform failAfter) 1 s0).1 = 1 ∧
    Spec.Initialization.outcome s1 = .yielded := by decide
def s2 := (Spec.Initialization.advance (perform failAfter) 4 s1).2
theorem report1 : (Spec.Initialization.advance (perform failAfter) 4 s1).1 = 2 ∧
    Spec.Initialization.outcome s2 = .failed := by decide
def s3 := (Spec.Initialization.advance (perform failAfter) 3 s2).2
theorem report2 : (Spec.Initialization.advance (perform failAfter) 3 s2).1 = 0 ∧
    Spec.Initialization.outcome s3 = .failed := by decide
theorem final_effects : count .cell s3.storage = 1 ∧
    count .span s3.storage = 1 ∧ s3.storage.length = 3 := by decide
def grants : List Usize := [1#usize, 4#usize, 3#usize]
theorem rust_observes : vdiff_kernel.initialization.start 1#usize 3#usize ⦃ s =>
    observeInitialization (provider failAfter) id grants s [] ⦃ o => o = (3, .failed, s3) ⦄ ⦄ := by
  let* ⟨s, hs⟩ ← initialization_start_refines 1#usize 3#usize ([] : History)
  apply spec_mono (initialization_observe_refines (provider failAfter) id (perform failAfter)
    (provider_spec failAfter) grants s [])
  intro o ho
  simp only [id_eq] at ho
  rw [hs] at ho
  rw [ho]
  decide
end fail_span

namespace fail_after_end
def failAfter : Option Nat := some 3
def s0 : Spec.Initialization.State History := Spec.Initialization.initial 2 1 []
def s1 := (Spec.Initialization.advance (perform failAfter) 3 s0).2
theorem report0 : (Spec.Initialization.advance (perform failAfter) 3 s0).1 = 3 ∧
    Spec.Initialization.outcome s1 = .complete := by decide
def s2 := (Spec.Initialization.advance (perform failAfter) 9 s1).2
theorem report1 : (Spec.Initialization.advance (perform failAfter) 9 s1).1 = 0 ∧
    Spec.Initialization.outcome s2 = .complete := by decide
theorem final_effects : count .cell s2.storage = 2 ∧
    count .span s2.storage = 1 ∧ s2.storage.length = 3 := by decide
def grants : List Usize := [3#usize, 9#usize]
theorem rust_observes : vdiff_kernel.initialization.start 2#usize 1#usize ⦃ s =>
    observeInitialization (provider failAfter) id grants s [] ⦃ o => o = (3, .complete, s2) ⦄ ⦄ := by
  let* ⟨s, hs⟩ ← initialization_start_refines 2#usize 1#usize ([] : History)
  apply spec_mono (initialization_observe_refines (provider failAfter) id (perform failAfter)
    (provider_spec failAfter) grants s [])
  intro o ho
  simp only [id_eq] at ho
  rw [hs] at ho
  rw [ho]
  decide
end fail_after_end

namespace fail_last
def failAfter : Option Nat := some 2
def s0 : Spec.Initialization.State History := Spec.Initialization.initial 2 1 []
def s1 := (Spec.Initialization.advance (perform failAfter) 2 s0).2
theorem report0 : (Spec.Initialization.advance (perform failAfter) 2 s0).1 = 2 ∧
    Spec.Initialization.outcome s1 = .yielded := by decide
def s2 := (Spec.Initialization.advance (perform failAfter) 1 s1).2
theorem report1 : (Spec.Initialization.advance (perform failAfter) 1 s1).1 = 1 ∧
    Spec.Initialization.outcome s2 = .failed := by decide
def s3 := (Spec.Initialization.advance (perform failAfter) 1 s2).2
theorem report2 : (Spec.Initialization.advance (perform failAfter) 1 s2).1 = 0 ∧
    Spec.Initialization.outcome s3 = .failed := by decide
theorem final_effects : count .cell s3.storage = 2 ∧
    count .span s3.storage = 0 ∧ s3.storage.length = 3 := by decide
def grants : List Usize := [2#usize, 1#usize, 1#usize]
theorem rust_observes : vdiff_kernel.initialization.start 2#usize 1#usize ⦃ s =>
    observeInitialization (provider failAfter) id grants s [] ⦃ o => o = (3, .failed, s3) ⦄ ⦄ := by
  let* ⟨s, hs⟩ ← initialization_start_refines 2#usize 1#usize ([] : History)
  apply spec_mono (initialization_observe_refines (provider failAfter) id (perform failAfter)
    (provider_spec failAfter) grants s [])
  intro o ho
  simp only [id_eq] at ho
  rw [hs] at ho
  rw [ho]
  decide
end fail_last

namespace partial_cells
def failAfter : Option Nat := none
def s0 : Spec.Initialization.State History := Spec.Initialization.initial 3 2 []
def s1 := (Spec.Initialization.advance (perform failAfter) 1 s0).2
theorem report0 : (Spec.Initialization.advance (perform failAfter) 1 s0).1 = 1 ∧
    Spec.Initialization.outcome s1 = .yielded := by decide
def s2 := (Spec.Initialization.advance (perform failAfter) 1 s1).2
theorem report1 : (Spec.Initialization.advance (perform failAfter) 1 s1).1 = 1 ∧
    Spec.Initialization.outcome s2 = .yielded := by decide
def s3 := (Spec.Initialization.advance (perform failAfter) 0 s2).2
theorem report2 : (Spec.Initialization.advance (perform failAfter) 0 s2).1 = 0 ∧
    Spec.Initialization.outcome s3 = .yielded := by decide
theorem final_effects : count .cell s3.storage = 2 ∧
    count .span s3.storage = 0 ∧ s3.storage.length = 2 := by decide
def grants : List Usize := [1#usize, 1#usize, 0#usize]
theorem rust_observes : vdiff_kernel.initialization.start 3#usize 2#usize ⦃ s =>
    observeInitialization (provider failAfter) id grants s [] ⦃ o => o = (2, .yielded, s3) ⦄ ⦄ := by
  let* ⟨s, hs⟩ ← initialization_start_refines 3#usize 2#usize ([] : History)
  apply spec_mono (initialization_observe_refines (provider failAfter) id (perform failAfter)
    (provider_spec failAfter) grants s [])
  intro o ho
  simp only [id_eq] at ho
  rw [hs] at ho
  rw [ho]
  decide
end partial_cells

namespace partial_phase
def failAfter : Option Nat := none
def s0 : Spec.Initialization.State History := Spec.Initialization.initial 3 2 []
def s1 := (Spec.Initialization.advance (perform failAfter) 1 s0).2
theorem report0 : (Spec.Initialization.advance (perform failAfter) 1 s0).1 = 1 ∧
    Spec.Initialization.outcome s1 = .yielded := by decide
def s2 := (Spec.Initialization.advance (perform failAfter) 2 s1).2
theorem report1 : (Spec.Initialization.advance (perform failAfter) 2 s1).1 = 2 ∧
    Spec.Initialization.outcome s2 = .yielded := by decide
theorem final_effects : count .cell s2.storage = 3 ∧
    count .span s2.storage = 0 ∧ s2.storage.length = 3 := by decide
def grants : List Usize := [1#usize, 2#usize]
theorem rust_observes : vdiff_kernel.initialization.start 3#usize 2#usize ⦃ s =>
    observeInitialization (provider failAfter) id grants s [] ⦃ o => o = (3, .yielded, s2) ⦄ ⦄ := by
  let* ⟨s, hs⟩ ← initialization_start_refines 3#usize 2#usize ([] : History)
  apply spec_mono (initialization_observe_refines (provider failAfter) id (perform failAfter)
    (provider_spec failAfter) grants s [])
  intro o ho
  simp only [id_eq] at ho
  rw [hs] at ho
  rw [ho]
  decide
end partial_phase

namespace partial_spans
def failAfter : Option Nat := none
def s0 : Spec.Initialization.State History := Spec.Initialization.initial 2 3 []
def s1 := (Spec.Initialization.advance (perform failAfter) 4 s0).2
theorem report0 : (Spec.Initialization.advance (perform failAfter) 4 s0).1 = 4 ∧
    Spec.Initialization.outcome s1 = .yielded := by decide
def s2 := (Spec.Initialization.advance (perform failAfter) 0 s1).2
theorem report1 : (Spec.Initialization.advance (perform failAfter) 0 s1).1 = 0 ∧
    Spec.Initialization.outcome s2 = .yielded := by decide
theorem final_effects : count .cell s2.storage = 2 ∧
    count .span s2.storage = 2 ∧ s2.storage.length = 4 := by decide
def grants : List Usize := [4#usize, 0#usize]
theorem rust_observes : vdiff_kernel.initialization.start 2#usize 3#usize ⦃ s =>
    observeInitialization (provider failAfter) id grants s [] ⦃ o => o = (4, .yielded, s2) ⦄ ⦄ := by
  let* ⟨s, hs⟩ ← initialization_start_refines 2#usize 3#usize ([] : History)
  apply spec_mono (initialization_observe_refines (provider failAfter) id (perform failAfter)
    (provider_spec failAfter) grants s [])
  intro o ho
  simp only [id_eq] at ho
  rw [hs] at ho
  rw [ho]
  decide
end partial_spans

namespace empty_rejector
def failAfter : Option Nat := some 0
def s0 : Spec.Initialization.State History := Spec.Initialization.initial 0 0 []
def s1 := (Spec.Initialization.advance (perform failAfter) 1 s0).2
theorem report0 : (Spec.Initialization.advance (perform failAfter) 1 s0).1 = 0 ∧
    Spec.Initialization.outcome s1 = .complete := by decide
def s2 := (Spec.Initialization.advance (perform failAfter) 9 s1).2
theorem report1 : (Spec.Initialization.advance (perform failAfter) 9 s1).1 = 0 ∧
    Spec.Initialization.outcome s2 = .complete := by decide
theorem final_effects : count .cell s2.storage = 0 ∧
    count .span s2.storage = 0 ∧ s2.storage.length = 0 := by decide
def grants : List Usize := [1#usize, 9#usize]
theorem rust_observes : vdiff_kernel.initialization.start 0#usize 0#usize ⦃ s =>
    observeInitialization (provider failAfter) id grants s [] ⦃ o => o = (0, .complete, s2) ⦄ ⦄ := by
  let* ⟨s, hs⟩ ← initialization_start_refines 0#usize 0#usize ([] : History)
  apply spec_mono (initialization_observe_refines (provider failAfter) id (perform failAfter)
    (provider_spec failAfter) grants s [])
  intro o ho
  simp only [id_eq] at ho
  rw [hs] at ho
  rw [ho]
  decide
end empty_rejector

namespace span_rejector
def failAfter : Option Nat := some 0
def s0 : Spec.Initialization.State History := Spec.Initialization.initial 0 1 []
def s1 := (Spec.Initialization.advance (perform failAfter) 0 s0).2
theorem report0 : (Spec.Initialization.advance (perform failAfter) 0 s0).1 = 0 ∧
    Spec.Initialization.outcome s1 = .yielded := by decide
def s2 := (Spec.Initialization.advance (perform failAfter) 1 s1).2
theorem report1 : (Spec.Initialization.advance (perform failAfter) 1 s1).1 = 1 ∧
    Spec.Initialization.outcome s2 = .failed := by decide
def s3 := (Spec.Initialization.advance (perform failAfter) 1 s2).2
theorem report2 : (Spec.Initialization.advance (perform failAfter) 1 s2).1 = 0 ∧
    Spec.Initialization.outcome s3 = .failed := by decide
theorem final_effects : count .cell s3.storage = 0 ∧
    count .span s3.storage = 0 ∧ s3.storage.length = 1 := by decide
def grants : List Usize := [0#usize, 1#usize, 1#usize]
theorem rust_observes : vdiff_kernel.initialization.start 0#usize 1#usize ⦃ s =>
    observeInitialization (provider failAfter) id grants s [] ⦃ o => o = (1, .failed, s3) ⦄ ⦄ := by
  let* ⟨s, hs⟩ ← initialization_start_refines 0#usize 1#usize ([] : History)
  apply spec_mono (initialization_observe_refines (provider failAfter) id (perform failAfter)
    (provider_spec failAfter) grants s [])
  intro o ho
  simp only [id_eq] at ho
  rw [hs] at ho
  rw [ho]
  decide
end span_rejector

end VerifiedDiff.InitializationFixtures
