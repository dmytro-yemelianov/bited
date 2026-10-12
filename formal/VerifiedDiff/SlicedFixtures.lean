-- Generated from conformance/sliced.tsv by tools/fixtures.py.
import VerifiedDiff.Public

open Aeneas Aeneas.Std Result WP VerifiedDiffRust.vdiff_engine VerifiedDiffRust
open VerifiedDiff VerifiedDiff.Refinement

namespace VerifiedDiff.SlicedFixtures.empty_zero
def source : Slice U8 := Slice.from [] (by scalar_tac)
def target : Slice U8 := Slice.from [] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 1 999#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 0 ⟨.Insert, 777#usize⟩) (by scalar_tac)
def s0 := Spec.SlicedDiff.initial source.val target.val
def s1 := (Spec.SlicedDiff.advance 0 0 s0).2
theorem report0 : (Spec.SlicedDiff.advance 0 0 s0).1 = 0 ∧
    Spec.SlicedDiff.outcome s1 = .yielded := by decide
def s2 := (Spec.SlicedDiff.advance 0 0 s1).2
theorem report1 : (Spec.SlicedDiff.advance 0 0 s1).1 = 0 ∧
    Spec.SlicedDiff.outcome s2 = .yielded := by decide
def grants : List Usize := [0#usize, 0#usize]
theorem rust_observes : sliced.start source target table out ⦃ r _ =>
    ∃ s, r = .Ok s ∧ observeSliced grants s ⦃ o => o = (0, .yielded, none) ⦄ ⦄ := by
  apply spec_mono (sliced_start_observe source target table out grants (by decide))
  rintro ⟨r, back⟩ ⟨s, hr, hs⟩
  refine ⟨s, hr, ?_⟩
  apply spec_mono hs
  intro o ho
  rw [ho]
  decide
end VerifiedDiff.SlicedFixtures.empty_zero

namespace VerifiedDiff.SlicedFixtures.empty_complete
def source : Slice U8 := Slice.from [] (by scalar_tac)
def target : Slice U8 := Slice.from [] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 1 999#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 0 ⟨.Insert, 777#usize⟩) (by scalar_tac)
def s0 := Spec.SlicedDiff.initial source.val target.val
def s1 := (Spec.SlicedDiff.advance 0 0 s0).2
theorem report0 : (Spec.SlicedDiff.advance 0 0 s0).1 = 0 ∧
    Spec.SlicedDiff.outcome s1 = .yielded := by decide
def s2 := (Spec.SlicedDiff.advance 0 1 s1).2
theorem report1 : (Spec.SlicedDiff.advance 0 1 s1).1 = 1 ∧
    Spec.SlicedDiff.outcome s2 = .complete 0 := by decide
def s3 := (Spec.SlicedDiff.advance 0 8 s2).2
theorem report2 : (Spec.SlicedDiff.advance 0 8 s2).1 = 0 ∧
    Spec.SlicedDiff.outcome s3 = .complete 0 := by decide
def grants : List Usize := [0#usize, 1#usize, 8#usize]
theorem rust_observes : sliced.start source target table out ⦃ r _ =>
    ∃ s, r = .Ok s ∧ observeSliced grants s ⦃ o => o = (1, .complete 0, some ([])) ⦄ ⦄ := by
  apply spec_mono (sliced_start_observe source target table out grants (by decide))
  rintro ⟨r, back⟩ ⟨s, hr, hs⟩
  refine ⟨s, hr, ?_⟩
  apply spec_mono hs
  intro o ho
  rw [ho]
  decide
end VerifiedDiff.SlicedFixtures.empty_complete

namespace VerifiedDiff.SlicedFixtures.same_units
def source : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 4 999#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 1 ⟨.Insert, 777#usize⟩) (by scalar_tac)
def s0 := Spec.SlicedDiff.initial source.val target.val
def s1 := (Spec.SlicedDiff.advance 1 0 s0).2
theorem report0 : (Spec.SlicedDiff.advance 1 0 s0).1 = 0 ∧
    Spec.SlicedDiff.outcome s1 = .yielded := by decide
def s2 := (Spec.SlicedDiff.advance 1 1 s1).2
theorem report1 : (Spec.SlicedDiff.advance 1 1 s1).1 = 1 ∧
    Spec.SlicedDiff.outcome s2 = .yielded := by decide
def s3 := (Spec.SlicedDiff.advance 1 2 s2).2
theorem report2 : (Spec.SlicedDiff.advance 1 2 s2).1 = 2 ∧
    Spec.SlicedDiff.outcome s3 = .yielded := by decide
def s4 := (Spec.SlicedDiff.advance 1 1 s3).2
theorem report3 : (Spec.SlicedDiff.advance 1 1 s3).1 = 1 ∧
    Spec.SlicedDiff.outcome s4 = .yielded := by decide
def s5 := (Spec.SlicedDiff.advance 1 1 s4).2
theorem report4 : (Spec.SlicedDiff.advance 1 1 s4).1 = 1 ∧
    Spec.SlicedDiff.outcome s5 = .complete 1 := by decide
def s6 := (Spec.SlicedDiff.advance 1 7 s5).2
theorem report5 : (Spec.SlicedDiff.advance 1 7 s5).1 = 0 ∧
    Spec.SlicedDiff.outcome s6 = .complete 1 := by decide
def grants : List Usize := [0#usize, 1#usize, 2#usize, 1#usize, 1#usize, 7#usize]
theorem rust_observes : sliced.start source target table out ⦃ r _ =>
    ∃ s, r = .Ok s ∧ observeSliced grants s ⦃ o => o = (5, .complete 1, some ([⟨.keep, 1⟩])) ⦄ ⦄ := by
  apply spec_mono (sliced_start_observe source target table out grants (by decide))
  rintro ⟨r, back⟩ ⟨s, hr, hs⟩
  refine ⟨s, hr, ?_⟩
  apply spec_mono hs
  intro o ho
  rw [ho]
  decide
end VerifiedDiff.SlicedFixtures.same_units

namespace VerifiedDiff.SlicedFixtures.replace_split
def source : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [98#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 4 999#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 2 ⟨.Insert, 777#usize⟩) (by scalar_tac)
def s0 := Spec.SlicedDiff.initial source.val target.val
def s1 := (Spec.SlicedDiff.advance 2 4 s0).2
theorem report0 : (Spec.SlicedDiff.advance 2 4 s0).1 = 4 ∧
    Spec.SlicedDiff.outcome s1 = .yielded := by decide
def s2 := (Spec.SlicedDiff.advance 2 1 s1).2
theorem report1 : (Spec.SlicedDiff.advance 2 1 s1).1 = 1 ∧
    Spec.SlicedDiff.outcome s2 = .yielded := by decide
def s3 := (Spec.SlicedDiff.advance 2 0 s2).2
theorem report2 : (Spec.SlicedDiff.advance 2 0 s2).1 = 0 ∧
    Spec.SlicedDiff.outcome s3 = .yielded := by decide
def s4 := (Spec.SlicedDiff.advance 2 1 s3).2
theorem report3 : (Spec.SlicedDiff.advance 2 1 s3).1 = 1 ∧
    Spec.SlicedDiff.outcome s4 = .complete 2 := by decide
def s5 := (Spec.SlicedDiff.advance 2 9 s4).2
theorem report4 : (Spec.SlicedDiff.advance 2 9 s4).1 = 0 ∧
    Spec.SlicedDiff.outcome s5 = .complete 2 := by decide
def grants : List Usize := [4#usize, 1#usize, 0#usize, 1#usize, 9#usize]
theorem rust_observes : sliced.start source target table out ⦃ r _ =>
    ∃ s, r = .Ok s ∧ observeSliced grants s ⦃ o => o = (6, .complete 2, some ([⟨.delete, 1⟩, ⟨.insert, 1⟩])) ⦄ ⦄ := by
  apply spec_mono (sliced_start_observe source target table out grants (by decide))
  rintro ⟨r, back⟩ ⟨s, hr, hs⟩
  refine ⟨s, hr, ?_⟩
  apply spec_mono hs
  intro o ho
  rw [ho]
  decide
end VerifiedDiff.SlicedFixtures.replace_split

namespace VerifiedDiff.SlicedFixtures.replace_single
def source : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [98#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 4 999#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 2 ⟨.Insert, 777#usize⟩) (by scalar_tac)
def s0 := Spec.SlicedDiff.initial source.val target.val
def s1 := (Spec.SlicedDiff.advance 2 100 s0).2
theorem report0 : (Spec.SlicedDiff.advance 2 100 s0).1 = 6 ∧
    Spec.SlicedDiff.outcome s1 = .complete 2 := by decide
def grants : List Usize := [100#usize]
theorem rust_observes : sliced.start source target table out ⦃ r _ =>
    ∃ s, r = .Ok s ∧ observeSliced grants s ⦃ o => o = (6, .complete 2, some ([⟨.delete, 1⟩, ⟨.insert, 1⟩])) ⦄ ⦄ := by
  apply spec_mono (sliced_start_observe source target table out grants (by decide))
  rintro ⟨r, back⟩ ⟨s, hr, hs⟩
  refine ⟨s, hr, ?_⟩
  apply spec_mono hs
  intro o ho
  rw [ho]
  decide
end VerifiedDiff.SlicedFixtures.replace_single

namespace VerifiedDiff.SlicedFixtures.replace_short
def source : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [98#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 4 999#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 1 ⟨.Insert, 777#usize⟩) (by scalar_tac)
def s0 := Spec.SlicedDiff.initial source.val target.val
def s1 := (Spec.SlicedDiff.advance 1 4 s0).2
theorem report0 : (Spec.SlicedDiff.advance 1 4 s0).1 = 4 ∧
    Spec.SlicedDiff.outcome s1 = .yielded := by decide
def s2 := (Spec.SlicedDiff.advance 1 1 s1).2
theorem report1 : (Spec.SlicedDiff.advance 1 1 s1).1 = 1 ∧
    Spec.SlicedDiff.outcome s2 = .yielded := by decide
def s3 := (Spec.SlicedDiff.advance 1 1 s2).2
theorem report2 : (Spec.SlicedDiff.advance 1 1 s2).1 = 1 ∧
    Spec.SlicedDiff.outcome s3 = .failed .outputCapacity := by decide
def s4 := (Spec.SlicedDiff.advance 1 0 s3).2
theorem report3 : (Spec.SlicedDiff.advance 1 0 s3).1 = 0 ∧
    Spec.SlicedDiff.outcome s4 = .failed .outputCapacity := by decide
def s5 := (Spec.SlicedDiff.advance 1 9 s4).2
theorem report4 : (Spec.SlicedDiff.advance 1 9 s4).1 = 0 ∧
    Spec.SlicedDiff.outcome s5 = .failed .outputCapacity := by decide
def grants : List Usize := [4#usize, 1#usize, 1#usize, 0#usize, 9#usize]
theorem rust_observes : sliced.start source target table out ⦃ r _ =>
    ∃ s, r = .Ok s ∧ observeSliced grants s ⦃ o => o = (6, .failed .outputCapacity, none) ⦄ ⦄ := by
  apply spec_mono (sliced_start_observe source target table out grants (by decide))
  rintro ⟨r, back⟩ ⟨s, hr, hs⟩
  refine ⟨s, hr, ?_⟩
  apply spec_mono hs
  intro o ho
  rw [ho]
  decide
end VerifiedDiff.SlicedFixtures.replace_short

namespace VerifiedDiff.SlicedFixtures.replace_none
def source : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [98#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 4 999#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 0 ⟨.Insert, 777#usize⟩) (by scalar_tac)
def s0 := Spec.SlicedDiff.initial source.val target.val
def s1 := (Spec.SlicedDiff.advance 0 5 s0).2
theorem report0 : (Spec.SlicedDiff.advance 0 5 s0).1 = 5 ∧
    Spec.SlicedDiff.outcome s1 = .failed .outputCapacity := by decide
def s2 := (Spec.SlicedDiff.advance 0 9 s1).2
theorem report1 : (Spec.SlicedDiff.advance 0 9 s1).1 = 0 ∧
    Spec.SlicedDiff.outcome s2 = .failed .outputCapacity := by decide
def grants : List Usize := [5#usize, 9#usize]
theorem rust_observes : sliced.start source target table out ⦃ r _ =>
    ∃ s, r = .Ok s ∧ observeSliced grants s ⦃ o => o = (5, .failed .outputCapacity, none) ⦄ ⦄ := by
  apply spec_mono (sliced_start_observe source target table out grants (by decide))
  rintro ⟨r, back⟩ ⟨s, hr, hs⟩
  refine ⟨s, hr, ?_⟩
  apply spec_mono hs
  intro o ho
  rw [ho]
  decide
end VerifiedDiff.SlicedFixtures.replace_none

namespace VerifiedDiff.SlicedFixtures.delete_first
def source : Slice U8 := Slice.from [97#u8, 98#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [98#u8, 98#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 9 999#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 3 ⟨.Insert, 777#usize⟩) (by scalar_tac)
def s0 := Spec.SlicedDiff.initial source.val target.val
def s1 := (Spec.SlicedDiff.advance 3 8 s0).2
theorem report0 : (Spec.SlicedDiff.advance 3 8 s0).1 = 8 ∧
    Spec.SlicedDiff.outcome s1 = .yielded := by decide
def s2 := (Spec.SlicedDiff.advance 3 1 s1).2
theorem report1 : (Spec.SlicedDiff.advance 3 1 s1).1 = 1 ∧
    Spec.SlicedDiff.outcome s2 = .yielded := by decide
def s3 := (Spec.SlicedDiff.advance 3 1 s2).2
theorem report2 : (Spec.SlicedDiff.advance 3 1 s2).1 = 1 ∧
    Spec.SlicedDiff.outcome s3 = .yielded := by decide
def s4 := (Spec.SlicedDiff.advance 3 1 s3).2
theorem report3 : (Spec.SlicedDiff.advance 3 1 s3).1 = 1 ∧
    Spec.SlicedDiff.outcome s4 = .yielded := by decide
def s5 := (Spec.SlicedDiff.advance 3 1 s4).2
theorem report4 : (Spec.SlicedDiff.advance 3 1 s4).1 = 1 ∧
    Spec.SlicedDiff.outcome s5 = .complete 3 := by decide
def s6 := (Spec.SlicedDiff.advance 3 99 s5).2
theorem report5 : (Spec.SlicedDiff.advance 3 99 s5).1 = 0 ∧
    Spec.SlicedDiff.outcome s6 = .complete 3 := by decide
def grants : List Usize := [8#usize, 1#usize, 1#usize, 1#usize, 1#usize, 99#usize]
theorem rust_observes : sliced.start source target table out ⦃ r _ =>
    ∃ s, r = .Ok s ∧ observeSliced grants s ⦃ o => o = (12, .complete 3, some ([⟨.delete, 1⟩, ⟨.keep, 1⟩, ⟨.insert, 1⟩])) ⦄ ⦄ := by
  apply spec_mono (sliced_start_observe source target table out grants (by decide))
  rintro ⟨r, back⟩ ⟨s, hr, hs⟩
  refine ⟨s, hr, ?_⟩
  apply spec_mono hs
  intro o ho
  rw [ho]
  decide
end VerifiedDiff.SlicedFixtures.delete_first

namespace VerifiedDiff.SlicedFixtures.delete_first_short
def source : Slice U8 := Slice.from [97#u8, 98#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [98#u8, 98#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 9 999#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 2 ⟨.Insert, 777#usize⟩) (by scalar_tac)
def s0 := Spec.SlicedDiff.initial source.val target.val
def s1 := (Spec.SlicedDiff.advance 2 9 s0).2
theorem report0 : (Spec.SlicedDiff.advance 2 9 s0).1 = 9 ∧
    Spec.SlicedDiff.outcome s1 = .yielded := by decide
def s2 := (Spec.SlicedDiff.advance 2 3 s1).2
theorem report1 : (Spec.SlicedDiff.advance 2 3 s1).1 = 3 ∧
    Spec.SlicedDiff.outcome s2 = .failed .outputCapacity := by decide
def s3 := (Spec.SlicedDiff.advance 2 5 s2).2
theorem report2 : (Spec.SlicedDiff.advance 2 5 s2).1 = 0 ∧
    Spec.SlicedDiff.outcome s3 = .failed .outputCapacity := by decide
def grants : List Usize := [9#usize, 3#usize, 5#usize]
theorem rust_observes : sliced.start source target table out ⦃ r _ =>
    ∃ s, r = .Ok s ∧ observeSliced grants s ⦃ o => o = (12, .failed .outputCapacity, none) ⦄ ⦄ := by
  apply spec_mono (sliced_start_observe source target table out grants (by decide))
  rintro ⟨r, back⟩ ⟨s, hr, hs⟩
  refine ⟨s, hr, ?_⟩
  apply spec_mono hs
  intro o ho
  rw [ho]
  decide
end VerifiedDiff.SlicedFixtures.delete_first_short

namespace VerifiedDiff.SlicedFixtures.delete_first_tight
def source : Slice U8 := Slice.from [97#u8, 98#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [98#u8, 98#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 9 999#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 1 ⟨.Insert, 777#usize⟩) (by scalar_tac)
def s0 := Spec.SlicedDiff.initial source.val target.val
def s1 := (Spec.SlicedDiff.advance 1 10 s0).2
theorem report0 : (Spec.SlicedDiff.advance 1 10 s0).1 = 10 ∧
    Spec.SlicedDiff.outcome s1 = .yielded := by decide
def s2 := (Spec.SlicedDiff.advance 1 10 s1).2
theorem report1 : (Spec.SlicedDiff.advance 1 10 s1).1 = 1 ∧
    Spec.SlicedDiff.outcome s2 = .failed .outputCapacity := by decide
def s3 := (Spec.SlicedDiff.advance 1 10 s2).2
theorem report2 : (Spec.SlicedDiff.advance 1 10 s2).1 = 0 ∧
    Spec.SlicedDiff.outcome s3 = .failed .outputCapacity := by decide
def grants : List Usize := [10#usize, 10#usize, 10#usize]
theorem rust_observes : sliced.start source target table out ⦃ r _ =>
    ∃ s, r = .Ok s ∧ observeSliced grants s ⦃ o => o = (11, .failed .outputCapacity, none) ⦄ ⦄ := by
  apply spec_mono (sliced_start_observe source target table out grants (by decide))
  rintro ⟨r, back⟩ ⟨s, hr, hs⟩
  refine ⟨s, hr, ?_⟩
  apply spec_mono hs
  intro o ho
  rw [ho]
  decide
end VerifiedDiff.SlicedFixtures.delete_first_tight

namespace VerifiedDiff.SlicedFixtures.insert_coalesce
def source : Slice U8 := Slice.from [] (by scalar_tac)
def target : Slice U8 := Slice.from [97#u8, 98#u8, 99#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 4 999#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 1 ⟨.Insert, 777#usize⟩) (by scalar_tac)
def s0 := Spec.SlicedDiff.initial source.val target.val
def s1 := (Spec.SlicedDiff.advance 1 2 s0).2
theorem report0 : (Spec.SlicedDiff.advance 1 2 s0).1 = 2 ∧
    Spec.SlicedDiff.outcome s1 = .yielded := by decide
def s2 := (Spec.SlicedDiff.advance 1 2 s1).2
theorem report1 : (Spec.SlicedDiff.advance 1 2 s1).1 = 2 ∧
    Spec.SlicedDiff.outcome s2 = .yielded := by decide
def s3 := (Spec.SlicedDiff.advance 1 1 s2).2
theorem report2 : (Spec.SlicedDiff.advance 1 1 s2).1 = 1 ∧
    Spec.SlicedDiff.outcome s3 = .yielded := by decide
def s4 := (Spec.SlicedDiff.advance 1 1 s3).2
theorem report3 : (Spec.SlicedDiff.advance 1 1 s3).1 = 1 ∧
    Spec.SlicedDiff.outcome s4 = .yielded := by decide
def s5 := (Spec.SlicedDiff.advance 1 1 s4).2
theorem report4 : (Spec.SlicedDiff.advance 1 1 s4).1 = 1 ∧
    Spec.SlicedDiff.outcome s5 = .complete 1 := by decide
def s6 := (Spec.SlicedDiff.advance 1 7 s5).2
theorem report5 : (Spec.SlicedDiff.advance 1 7 s5).1 = 0 ∧
    Spec.SlicedDiff.outcome s6 = .complete 1 := by decide
def grants : List Usize := [2#usize, 2#usize, 1#usize, 1#usize, 1#usize, 7#usize]
theorem rust_observes : sliced.start source target table out ⦃ r _ =>
    ∃ s, r = .Ok s ∧ observeSliced grants s ⦃ o => o = (7, .complete 1, some ([⟨.insert, 3⟩])) ⦄ ⦄ := by
  apply spec_mono (sliced_start_observe source target table out grants (by decide))
  rintro ⟨r, back⟩ ⟨s, hr, hs⟩
  refine ⟨s, hr, ?_⟩
  apply spec_mono hs
  intro o ho
  rw [ho]
  decide
end VerifiedDiff.SlicedFixtures.insert_coalesce

namespace VerifiedDiff.SlicedFixtures.delete_coalesce
def source : Slice U8 := Slice.from [97#u8, 98#u8, 99#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 4 999#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 1 ⟨.Insert, 777#usize⟩) (by scalar_tac)
def s0 := Spec.SlicedDiff.initial source.val target.val
def s1 := (Spec.SlicedDiff.advance 1 3 s0).2
theorem report0 : (Spec.SlicedDiff.advance 1 3 s0).1 = 3 ∧
    Spec.SlicedDiff.outcome s1 = .yielded := by decide
def s2 := (Spec.SlicedDiff.advance 1 4 s1).2
theorem report1 : (Spec.SlicedDiff.advance 1 4 s1).1 = 4 ∧
    Spec.SlicedDiff.outcome s2 = .complete 1 := by decide
def s3 := (Spec.SlicedDiff.advance 1 7 s2).2
theorem report2 : (Spec.SlicedDiff.advance 1 7 s2).1 = 0 ∧
    Spec.SlicedDiff.outcome s3 = .complete 1 := by decide
def grants : List Usize := [3#usize, 4#usize, 7#usize]
theorem rust_observes : sliced.start source target table out ⦃ r _ =>
    ∃ s, r = .Ok s ∧ observeSliced grants s ⦃ o => o = (7, .complete 1, some ([⟨.delete, 3⟩])) ⦄ ⦄ := by
  apply spec_mono (sliced_start_observe source target table out grants (by decide))
  rintro ⟨r, back⟩ ⟨s, hr, hs⟩
  refine ⟨s, hr, ?_⟩
  apply spec_mono hs
  intro o ho
  rw [ho]
  decide
end VerifiedDiff.SlicedFixtures.delete_coalesce

namespace VerifiedDiff.SlicedFixtures.keep_insert
def source : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [97#u8, 97#u8, 97#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 8 999#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 2 ⟨.Insert, 777#usize⟩) (by scalar_tac)
def s0 := Spec.SlicedDiff.initial source.val target.val
def s1 := (Spec.SlicedDiff.advance 2 8 s0).2
theorem report0 : (Spec.SlicedDiff.advance 2 8 s0).1 = 8 ∧
    Spec.SlicedDiff.outcome s1 = .yielded := by decide
def s2 := (Spec.SlicedDiff.advance 2 1 s1).2
theorem report1 : (Spec.SlicedDiff.advance 2 1 s1).1 = 1 ∧
    Spec.SlicedDiff.outcome s2 = .yielded := by decide
def s3 := (Spec.SlicedDiff.advance 2 1 s2).2
theorem report2 : (Spec.SlicedDiff.advance 2 1 s2).1 = 1 ∧
    Spec.SlicedDiff.outcome s3 = .yielded := by decide
def s4 := (Spec.SlicedDiff.advance 2 1 s3).2
theorem report3 : (Spec.SlicedDiff.advance 2 1 s3).1 = 1 ∧
    Spec.SlicedDiff.outcome s4 = .complete 2 := by decide
def grants : List Usize := [8#usize, 1#usize, 1#usize, 1#usize]
theorem rust_observes : sliced.start source target table out ⦃ r _ =>
    ∃ s, r = .Ok s ∧ observeSliced grants s ⦃ o => o = (11, .complete 2, some ([⟨.keep, 1⟩, ⟨.insert, 2⟩])) ⦄ ⦄ := by
  apply spec_mono (sliced_start_observe source target table out grants (by decide))
  rintro ⟨r, back⟩ ⟨s, hr, hs⟩
  refine ⟨s, hr, ?_⟩
  apply spec_mono hs
  intro o ho
  rw [ho]
  decide
end VerifiedDiff.SlicedFixtures.keep_insert

namespace VerifiedDiff.SlicedFixtures.partial_trace
def source : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [98#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 4 999#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 2 ⟨.Insert, 777#usize⟩) (by scalar_tac)
def s0 := Spec.SlicedDiff.initial source.val target.val
def s1 := (Spec.SlicedDiff.advance 2 5 s0).2
theorem report0 : (Spec.SlicedDiff.advance 2 5 s0).1 = 5 ∧
    Spec.SlicedDiff.outcome s1 = .yielded := by decide
def s2 := (Spec.SlicedDiff.advance 2 0 s1).2
theorem report1 : (Spec.SlicedDiff.advance 2 0 s1).1 = 0 ∧
    Spec.SlicedDiff.outcome s2 = .yielded := by decide
def grants : List Usize := [5#usize, 0#usize]
theorem rust_observes : sliced.start source target table out ⦃ r _ =>
    ∃ s, r = .Ok s ∧ observeSliced grants s ⦃ o => o = (5, .yielded, none) ⦄ ⦄ := by
  apply spec_mono (sliced_start_observe source target table out grants (by decide))
  rintro ⟨r, back⟩ ⟨s, hr, hs⟩
  refine ⟨s, hr, ?_⟩
  apply spec_mono hs
  intro o ho
  rw [ho]
  decide
end VerifiedDiff.SlicedFixtures.partial_trace

namespace VerifiedDiff.SlicedFixtures.partial_table
def source : Slice U8 := Slice.from [97#u8, 98#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [98#u8, 98#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 12 999#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 4 ⟨.Insert, 777#usize⟩) (by scalar_tac)
def s0 := Spec.SlicedDiff.initial source.val target.val
def s1 := (Spec.SlicedDiff.advance 4 1 s0).2
theorem report0 : (Spec.SlicedDiff.advance 4 1 s0).1 = 1 ∧
    Spec.SlicedDiff.outcome s1 = .yielded := by decide
def s2 := (Spec.SlicedDiff.advance 4 0 s1).2
theorem report1 : (Spec.SlicedDiff.advance 4 0 s1).1 = 0 ∧
    Spec.SlicedDiff.outcome s2 = .yielded := by decide
def s3 := (Spec.SlicedDiff.advance 4 3 s2).2
theorem report2 : (Spec.SlicedDiff.advance 4 3 s2).1 = 3 ∧
    Spec.SlicedDiff.outcome s3 = .yielded := by decide
def grants : List Usize := [1#usize, 0#usize, 3#usize]
theorem rust_observes : sliced.start source target table out ⦃ r _ =>
    ∃ s, r = .Ok s ∧ observeSliced grants s ⦃ o => o = (4, .yielded, none) ⦄ ⦄ := by
  apply spec_mono (sliced_start_observe source target table out grants (by decide))
  rintro ⟨r, back⟩ ⟨s, hr, hs⟩
  refine ⟨s, hr, ?_⟩
  apply spec_mono hs
  intro o ho
  rw [ho]
  decide
end VerifiedDiff.SlicedFixtures.partial_table

namespace VerifiedDiff.SlicedFixtures.spare_buffers
def source : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 7 999#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 4 ⟨.Insert, 777#usize⟩) (by scalar_tac)
def s0 := Spec.SlicedDiff.initial source.val target.val
def s1 := (Spec.SlicedDiff.advance 4 6 s0).2
theorem report0 : (Spec.SlicedDiff.advance 4 6 s0).1 = 5 ∧
    Spec.SlicedDiff.outcome s1 = .complete 1 := by decide
def grants : List Usize := [6#usize]
theorem rust_observes : sliced.start source target table out ⦃ r _ =>
    ∃ s, r = .Ok s ∧ observeSliced grants s ⦃ o => o = (5, .complete 1, some ([⟨.keep, 1⟩])) ⦄ ⦄ := by
  apply spec_mono (sliced_start_observe source target table out grants (by decide))
  rintro ⟨r, back⟩ ⟨s, hr, hs⟩
  refine ⟨s, hr, ?_⟩
  apply spec_mono hs
  intro o ho
  rw [ho]
  decide
end VerifiedDiff.SlicedFixtures.spare_buffers

namespace VerifiedDiff.SlicedFixtures.short_table
def source : Slice U8 := Slice.from [97#u8, 98#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [98#u8, 98#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 8 999#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 4 ⟨.Insert, 777#usize⟩) (by scalar_tac)
theorem rust_rejects : sliced.start source target table out ⦃ r back =>
    r = .Err .Workspace ∧ ∀ t, back t = (table, out) ⦄ :=
  sliced_start_rejects source target table out (by decide)
end VerifiedDiff.SlicedFixtures.short_table

namespace VerifiedDiff.SlicedFixtures.empty_short_table
def source : Slice U8 := Slice.from [] (by scalar_tac)
def target : Slice U8 := Slice.from [] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 0 999#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 0 ⟨.Insert, 777#usize⟩) (by scalar_tac)
theorem rust_rejects : sliced.start source target table out ⦃ r back =>
    r = .Err .Workspace ∧ ∀ t, back t = (table, out) ⦄ :=
  sliced_start_rejects source target table out (by decide)
end VerifiedDiff.SlicedFixtures.empty_short_table
