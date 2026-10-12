-- Generated from conformance/diff.tsv by tools/fixtures.py.
import VerifiedDiff.Public

open Aeneas Aeneas.Std Result WP VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust
open VerifiedDiff VerifiedDiff.Refinement

namespace VerifiedDiff.DiffPublicFixtures.empty
def source : Slice U8 := Slice.from [] (by scalar_tac)
def target : Slice U8 := Slice.from [] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 1 0#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 0 ⟨.Keep, 0#usize⟩) (by scalar_tac)
theorem script : Spec.diff source.val target.val = [] := by decide
theorem success : dp.diff source target table out ⦃ r _ out' => ∃ k : Usize, r = .Ok k ∧
    (out'.val.take k.val).map absSpan = [] ∧
    out'.val.drop k.val = out.val.drop k.val ⦄ := by
  rw [← script]
  exact diff_success source target table out (by decide) (by rw [script]; decide)
end VerifiedDiff.DiffPublicFixtures.empty

namespace VerifiedDiff.DiffPublicFixtures.identity
def source : Slice U8 := Slice.from [65#u8, 66#u8, 67#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [65#u8, 66#u8, 67#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 16 0#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 1 ⟨.Keep, 0#usize⟩) (by scalar_tac)
theorem script : Spec.diff source.val target.val = [⟨.keep, 3⟩] := by decide
theorem success : dp.diff source target table out ⦃ r _ out' => ∃ k : Usize, r = .Ok k ∧
    (out'.val.take k.val).map absSpan = [⟨.keep, 3⟩] ∧
    out'.val.drop k.val = out.val.drop k.val ⦄ := by
  rw [← script]
  exact diff_success source target table out (by decide) (by rw [script]; decide)
end VerifiedDiff.DiffPublicFixtures.identity

namespace VerifiedDiff.DiffPublicFixtures.insert_only
def source : Slice U8 := Slice.from [] (by scalar_tac)
def target : Slice U8 := Slice.from [65#u8, 66#u8, 67#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 4 0#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 1 ⟨.Keep, 0#usize⟩) (by scalar_tac)
theorem script : Spec.diff source.val target.val = [⟨.insert, 3⟩] := by decide
theorem success : dp.diff source target table out ⦃ r _ out' => ∃ k : Usize, r = .Ok k ∧
    (out'.val.take k.val).map absSpan = [⟨.insert, 3⟩] ∧
    out'.val.drop k.val = out.val.drop k.val ⦄ := by
  rw [← script]
  exact diff_success source target table out (by decide) (by rw [script]; decide)
end VerifiedDiff.DiffPublicFixtures.insert_only

namespace VerifiedDiff.DiffPublicFixtures.delete_only
def source : Slice U8 := Slice.from [65#u8, 66#u8, 67#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 4 0#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 1 ⟨.Keep, 0#usize⟩) (by scalar_tac)
theorem script : Spec.diff source.val target.val = [⟨.delete, 3⟩] := by decide
theorem success : dp.diff source target table out ⦃ r _ out' => ∃ k : Usize, r = .Ok k ∧
    (out'.val.take k.val).map absSpan = [⟨.delete, 3⟩] ∧
    out'.val.drop k.val = out.val.drop k.val ⦄ := by
  rw [← script]
  exact diff_success source target table out (by decide) (by rw [script]; decide)
end VerifiedDiff.DiffPublicFixtures.delete_only

namespace VerifiedDiff.DiffPublicFixtures.axc
def source : Slice U8 := Slice.from [65#u8, 66#u8, 67#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [65#u8, 88#u8, 67#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 16 0#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 4 ⟨.Keep, 0#usize⟩) (by scalar_tac)
theorem script : Spec.diff source.val target.val = [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] := by decide
theorem success : dp.diff source target table out ⦃ r _ out' => ∃ k : Usize, r = .Ok k ∧
    (out'.val.take k.val).map absSpan = [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] ∧
    out'.val.drop k.val = out.val.drop k.val ⦄ := by
  rw [← script]
  exact diff_success source target table out (by decide) (by rw [script]; decide)
end VerifiedDiff.DiffPublicFixtures.axc

namespace VerifiedDiff.DiffPublicFixtures.ab_bb
def source : Slice U8 := Slice.from [97#u8, 98#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [98#u8, 98#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 9 0#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 3 ⟨.Keep, 0#usize⟩) (by scalar_tac)
theorem script : Spec.diff source.val target.val = [⟨.delete, 1⟩, ⟨.keep, 1⟩, ⟨.insert, 1⟩] := by decide
theorem success : dp.diff source target table out ⦃ r _ out' => ∃ k : Usize, r = .Ok k ∧
    (out'.val.take k.val).map absSpan = [⟨.delete, 1⟩, ⟨.keep, 1⟩, ⟨.insert, 1⟩] ∧
    out'.val.drop k.val = out.val.drop k.val ⦄ := by
  rw [← script]
  exact diff_success source target table out (by decide) (by rw [script]; decide)
end VerifiedDiff.DiffPublicFixtures.ab_bb

namespace VerifiedDiff.DiffPublicFixtures.replace_all
def source : Slice U8 := Slice.from [65#u8, 66#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [88#u8, 89#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 9 0#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 2 ⟨.Keep, 0#usize⟩) (by scalar_tac)
theorem script : Spec.diff source.val target.val = [⟨.delete, 2⟩, ⟨.insert, 2⟩] := by decide
theorem success : dp.diff source target table out ⦃ r _ out' => ∃ k : Usize, r = .Ok k ∧
    (out'.val.take k.val).map absSpan = [⟨.delete, 2⟩, ⟨.insert, 2⟩] ∧
    out'.val.drop k.val = out.val.drop k.val ⦄ := by
  rw [← script]
  exact diff_success source target table out (by decide) (by rw [script]; decide)
end VerifiedDiff.DiffPublicFixtures.replace_all

namespace VerifiedDiff.DiffPublicFixtures.trim_suffix
def source : Slice U8 := Slice.from [97#u8, 98#u8, 99#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [97#u8, 98#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 12 0#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 2 ⟨.Keep, 0#usize⟩) (by scalar_tac)
theorem script : Spec.diff source.val target.val = [⟨.keep, 2⟩, ⟨.delete, 1⟩] := by decide
theorem success : dp.diff source target table out ⦃ r _ out' => ∃ k : Usize, r = .Ok k ∧
    (out'.val.take k.val).map absSpan = [⟨.keep, 2⟩, ⟨.delete, 1⟩] ∧
    out'.val.drop k.val = out.val.drop k.val ⦄ := by
  rw [← script]
  exact diff_success source target table out (by decide) (by rw [script]; decide)
end VerifiedDiff.DiffPublicFixtures.trim_suffix

namespace VerifiedDiff.DiffPublicFixtures.extend_suffix
def source : Slice U8 := Slice.from [97#u8, 98#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [97#u8, 98#u8, 99#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 12 0#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 2 ⟨.Keep, 0#usize⟩) (by scalar_tac)
theorem script : Spec.diff source.val target.val = [⟨.keep, 2⟩, ⟨.insert, 1⟩] := by decide
theorem success : dp.diff source target table out ⦃ r _ out' => ∃ k : Usize, r = .Ok k ∧
    (out'.val.take k.val).map absSpan = [⟨.keep, 2⟩, ⟨.insert, 1⟩] ∧
    out'.val.drop k.val = out.val.drop k.val ⦄ := by
  rw [← script]
  exact diff_success source target table out (by decide) (by rw [script]; decide)
end VerifiedDiff.DiffPublicFixtures.extend_suffix

namespace VerifiedDiff.DiffPublicFixtures.trim_prefix
def source : Slice U8 := Slice.from [97#u8, 98#u8, 99#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [98#u8, 99#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 12 0#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 2 ⟨.Keep, 0#usize⟩) (by scalar_tac)
theorem script : Spec.diff source.val target.val = [⟨.delete, 1⟩, ⟨.keep, 2⟩] := by decide
theorem success : dp.diff source target table out ⦃ r _ out' => ∃ k : Usize, r = .Ok k ∧
    (out'.val.take k.val).map absSpan = [⟨.delete, 1⟩, ⟨.keep, 2⟩] ∧
    out'.val.drop k.val = out.val.drop k.val ⦄ := by
  rw [← script]
  exact diff_success source target table out (by decide) (by rw [script]; decide)
end VerifiedDiff.DiffPublicFixtures.trim_prefix

namespace VerifiedDiff.DiffPublicFixtures.extend_prefix
def source : Slice U8 := Slice.from [98#u8, 99#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [97#u8, 98#u8, 99#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 12 0#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 2 ⟨.Keep, 0#usize⟩) (by scalar_tac)
theorem script : Spec.diff source.val target.val = [⟨.insert, 1⟩, ⟨.keep, 2⟩] := by decide
theorem success : dp.diff source target table out ⦃ r _ out' => ∃ k : Usize, r = .Ok k ∧
    (out'.val.take k.val).map absSpan = [⟨.insert, 1⟩, ⟨.keep, 2⟩] ∧
    out'.val.drop k.val = out.val.drop k.val ⦄ := by
  rw [← script]
  exact diff_success source target table out (by decide) (by rw [script]; decide)
end VerifiedDiff.DiffPublicFixtures.extend_prefix

namespace VerifiedDiff.DiffPublicFixtures.swap
def source : Slice U8 := Slice.from [97#u8, 98#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [98#u8, 97#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 9 0#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 3 ⟨.Keep, 0#usize⟩) (by scalar_tac)
theorem script : Spec.diff source.val target.val = [⟨.delete, 1⟩, ⟨.keep, 1⟩, ⟨.insert, 1⟩] := by decide
theorem success : dp.diff source target table out ⦃ r _ out' => ∃ k : Usize, r = .Ok k ∧
    (out'.val.take k.val).map absSpan = [⟨.delete, 1⟩, ⟨.keep, 1⟩, ⟨.insert, 1⟩] ∧
    out'.val.drop k.val = out.val.drop k.val ⦄ := by
  rw [← script]
  exact diff_success source target table out (by decide) (by rw [script]; decide)
end VerifiedDiff.DiffPublicFixtures.swap

namespace VerifiedDiff.DiffPublicFixtures.repeated_shrink
def source : Slice U8 := Slice.from [97#u8, 97#u8, 97#u8, 97#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [97#u8, 97#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 15 0#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 2 ⟨.Keep, 0#usize⟩) (by scalar_tac)
theorem script : Spec.diff source.val target.val = [⟨.keep, 2⟩, ⟨.delete, 2⟩] := by decide
theorem success : dp.diff source target table out ⦃ r _ out' => ∃ k : Usize, r = .Ok k ∧
    (out'.val.take k.val).map absSpan = [⟨.keep, 2⟩, ⟨.delete, 2⟩] ∧
    out'.val.drop k.val = out.val.drop k.val ⦄ := by
  rw [← script]
  exact diff_success source target table out (by decide) (by rw [script]; decide)
end VerifiedDiff.DiffPublicFixtures.repeated_shrink

namespace VerifiedDiff.DiffPublicFixtures.repeated_grow
def source : Slice U8 := Slice.from [97#u8, 97#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [97#u8, 97#u8, 97#u8, 97#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 15 0#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 2 ⟨.Keep, 0#usize⟩) (by scalar_tac)
theorem script : Spec.diff source.val target.val = [⟨.keep, 2⟩, ⟨.insert, 2⟩] := by decide
theorem success : dp.diff source target table out ⦃ r _ out' => ∃ k : Usize, r = .Ok k ∧
    (out'.val.take k.val).map absSpan = [⟨.keep, 2⟩, ⟨.insert, 2⟩] ∧
    out'.val.drop k.val = out.val.drop k.val ⦄ := by
  rw [← script]
  exact diff_success source target table out (by decide) (by rw [script]; decide)
end VerifiedDiff.DiffPublicFixtures.repeated_grow

namespace VerifiedDiff.DiffPublicFixtures.binary
def source : Slice U8 := Slice.from [0#u8, 1#u8, 0#u8, 1#u8, 1#u8, 0#u8, 1#u8, 0#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [1#u8, 0#u8, 0#u8, 1#u8, 0#u8, 1#u8, 1#u8, 1#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 81 0#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 7 ⟨.Keep, 0#usize⟩) (by scalar_tac)
theorem script : Spec.diff source.val target.val = [⟨.insert, 1⟩, ⟨.keep, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 4⟩, ⟨.delete, 1⟩, ⟨.keep, 1⟩, ⟨.delete, 1⟩] := by decide
theorem success : dp.diff source target table out ⦃ r _ out' => ∃ k : Usize, r = .Ok k ∧
    (out'.val.take k.val).map absSpan = [⟨.insert, 1⟩, ⟨.keep, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 4⟩, ⟨.delete, 1⟩, ⟨.keep, 1⟩, ⟨.delete, 1⟩] ∧
    out'.val.drop k.val = out.val.drop k.val ⦄ := by
  rw [← script]
  exact diff_success source target table out (by decide) (by rw [script]; decide)
end VerifiedDiff.DiffPublicFixtures.binary

namespace VerifiedDiff.DiffPublicFixtures.zero_bytes
def source : Slice U8 := Slice.from [0#u8, 255#u8, 0#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [255#u8, 0#u8, 255#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 16 0#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 3 ⟨.Keep, 0#usize⟩) (by scalar_tac)
theorem script : Spec.diff source.val target.val = [⟨.delete, 1⟩, ⟨.keep, 2⟩, ⟨.insert, 1⟩] := by decide
theorem success : dp.diff source target table out ⦃ r _ out' => ∃ k : Usize, r = .Ok k ∧
    (out'.val.take k.val).map absSpan = [⟨.delete, 1⟩, ⟨.keep, 2⟩, ⟨.insert, 1⟩] ∧
    out'.val.drop k.val = out.val.drop k.val ⦄ := by
  rw [← script]
  exact diff_success source target table out (by decide) (by rw [script]; decide)
end VerifiedDiff.DiffPublicFixtures.zero_bytes

namespace VerifiedDiff.DiffPublicFixtures.kitten
def source : Slice U8 := Slice.from [107#u8, 105#u8, 116#u8, 116#u8, 101#u8, 110#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [115#u8, 105#u8, 116#u8, 116#u8, 105#u8, 110#u8, 103#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 56 0#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 7 ⟨.Keep, 0#usize⟩) (by scalar_tac)
theorem script : Spec.diff source.val target.val = [⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 3⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩, ⟨.insert, 1⟩] := by decide
theorem success : dp.diff source target table out ⦃ r _ out' => ∃ k : Usize, r = .Ok k ∧
    (out'.val.take k.val).map absSpan = [⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 3⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩, ⟨.insert, 1⟩] ∧
    out'.val.drop k.val = out.val.drop k.val ⦄ := by
  rw [← script]
  exact diff_success source target table out (by decide) (by rw [script]; decide)
end VerifiedDiff.DiffPublicFixtures.kitten

namespace VerifiedDiff.DiffPublicFixtures.shifted_block
def source : Slice U8 := Slice.from [97#u8, 98#u8, 99#u8, 120#u8, 121#u8, 122#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [120#u8, 121#u8, 122#u8, 97#u8, 98#u8, 99#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 49 0#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 3 ⟨.Keep, 0#usize⟩) (by scalar_tac)
theorem script : Spec.diff source.val target.val = [⟨.delete, 3⟩, ⟨.keep, 3⟩, ⟨.insert, 3⟩] := by decide
theorem success : dp.diff source target table out ⦃ r _ out' => ∃ k : Usize, r = .Ok k ∧
    (out'.val.take k.val).map absSpan = [⟨.delete, 3⟩, ⟨.keep, 3⟩, ⟨.insert, 3⟩] ∧
    out'.val.drop k.val = out.val.drop k.val ⦄ := by
  rw [← script]
  exact diff_success source target table out (by decide) (by rw [script]; decide)
end VerifiedDiff.DiffPublicFixtures.shifted_block

namespace VerifiedDiff.DiffPublicFixtures.alternating
def source : Slice U8 := Slice.from [97#u8, 98#u8, 97#u8, 98#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [98#u8, 97#u8, 98#u8, 97#u8] (by scalar_tac)
def table : Slice Usize := Slice.from (List.replicate 25 0#usize) (by scalar_tac)
def out : Slice vdiff_contracts.span.Span := Slice.from (List.replicate 3 ⟨.Keep, 0#usize⟩) (by scalar_tac)
theorem script : Spec.diff source.val target.val = [⟨.delete, 1⟩, ⟨.keep, 3⟩, ⟨.insert, 1⟩] := by decide
theorem success : dp.diff source target table out ⦃ r _ out' => ∃ k : Usize, r = .Ok k ∧
    (out'.val.take k.val).map absSpan = [⟨.delete, 1⟩, ⟨.keep, 3⟩, ⟨.insert, 1⟩] ∧
    out'.val.drop k.val = out.val.drop k.val ⦄ := by
  rw [← script]
  exact diff_success source target table out (by decide) (by rw [script]; decide)
end VerifiedDiff.DiffPublicFixtures.alternating
