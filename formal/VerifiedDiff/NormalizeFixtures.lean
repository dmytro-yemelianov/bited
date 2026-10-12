-- Generated from conformance/normalize.tsv by tools/fixtures.py.
import VerifiedDiff.Public

open Aeneas Aeneas.Std Result WP VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust
open VerifiedDiff VerifiedDiff.Refinement

namespace VerifiedDiff.NormalizeFixtures

theorem empty_outcome : Spec.normalizeBounded 18446744073709551615 [] = .ok [] := by decide
theorem empty_canonical : Spec.normalize [] = some [] := by decide

theorem single_outcome : Spec.normalizeBounded 18446744073709551615 [⟨.keep, 3⟩] = .ok [⟨.keep, 3⟩] := by decide
theorem single_canonical : Spec.normalize [⟨.keep, 3⟩] = some [⟨.keep, 3⟩] := by decide

theorem keep_run_outcome : Spec.normalizeBounded 18446744073709551615 [⟨.keep, 1⟩, ⟨.keep, 2⟩, ⟨.keep, 3⟩] = .ok [⟨.keep, 6⟩] := by decide
theorem keep_run_canonical : Spec.normalize [⟨.keep, 1⟩, ⟨.keep, 2⟩, ⟨.keep, 3⟩] = some [⟨.keep, 6⟩] := by decide

theorem mixed_outcome : Spec.normalizeBounded 18446744073709551615 [⟨.keep, 1⟩, ⟨.keep, 2⟩, ⟨.delete, 1⟩, ⟨.insert, 2⟩, ⟨.insert, 1⟩, ⟨.keep, 4⟩] = .ok [⟨.keep, 3⟩, ⟨.delete, 1⟩, ⟨.insert, 3⟩, ⟨.keep, 4⟩] := by decide
theorem mixed_canonical : Spec.normalize [⟨.keep, 1⟩, ⟨.keep, 2⟩, ⟨.delete, 1⟩, ⟨.insert, 2⟩, ⟨.insert, 1⟩, ⟨.keep, 4⟩] = some [⟨.keep, 3⟩, ⟨.delete, 1⟩, ⟨.insert, 3⟩, ⟨.keep, 4⟩] := by decide

theorem already_canonical_outcome : Spec.normalizeBounded 18446744073709551615 [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] = .ok [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] := by decide
theorem already_canonical_canonical : Spec.normalize [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] = some [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] := by decide

theorem alternating_outcome : Spec.normalizeBounded 18446744073709551615 [⟨.insert, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.delete, 1⟩] = .ok [⟨.insert, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.delete, 1⟩] := by decide
theorem alternating_canonical : Spec.normalize [⟨.insert, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.delete, 1⟩] = some [⟨.insert, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.delete, 1⟩] := by decide

theorem replacement_runs_outcome : Spec.normalizeBounded 18446744073709551615 [⟨.delete, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.insert, 1⟩] = .ok [⟨.delete, 2⟩, ⟨.insert, 2⟩] := by decide
theorem replacement_runs_canonical : Spec.normalize [⟨.delete, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.insert, 1⟩] = some [⟨.delete, 2⟩, ⟨.insert, 2⟩] := by decide

theorem max_fits_outcome : Spec.normalizeBounded 18446744073709551615 [⟨.keep, 18446744073709551615⟩] = .ok [⟨.keep, 18446744073709551615⟩] := by decide
theorem max_fits_canonical : Spec.normalize [⟨.keep, 18446744073709551615⟩] = some [⟨.keep, 18446744073709551615⟩] := by decide

theorem max_merged_outcome : Spec.normalizeBounded 18446744073709551615 [⟨.keep, 18446744073709551614⟩, ⟨.keep, 1⟩] = .ok [⟨.keep, 18446744073709551615⟩] := by decide
theorem max_merged_canonical : Spec.normalize [⟨.keep, 18446744073709551614⟩, ⟨.keep, 1⟩] = some [⟨.keep, 18446744073709551615⟩] := by decide

theorem zero_first_outcome : Spec.normalizeBounded 18446744073709551615 [⟨.keep, 0⟩, ⟨.keep, 1⟩] = .error .zeroLength := by decide

theorem zero_last_outcome : Spec.normalizeBounded 18446744073709551615 [⟨.keep, 1⟩, ⟨.delete, 0⟩] = .error .zeroLength := by decide

theorem zero_only_outcome : Spec.normalizeBounded 18446744073709551615 [⟨.insert, 0⟩] = .error .zeroLength := by decide

theorem overflow_outcome : Spec.normalizeBounded 18446744073709551615 [⟨.keep, 18446744073709551615⟩, ⟨.keep, 1⟩] = .error .lengthOverflow := by decide

theorem overflow_found_first_outcome : Spec.normalizeBounded 18446744073709551615 [⟨.keep, 0⟩, ⟨.keep, 18446744073709551615⟩, ⟨.keep, 1⟩] = .error .lengthOverflow := by decide

theorem zero_found_first_outcome : Spec.normalizeBounded 18446744073709551615 [⟨.keep, 18446744073709551615⟩, ⟨.keep, 1⟩, ⟨.delete, 0⟩] = .error .zeroLength := by decide

end VerifiedDiff.NormalizeFixtures

namespace VerifiedDiff.NormalizeFixtures.empty
def spans : Slice vdiff_contracts.span.Span := Slice.from [] (by scalar_tac)
theorem success : normalize.normalize spans
    ⦃ result buffer => ∃ start : Usize, result = .Ok start ∧
      start.val + 0 = spans.length ∧
      (buffer.val.drop start.val).map absSpan = [] ∧
      buffer.val.take start.val = spans.val.take start.val ⦄ :=
  normalize_success spans []
    (by simp [spans, Spec.normalize])
    (by simp)
end VerifiedDiff.NormalizeFixtures.empty

namespace VerifiedDiff.NormalizeFixtures.single
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Keep, 3#usize⟩] (by scalar_tac)
theorem success : normalize.normalize spans
    ⦃ result buffer => ∃ start : Usize, result = .Ok start ∧
      start.val + 1 = spans.length ∧
      (buffer.val.drop start.val).map absSpan = [⟨.keep, 3⟩] ∧
      buffer.val.take start.val = spans.val.take start.val ⦄ :=
  normalize_success spans [⟨.keep, 3⟩]
    (by simp [spans, Spec.normalize, absSpan, absKind, Spec.cons])
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl
        all_goals (simp; scalar_tac))
end VerifiedDiff.NormalizeFixtures.single

namespace VerifiedDiff.NormalizeFixtures.keep_run
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Keep, 1#usize⟩, ⟨.Keep, 2#usize⟩, ⟨.Keep, 3#usize⟩] (by scalar_tac)
theorem success : normalize.normalize spans
    ⦃ result buffer => ∃ start : Usize, result = .Ok start ∧
      start.val + 1 = spans.length ∧
      (buffer.val.drop start.val).map absSpan = [⟨.keep, 6⟩] ∧
      buffer.val.take start.val = spans.val.take start.val ⦄ :=
  normalize_success spans [⟨.keep, 6⟩]
    (by simp [spans, Spec.normalize, absSpan, absKind, Spec.cons])
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl
        all_goals (simp; scalar_tac))
end VerifiedDiff.NormalizeFixtures.keep_run

namespace VerifiedDiff.NormalizeFixtures.mixed
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Keep, 1#usize⟩, ⟨.Keep, 2#usize⟩, ⟨.Delete, 1#usize⟩, ⟨.Insert, 2#usize⟩, ⟨.Insert, 1#usize⟩, ⟨.Keep, 4#usize⟩] (by scalar_tac)
theorem success : normalize.normalize spans
    ⦃ result buffer => ∃ start : Usize, result = .Ok start ∧
      start.val + 4 = spans.length ∧
      (buffer.val.drop start.val).map absSpan = [⟨.keep, 3⟩, ⟨.delete, 1⟩, ⟨.insert, 3⟩, ⟨.keep, 4⟩] ∧
      buffer.val.take start.val = spans.val.take start.val ⦄ :=
  normalize_success spans [⟨.keep, 3⟩, ⟨.delete, 1⟩, ⟨.insert, 3⟩, ⟨.keep, 4⟩]
    (by simp [spans, Spec.normalize, absSpan, absKind, Spec.cons])
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl
        all_goals (simp; scalar_tac))
end VerifiedDiff.NormalizeFixtures.mixed

namespace VerifiedDiff.NormalizeFixtures.already_canonical
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Keep, 1#usize⟩, ⟨.Delete, 1#usize⟩, ⟨.Insert, 1#usize⟩, ⟨.Keep, 1#usize⟩] (by scalar_tac)
theorem success : normalize.normalize spans
    ⦃ result buffer => ∃ start : Usize, result = .Ok start ∧
      start.val + 4 = spans.length ∧
      (buffer.val.drop start.val).map absSpan = [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] ∧
      buffer.val.take start.val = spans.val.take start.val ⦄ :=
  normalize_success spans [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩]
    (by simp [spans, Spec.normalize, absSpan, absKind, Spec.cons])
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl
        all_goals (simp; scalar_tac))
end VerifiedDiff.NormalizeFixtures.already_canonical

namespace VerifiedDiff.NormalizeFixtures.alternating
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Insert, 1#usize⟩, ⟨.Delete, 1#usize⟩, ⟨.Insert, 1#usize⟩, ⟨.Delete, 1#usize⟩] (by scalar_tac)
theorem success : normalize.normalize spans
    ⦃ result buffer => ∃ start : Usize, result = .Ok start ∧
      start.val + 4 = spans.length ∧
      (buffer.val.drop start.val).map absSpan = [⟨.insert, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.delete, 1⟩] ∧
      buffer.val.take start.val = spans.val.take start.val ⦄ :=
  normalize_success spans [⟨.insert, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.delete, 1⟩]
    (by simp [spans, Spec.normalize, absSpan, absKind, Spec.cons])
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl
        all_goals (simp; scalar_tac))
end VerifiedDiff.NormalizeFixtures.alternating

namespace VerifiedDiff.NormalizeFixtures.replacement_runs
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Delete, 1#usize⟩, ⟨.Delete, 1#usize⟩, ⟨.Insert, 1#usize⟩, ⟨.Insert, 1#usize⟩] (by scalar_tac)
theorem success : normalize.normalize spans
    ⦃ result buffer => ∃ start : Usize, result = .Ok start ∧
      start.val + 2 = spans.length ∧
      (buffer.val.drop start.val).map absSpan = [⟨.delete, 2⟩, ⟨.insert, 2⟩] ∧
      buffer.val.take start.val = spans.val.take start.val ⦄ :=
  normalize_success spans [⟨.delete, 2⟩, ⟨.insert, 2⟩]
    (by simp [spans, Spec.normalize, absSpan, absKind, Spec.cons])
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        all_goals (simp; scalar_tac))
end VerifiedDiff.NormalizeFixtures.replacement_runs
