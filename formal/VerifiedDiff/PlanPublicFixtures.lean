-- Generated from conformance/plan.tsv by tools/fixtures.py.
import VerifiedDiff.Public

open Aeneas Aeneas.Std Result WP VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust
open VerifiedDiff VerifiedDiff.Refinement

namespace VerifiedDiff.PlanPublicFixtures.empty
def source : Slice U8 := Slice.from [] (by scalar_tac)
def target : Slice U8 := Slice.from [] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [] (by scalar_tac)
theorem success : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    r = .Ok ⟨source, target, spans, .DpDeleteFirstV1⟩ ⦄ :=
  validate_plan_success source target spans .DpDeleteFirstV1
    ((Spec.Plan.check_ok_iff _ _ _).mp (by decide))
end VerifiedDiff.PlanPublicFixtures.empty

namespace VerifiedDiff.PlanPublicFixtures.identity
def source : Slice U8 := Slice.from [0#u8, 1#u8, 255#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [0#u8, 1#u8, 255#u8] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Keep, 3#usize⟩] (by scalar_tac)
theorem success : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    r = .Ok ⟨source, target, spans, .DpDeleteFirstV1⟩ ⦄ :=
  validate_plan_success source target spans .DpDeleteFirstV1
    ((Spec.Plan.check_ok_iff _ _ _).mp (by decide))
end VerifiedDiff.PlanPublicFixtures.identity

namespace VerifiedDiff.PlanPublicFixtures.insert_only
def source : Slice U8 := Slice.from [] (by scalar_tac)
def target : Slice U8 := Slice.from [0#u8, 255#u8] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Insert, 2#usize⟩] (by scalar_tac)
theorem success : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    r = .Ok ⟨source, target, spans, .DpDeleteFirstV1⟩ ⦄ :=
  validate_plan_success source target spans .DpDeleteFirstV1
    ((Spec.Plan.check_ok_iff _ _ _).mp (by decide))
end VerifiedDiff.PlanPublicFixtures.insert_only

namespace VerifiedDiff.PlanPublicFixtures.delete_only
def source : Slice U8 := Slice.from [1#u8, 2#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Delete, 2#usize⟩] (by scalar_tac)
theorem success : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    r = .Ok ⟨source, target, spans, .DpDeleteFirstV1⟩ ⦄ :=
  validate_plan_success source target spans .DpDeleteFirstV1
    ((Spec.Plan.check_ok_iff _ _ _).mp (by decide))
end VerifiedDiff.PlanPublicFixtures.delete_only

namespace VerifiedDiff.PlanPublicFixtures.abc_axc
def source : Slice U8 := Slice.from [65#u8, 66#u8, 67#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [65#u8, 88#u8, 67#u8] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Keep, 1#usize⟩, ⟨.Delete, 1#usize⟩, ⟨.Insert, 1#usize⟩, ⟨.Keep, 1#usize⟩] (by scalar_tac)
theorem success : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    r = .Ok ⟨source, target, spans, .DpDeleteFirstV1⟩ ⦄ :=
  validate_plan_success source target spans .DpDeleteFirstV1
    ((Spec.Plan.check_ok_iff _ _ _).mp (by decide))
end VerifiedDiff.PlanPublicFixtures.abc_axc

namespace VerifiedDiff.PlanPublicFixtures.nonoptimal_identity
def source : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Delete, 1#usize⟩, ⟨.Insert, 1#usize⟩] (by scalar_tac)
theorem success : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    r = .Ok ⟨source, target, spans, .DpDeleteFirstV1⟩ ⦄ :=
  validate_plan_success source target spans .DpDeleteFirstV1
    ((Spec.Plan.check_ok_iff _ _ _).mp (by decide))
end VerifiedDiff.PlanPublicFixtures.nonoptimal_identity

namespace VerifiedDiff.PlanPublicFixtures.insert_after_keep
def source : Slice U8 := Slice.from [97#u8, 98#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [97#u8, 98#u8, 99#u8, 100#u8] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Keep, 2#usize⟩, ⟨.Insert, 2#usize⟩] (by scalar_tac)
theorem success : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    r = .Ok ⟨source, target, spans, .DpDeleteFirstV1⟩ ⦄ :=
  validate_plan_success source target spans .DpDeleteFirstV1
    ((Spec.Plan.check_ok_iff _ _ _).mp (by decide))
end VerifiedDiff.PlanPublicFixtures.insert_after_keep

namespace VerifiedDiff.PlanPublicFixtures.zero_keep
def source : Slice U8 := Slice.from [] (by scalar_tac)
def target : Slice U8 := Slice.from [] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Keep, 0#usize⟩] (by scalar_tac)
theorem rejection : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    absPlanResult id r = .error .zeroLength ⦄ := by
  apply spec_mono (validate_refines source target spans .DpDeleteFirstV1)
  intro r h
  have hc : Spec.Plan.check source.val target.val (spans.val.map absSpan) = .error .zeroLength := by decide
  simpa only [hc, Except.map] using h
end VerifiedDiff.PlanPublicFixtures.zero_keep

namespace VerifiedDiff.PlanPublicFixtures.zero_delete
def source : Slice U8 := Slice.from [] (by scalar_tac)
def target : Slice U8 := Slice.from [] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Delete, 0#usize⟩] (by scalar_tac)
theorem rejection : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    absPlanResult id r = .error .zeroLength ⦄ := by
  apply spec_mono (validate_refines source target spans .DpDeleteFirstV1)
  intro r h
  have hc : Spec.Plan.check source.val target.val (spans.val.map absSpan) = .error .zeroLength := by decide
  simpa only [hc, Except.map] using h
end VerifiedDiff.PlanPublicFixtures.zero_delete

namespace VerifiedDiff.PlanPublicFixtures.zero_insert
def source : Slice U8 := Slice.from [] (by scalar_tac)
def target : Slice U8 := Slice.from [] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Insert, 0#usize⟩] (by scalar_tac)
theorem rejection : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    absPlanResult id r = .error .zeroLength ⦄ := by
  apply spec_mono (validate_refines source target spans .DpDeleteFirstV1)
  intro r h
  have hc : Spec.Plan.check source.val target.val (spans.val.map absSpan) = .error .zeroLength := by decide
  simpa only [hc, Except.map] using h
end VerifiedDiff.PlanPublicFixtures.zero_insert

namespace VerifiedDiff.PlanPublicFixtures.zero_before_adjacency
def source : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Keep, 1#usize⟩, ⟨.Keep, 0#usize⟩] (by scalar_tac)
theorem rejection : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    absPlanResult id r = .error .zeroLength ⦄ := by
  apply spec_mono (validate_refines source target spans .DpDeleteFirstV1)
  intro r h
  have hc : Spec.Plan.check source.val target.val (spans.val.map absSpan) = .error .zeroLength := by decide
  simpa only [hc, Except.map] using h
end VerifiedDiff.PlanPublicFixtures.zero_before_adjacency

namespace VerifiedDiff.PlanPublicFixtures.adjacency_before_bounds
def source : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Keep, 1#usize⟩, ⟨.Keep, 1#usize⟩] (by scalar_tac)
theorem rejection : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    absPlanResult id r = .error .adjacentKind ⦄ := by
  apply spec_mono (validate_refines source target spans .DpDeleteFirstV1)
  intro r h
  have hc : Spec.Plan.check source.val target.val (spans.val.map absSpan) = .error .adjacentKind := by decide
  simpa only [hc, Except.map] using h
end VerifiedDiff.PlanPublicFixtures.adjacency_before_bounds

namespace VerifiedDiff.PlanPublicFixtures.adjacent_deletes
def source : Slice U8 := Slice.from [97#u8, 98#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Delete, 1#usize⟩, ⟨.Delete, 1#usize⟩] (by scalar_tac)
theorem rejection : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    absPlanResult id r = .error .adjacentKind ⦄ := by
  apply spec_mono (validate_refines source target spans .DpDeleteFirstV1)
  intro r h
  have hc : Spec.Plan.check source.val target.val (spans.val.map absSpan) = .error .adjacentKind := by decide
  simpa only [hc, Except.map] using h
end VerifiedDiff.PlanPublicFixtures.adjacent_deletes

namespace VerifiedDiff.PlanPublicFixtures.adjacent_inserts
def source : Slice U8 := Slice.from [] (by scalar_tac)
def target : Slice U8 := Slice.from [97#u8, 98#u8] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Insert, 1#usize⟩, ⟨.Insert, 1#usize⟩] (by scalar_tac)
theorem rejection : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    absPlanResult id r = .error .adjacentKind ⦄ := by
  apply spec_mono (validate_refines source target spans .DpDeleteFirstV1)
  intro r h
  have hc : Spec.Plan.check source.val target.val (spans.val.map absSpan) = .error .adjacentKind := by decide
  simpa only [hc, Except.map] using h
end VerifiedDiff.PlanPublicFixtures.adjacent_inserts

namespace VerifiedDiff.PlanPublicFixtures.keep_source_overrun
def source : Slice U8 := Slice.from [] (by scalar_tac)
def target : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Keep, 1#usize⟩] (by scalar_tac)
theorem rejection : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    absPlanResult id r = .error .sourceOverrun ⦄ := by
  apply spec_mono (validate_refines source target spans .DpDeleteFirstV1)
  intro r h
  have hc : Spec.Plan.check source.val target.val (spans.val.map absSpan) = .error .sourceOverrun := by decide
  simpa only [hc, Except.map] using h
end VerifiedDiff.PlanPublicFixtures.keep_source_overrun

namespace VerifiedDiff.PlanPublicFixtures.keep_target_overrun
def source : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Keep, 1#usize⟩] (by scalar_tac)
theorem rejection : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    absPlanResult id r = .error .targetOverrun ⦄ := by
  apply spec_mono (validate_refines source target spans .DpDeleteFirstV1)
  intro r h
  have hc : Spec.Plan.check source.val target.val (spans.val.map absSpan) = .error .targetOverrun := by decide
  simpa only [hc, Except.map] using h
end VerifiedDiff.PlanPublicFixtures.keep_target_overrun

namespace VerifiedDiff.PlanPublicFixtures.source_before_target
def source : Slice U8 := Slice.from [] (by scalar_tac)
def target : Slice U8 := Slice.from [] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Keep, 1#usize⟩] (by scalar_tac)
theorem rejection : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    absPlanResult id r = .error .sourceOverrun ⦄ := by
  apply spec_mono (validate_refines source target spans .DpDeleteFirstV1)
  intro r h
  have hc : Spec.Plan.check source.val target.val (spans.val.map absSpan) = .error .sourceOverrun := by decide
  simpa only [hc, Except.map] using h
end VerifiedDiff.PlanPublicFixtures.source_before_target

namespace VerifiedDiff.PlanPublicFixtures.delete_overrun
def source : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Delete, 2#usize⟩] (by scalar_tac)
theorem rejection : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    absPlanResult id r = .error .sourceOverrun ⦄ := by
  apply spec_mono (validate_refines source target spans .DpDeleteFirstV1)
  intro r h
  have hc : Spec.Plan.check source.val target.val (spans.val.map absSpan) = .error .sourceOverrun := by decide
  simpa only [hc, Except.map] using h
end VerifiedDiff.PlanPublicFixtures.delete_overrun

namespace VerifiedDiff.PlanPublicFixtures.insert_truncation
def source : Slice U8 := Slice.from [] (by scalar_tac)
def target : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Insert, 2#usize⟩] (by scalar_tac)
theorem rejection : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    absPlanResult id r = .error .targetOverrun ⦄ := by
  apply spec_mono (validate_refines source target spans .DpDeleteFirstV1)
  intro r h
  have hc : Spec.Plan.check source.val target.val (spans.val.map absSpan) = .error .targetOverrun := by decide
  simpa only [hc, Except.map] using h
end VerifiedDiff.PlanPublicFixtures.insert_truncation

namespace VerifiedDiff.PlanPublicFixtures.keep_mismatch
def source : Slice U8 := Slice.from [97#u8, 98#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [98#u8, 97#u8] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Keep, 2#usize⟩] (by scalar_tac)
theorem rejection : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    absPlanResult id r = .error .unequalKeep ⦄ := by
  apply spec_mono (validate_refines source target spans .DpDeleteFirstV1)
  intro r h
  have hc : Spec.Plan.check source.val target.val (spans.val.map absSpan) = .error .unequalKeep := by decide
  simpa only [hc, Except.map] using h
end VerifiedDiff.PlanPublicFixtures.keep_mismatch

namespace VerifiedDiff.PlanPublicFixtures.target_bounds_before_comparison
def source : Slice U8 := Slice.from [97#u8, 98#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [99#u8] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Keep, 2#usize⟩] (by scalar_tac)
theorem rejection : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    absPlanResult id r = .error .targetOverrun ⦄ := by
  apply spec_mono (validate_refines source target spans .DpDeleteFirstV1)
  intro r h
  have hc : Spec.Plan.check source.val target.val (spans.val.map absSpan) = .error .targetOverrun := by decide
  simpa only [hc, Except.map] using h
end VerifiedDiff.PlanPublicFixtures.target_bounds_before_comparison

namespace VerifiedDiff.PlanPublicFixtures.earlier_mismatch_before_later_zero
def source : Slice U8 := Slice.from [97#u8, 98#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [99#u8, 98#u8] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Keep, 1#usize⟩, ⟨.Insert, 0#usize⟩] (by scalar_tac)
theorem rejection : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    absPlanResult id r = .error .unequalKeep ⦄ := by
  apply spec_mono (validate_refines source target spans .DpDeleteFirstV1)
  intro r h
  have hc : Spec.Plan.check source.val target.val (spans.val.map absSpan) = .error .unequalKeep := by decide
  simpa only [hc, Except.map] using h
end VerifiedDiff.PlanPublicFixtures.earlier_mismatch_before_later_zero

namespace VerifiedDiff.PlanPublicFixtures.source_remainder
def source : Slice U8 := Slice.from [97#u8, 98#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Keep, 1#usize⟩] (by scalar_tac)
theorem rejection : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    absPlanResult id r = .error .sourceRemainder ⦄ := by
  apply spec_mono (validate_refines source target spans .DpDeleteFirstV1)
  intro r h
  have hc : Spec.Plan.check source.val target.val (spans.val.map absSpan) = .error .sourceRemainder := by decide
  simpa only [hc, Except.map] using h
end VerifiedDiff.PlanPublicFixtures.source_remainder

namespace VerifiedDiff.PlanPublicFixtures.target_remainder
def source : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [97#u8, 98#u8] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [⟨.Keep, 1#usize⟩] (by scalar_tac)
theorem rejection : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    absPlanResult id r = .error .targetRemainder ⦄ := by
  apply spec_mono (validate_refines source target spans .DpDeleteFirstV1)
  intro r h
  have hc : Spec.Plan.check source.val target.val (spans.val.map absSpan) = .error .targetRemainder := by decide
  simpa only [hc, Except.map] using h
end VerifiedDiff.PlanPublicFixtures.target_remainder

namespace VerifiedDiff.PlanPublicFixtures.source_before_target_remainder
def source : Slice U8 := Slice.from [97#u8] (by scalar_tac)
def target : Slice U8 := Slice.from [98#u8] (by scalar_tac)
def spans : Slice vdiff_contracts.span.Span := Slice.from [] (by scalar_tac)
theorem rejection : plan.validate source target spans .DpDeleteFirstV1 ⦃ r =>
    absPlanResult id r = .error .sourceRemainder ⦄ := by
  apply spec_mono (validate_refines source target spans .DpDeleteFirstV1)
  intro r h
  have hc : Spec.Plan.check source.val target.val (spans.val.map absSpan) = .error .sourceRemainder := by decide
  simpa only [hc, Except.map] using h
end VerifiedDiff.PlanPublicFixtures.source_before_target_remainder
