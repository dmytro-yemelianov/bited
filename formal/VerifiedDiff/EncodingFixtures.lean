-- Generated from conformance/encoding.tsv and plan.tsv by tools/fixtures.py.
import VerifiedDiff.Public
import VerifiedDiff.PlanPublicFixtures

open Aeneas Aeneas.Std Result WP VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust
open VerifiedDiff VerifiedDiff.Refinement

set_option maxRecDepth 4096

namespace VerifiedDiff.EncodingFixtures.empty_exact
open VerifiedDiff.PlanPublicFixtures.empty
def validated : plan.ValidatedPlan := ⟨source, target, spans, .DpDeleteFirstV1⟩
theorem validated_origin : plan.validate source target spans .DpDeleteFirstV1
    ⦃ r => r = .Ok validated ⦄ := VerifiedDiff.PlanPublicFixtures.empty.success
theorem outcome : Spec.Encoding.preflight Usize.max ⟨0, 0, 0, 0⟩
    0 0 [] 144 = .ok ⟨0, 144⟩ := by
  have hm : ¬ Usize.max < 144 := by scalar_tac
  simp [Spec.Encoding.preflight, Spec.Encoding.storage, Spec.Plan.payloadSize, Spec.insertLength, Except.bind, hm]
theorem rust_outcome : encoding.preflight validated
    ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ 144#usize ⦃ r => absEncodeResult absStorage r = .ok ⟨0, 144⟩ ⦄ := by
  apply spec_mono (preflight_refines validated ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ 144#usize)
  intro r hr
  exact hr.trans outcome
def out : Slice U8 := Slice.from (List.replicate 144 165#u8) (by scalar_tac)
theorem valid : PlanWf validated :=
  (Spec.Plan.check_ok_iff _ _ _).mp (by decide)
theorem rust_staging : encoding.spool validated
    ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ out ⦃ r buffer => absEncodeResult absStorage r = .ok ⟨0, 144⟩ ∧
      buffer.val.map (·.val) = List.replicate 144 0 ++ [] ++ List.replicate 0 165 ⦄ := by
  apply spec_mono (spool_refines validated ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _⟩
  have hs : Spec.Encoding.spool Usize.max ⟨0, 0, 0, 0⟩ 0 []
      [] (List.replicate 144 165) = (.ok ⟨0, 144⟩, List.replicate 144 0 ++ [] ++ List.replicate 0 165) := by
    unfold Spec.Encoding.spool
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact Prod.mk.inj (hr.trans hs)
end VerifiedDiff.EncodingFixtures.empty_exact

namespace VerifiedDiff.EncodingFixtures.empty_short
open VerifiedDiff.PlanPublicFixtures.empty
def validated : plan.ValidatedPlan := ⟨source, target, spans, .DpDeleteFirstV1⟩
theorem validated_origin : plan.validate source target spans .DpDeleteFirstV1
    ⦃ r => r = .Ok validated ⦄ := VerifiedDiff.PlanPublicFixtures.empty.success
theorem outcome : Spec.Encoding.preflight Usize.max ⟨0, 0, 0, 0⟩
    0 0 [] 143 = .error .outputCapacity := by
  have hm : ¬ Usize.max < 144 := by scalar_tac
  simp [Spec.Encoding.preflight, Spec.Encoding.storage, Spec.Plan.payloadSize, Spec.insertLength, Except.bind, hm]
theorem rust_outcome : encoding.preflight validated
    ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ 143#usize ⦃ r => absEncodeResult absStorage r = .error .outputCapacity ⦄ := by
  apply spec_mono (preflight_refines validated ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ 143#usize)
  intro r hr
  exact hr.trans outcome
def out : Slice U8 := Slice.from (List.replicate 143 165#u8) (by scalar_tac)
theorem valid : PlanWf validated :=
  (Spec.Plan.check_ok_iff _ _ _).mp (by decide)
theorem rust_staging : encoding.spool validated
    ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ out ⦃ r buffer => absEncodeResult absStorage r = .error .outputCapacity ∧
      buffer.val.map (·.val) = List.replicate 143 165 ⦄ := by
  apply spec_mono (spool_refines validated ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _⟩
  have hs : Spec.Encoding.spool Usize.max ⟨0, 0, 0, 0⟩ 0 []
      [] (List.replicate 143 165) = (.error .outputCapacity, List.replicate 143 165) := by
    unfold Spec.Encoding.spool
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact Prod.mk.inj (hr.trans hs)
end VerifiedDiff.EncodingFixtures.empty_short

namespace VerifiedDiff.EncodingFixtures.empty_no_storage
open VerifiedDiff.PlanPublicFixtures.empty
def validated : plan.ValidatedPlan := ⟨source, target, spans, .DpDeleteFirstV1⟩
theorem validated_origin : plan.validate source target spans .DpDeleteFirstV1
    ⦃ r => r = .Ok validated ⦄ := VerifiedDiff.PlanPublicFixtures.empty.success
theorem outcome : Spec.Encoding.preflight Usize.max ⟨0, 0, 0, 0⟩
    0 0 [] 0 = .error .outputCapacity := by
  have hm : ¬ Usize.max < 144 := by scalar_tac
  simp [Spec.Encoding.preflight, Spec.Encoding.storage, Spec.Plan.payloadSize, Spec.insertLength, Except.bind, hm]
theorem rust_outcome : encoding.preflight validated
    ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ 0#usize ⦃ r => absEncodeResult absStorage r = .error .outputCapacity ⦄ := by
  apply spec_mono (preflight_refines validated ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ 0#usize)
  intro r hr
  exact hr.trans outcome
def out : Slice U8 := Slice.from (List.replicate 0 165#u8) (by scalar_tac)
theorem valid : PlanWf validated :=
  (Spec.Plan.check_ok_iff _ _ _).mp (by decide)
theorem rust_staging : encoding.spool validated
    ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ out ⦃ r buffer => absEncodeResult absStorage r = .error .outputCapacity ∧
      buffer.val.map (·.val) = List.replicate 0 165 ⦄ := by
  apply spec_mono (spool_refines validated ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _⟩
  have hs : Spec.Encoding.spool Usize.max ⟨0, 0, 0, 0⟩ 0 []
      [] (List.replicate 0 165) = (.error .outputCapacity, List.replicate 0 165) := by
    unfold Spec.Encoding.spool
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact Prod.mk.inj (hr.trans hs)
end VerifiedDiff.EncodingFixtures.empty_no_storage

namespace VerifiedDiff.EncodingFixtures.identity_exact
open VerifiedDiff.PlanPublicFixtures.identity
def validated : plan.ValidatedPlan := ⟨source, target, spans, .DpDeleteFirstV1⟩
theorem validated_origin : plan.validate source target spans .DpDeleteFirstV1
    ⦃ r => r = .Ok validated ⦄ := VerifiedDiff.PlanPublicFixtures.identity.success
theorem outcome : Spec.Encoding.preflight Usize.max ⟨3, 3, 1, 9⟩
    3 3 [⟨.keep, 3⟩] 153 = .ok ⟨9, 153⟩ := by
  have hm : ¬ Usize.max < 153 := by scalar_tac
  simp [Spec.Encoding.preflight, Spec.Encoding.storage, Spec.Plan.payloadSize, Spec.insertLength, Except.bind, hm]
theorem rust_outcome : encoding.preflight validated
    ⟨3#usize, 3#usize, 1#usize, 9#usize⟩ 153#usize ⦃ r => absEncodeResult absStorage r = .ok ⟨9, 153⟩ ⦄ := by
  apply spec_mono (preflight_refines validated ⟨3#usize, 3#usize, 1#usize, 9#usize⟩ 153#usize)
  intro r hr
  exact hr.trans outcome
def out : Slice U8 := Slice.from (List.replicate 153 165#u8) (by scalar_tac)
theorem valid : PlanWf validated :=
  (Spec.Plan.check_ok_iff _ _ _).mp (by decide)
theorem rust_staging : encoding.spool validated
    ⟨3#usize, 3#usize, 1#usize, 9#usize⟩ out ⦃ r buffer => absEncodeResult absStorage r = .ok ⟨9, 153⟩ ∧
      buffer.val.map (·.val) = List.replicate 144 0 ++ [0, 3, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 0 165 ⦄ := by
  apply spec_mono (spool_refines validated ⟨3#usize, 3#usize, 1#usize, 9#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _⟩
  have hs : Spec.Encoding.spool Usize.max ⟨3, 3, 1, 9⟩ 3 [0, 1, 255]
      [⟨.keep, 3⟩] (List.replicate 153 165) = (.ok ⟨9, 153⟩, List.replicate 144 0 ++ [0, 3, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 0 165) := by
    unfold Spec.Encoding.spool
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact Prod.mk.inj (hr.trans hs)
end VerifiedDiff.EncodingFixtures.identity_exact

namespace VerifiedDiff.EncodingFixtures.insert_exact
open VerifiedDiff.PlanPublicFixtures.insert_only
def validated : plan.ValidatedPlan := ⟨source, target, spans, .DpDeleteFirstV1⟩
theorem validated_origin : plan.validate source target spans .DpDeleteFirstV1
    ⦃ r => r = .Ok validated ⦄ := VerifiedDiff.PlanPublicFixtures.insert_only.success
theorem outcome : Spec.Encoding.preflight Usize.max ⟨0, 2, 1, 11⟩
    0 2 [⟨.insert, 2⟩] 155 = .ok ⟨11, 155⟩ := by
  have hm : ¬ Usize.max < 155 := by scalar_tac
  simp [Spec.Encoding.preflight, Spec.Encoding.storage, Spec.Plan.payloadSize, Spec.insertLength, Except.bind, hm]
theorem rust_outcome : encoding.preflight validated
    ⟨0#usize, 2#usize, 1#usize, 11#usize⟩ 155#usize ⦃ r => absEncodeResult absStorage r = .ok ⟨11, 155⟩ ⦄ := by
  apply spec_mono (preflight_refines validated ⟨0#usize, 2#usize, 1#usize, 11#usize⟩ 155#usize)
  intro r hr
  exact hr.trans outcome
def out : Slice U8 := Slice.from (List.replicate 155 165#u8) (by scalar_tac)
theorem valid : PlanWf validated :=
  (Spec.Plan.check_ok_iff _ _ _).mp (by decide)
theorem rust_staging : encoding.spool validated
    ⟨0#usize, 2#usize, 1#usize, 11#usize⟩ out ⦃ r buffer => absEncodeResult absStorage r = .ok ⟨11, 155⟩ ∧
      buffer.val.map (·.val) = List.replicate 144 0 ++ [2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 255] ++ List.replicate 0 165 ⦄ := by
  apply spec_mono (spool_refines validated ⟨0#usize, 2#usize, 1#usize, 11#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _⟩
  have hs : Spec.Encoding.spool Usize.max ⟨0, 2, 1, 11⟩ 0 [0, 255]
      [⟨.insert, 2⟩] (List.replicate 155 165) = (.ok ⟨11, 155⟩, List.replicate 144 0 ++ [2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 255] ++ List.replicate 0 165) := by
    unfold Spec.Encoding.spool
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact Prod.mk.inj (hr.trans hs)
end VerifiedDiff.EncodingFixtures.insert_exact

namespace VerifiedDiff.EncodingFixtures.delete_exact
open VerifiedDiff.PlanPublicFixtures.delete_only
def validated : plan.ValidatedPlan := ⟨source, target, spans, .DpDeleteFirstV1⟩
theorem validated_origin : plan.validate source target spans .DpDeleteFirstV1
    ⦃ r => r = .Ok validated ⦄ := VerifiedDiff.PlanPublicFixtures.delete_only.success
theorem outcome : Spec.Encoding.preflight Usize.max ⟨2, 0, 1, 9⟩
    2 0 [⟨.delete, 2⟩] 153 = .ok ⟨9, 153⟩ := by
  have hm : ¬ Usize.max < 153 := by scalar_tac
  simp [Spec.Encoding.preflight, Spec.Encoding.storage, Spec.Plan.payloadSize, Spec.insertLength, Except.bind, hm]
theorem rust_outcome : encoding.preflight validated
    ⟨2#usize, 0#usize, 1#usize, 9#usize⟩ 153#usize ⦃ r => absEncodeResult absStorage r = .ok ⟨9, 153⟩ ⦄ := by
  apply spec_mono (preflight_refines validated ⟨2#usize, 0#usize, 1#usize, 9#usize⟩ 153#usize)
  intro r hr
  exact hr.trans outcome
def out : Slice U8 := Slice.from (List.replicate 153 165#u8) (by scalar_tac)
theorem valid : PlanWf validated :=
  (Spec.Plan.check_ok_iff _ _ _).mp (by decide)
theorem rust_staging : encoding.spool validated
    ⟨2#usize, 0#usize, 1#usize, 9#usize⟩ out ⦃ r buffer => absEncodeResult absStorage r = .ok ⟨9, 153⟩ ∧
      buffer.val.map (·.val) = List.replicate 144 0 ++ [1, 2, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 0 165 ⦄ := by
  apply spec_mono (spool_refines validated ⟨2#usize, 0#usize, 1#usize, 9#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _⟩
  have hs : Spec.Encoding.spool Usize.max ⟨2, 0, 1, 9⟩ 2 []
      [⟨.delete, 2⟩] (List.replicate 153 165) = (.ok ⟨9, 153⟩, List.replicate 144 0 ++ [1, 2, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 0 165) := by
    unfold Spec.Encoding.spool
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact Prod.mk.inj (hr.trans hs)
end VerifiedDiff.EncodingFixtures.delete_exact

namespace VerifiedDiff.EncodingFixtures.replacement_exact
open VerifiedDiff.PlanPublicFixtures.abc_axc
def validated : plan.ValidatedPlan := ⟨source, target, spans, .DpDeleteFirstV1⟩
theorem validated_origin : plan.validate source target spans .DpDeleteFirstV1
    ⦃ r => r = .Ok validated ⦄ := VerifiedDiff.PlanPublicFixtures.abc_axc.success
theorem outcome : Spec.Encoding.preflight Usize.max ⟨3, 3, 4, 37⟩
    3 3 [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] 181 = .ok ⟨37, 181⟩ := by
  have hm : ¬ Usize.max < 181 := by scalar_tac
  simp [Spec.Encoding.preflight, Spec.Encoding.storage, Spec.Plan.payloadSize, Spec.insertLength, Except.bind, hm]
theorem rust_outcome : encoding.preflight validated
    ⟨3#usize, 3#usize, 4#usize, 37#usize⟩ 181#usize ⦃ r => absEncodeResult absStorage r = .ok ⟨37, 181⟩ ⦄ := by
  apply spec_mono (preflight_refines validated ⟨3#usize, 3#usize, 4#usize, 37#usize⟩ 181#usize)
  intro r hr
  exact hr.trans outcome
def out : Slice U8 := Slice.from (List.replicate 181 165#u8) (by scalar_tac)
theorem valid : PlanWf validated :=
  (Spec.Plan.check_ok_iff _ _ _).mp (by decide)
theorem rust_staging : encoding.spool validated
    ⟨3#usize, 3#usize, 4#usize, 37#usize⟩ out ⦃ r buffer => absEncodeResult absStorage r = .ok ⟨37, 181⟩ ∧
      buffer.val.map (·.val) = List.replicate 144 0 ++ [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 88, 0, 1, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 0 165 ⦄ := by
  apply spec_mono (spool_refines validated ⟨3#usize, 3#usize, 4#usize, 37#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _⟩
  have hs : Spec.Encoding.spool Usize.max ⟨3, 3, 4, 37⟩ 3 [65, 88, 67]
      [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] (List.replicate 181 165) = (.ok ⟨37, 181⟩, List.replicate 144 0 ++ [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 88, 0, 1, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 0 165) := by
    unfold Spec.Encoding.spool
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact Prod.mk.inj (hr.trans hs)
end VerifiedDiff.EncodingFixtures.replacement_exact

namespace VerifiedDiff.EncodingFixtures.replacement_extra
open VerifiedDiff.PlanPublicFixtures.abc_axc
def validated : plan.ValidatedPlan := ⟨source, target, spans, .DpDeleteFirstV1⟩
theorem validated_origin : plan.validate source target spans .DpDeleteFirstV1
    ⦃ r => r = .Ok validated ⦄ := VerifiedDiff.PlanPublicFixtures.abc_axc.success
theorem outcome : Spec.Encoding.preflight Usize.max ⟨8, 9, 10, 100⟩
    3 3 [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] 256 = .ok ⟨37, 181⟩ := by
  have hm : ¬ Usize.max < 181 := by scalar_tac
  simp [Spec.Encoding.preflight, Spec.Encoding.storage, Spec.Plan.payloadSize, Spec.insertLength, Except.bind, hm]
theorem rust_outcome : encoding.preflight validated
    ⟨8#usize, 9#usize, 10#usize, 100#usize⟩ 256#usize ⦃ r => absEncodeResult absStorage r = .ok ⟨37, 181⟩ ⦄ := by
  apply spec_mono (preflight_refines validated ⟨8#usize, 9#usize, 10#usize, 100#usize⟩ 256#usize)
  intro r hr
  exact hr.trans outcome
def out : Slice U8 := Slice.from (List.replicate 256 165#u8) (by scalar_tac)
theorem valid : PlanWf validated :=
  (Spec.Plan.check_ok_iff _ _ _).mp (by decide)
theorem rust_staging : encoding.spool validated
    ⟨8#usize, 9#usize, 10#usize, 100#usize⟩ out ⦃ r buffer => absEncodeResult absStorage r = .ok ⟨37, 181⟩ ∧
      buffer.val.map (·.val) = List.replicate 144 0 ++ [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 88, 0, 1, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 75 165 ⦄ := by
  apply spec_mono (spool_refines validated ⟨8#usize, 9#usize, 10#usize, 100#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _⟩
  have hs : Spec.Encoding.spool Usize.max ⟨8, 9, 10, 100⟩ 3 [65, 88, 67]
      [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] (List.replicate 256 165) = (.ok ⟨37, 181⟩, List.replicate 144 0 ++ [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 88, 0, 1, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 75 165) := by
    unfold Spec.Encoding.spool
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact Prod.mk.inj (hr.trans hs)
end VerifiedDiff.EncodingFixtures.replacement_extra

namespace VerifiedDiff.EncodingFixtures.nonoptimal_allowed
open VerifiedDiff.PlanPublicFixtures.nonoptimal_identity
def validated : plan.ValidatedPlan := ⟨source, target, spans, .DpDeleteFirstV1⟩
theorem validated_origin : plan.validate source target spans .DpDeleteFirstV1
    ⦃ r => r = .Ok validated ⦄ := VerifiedDiff.PlanPublicFixtures.nonoptimal_identity.success
theorem outcome : Spec.Encoding.preflight Usize.max ⟨1, 1, 2, 19⟩
    1 1 [⟨.delete, 1⟩, ⟨.insert, 1⟩] 163 = .ok ⟨19, 163⟩ := by
  have hm : ¬ Usize.max < 163 := by scalar_tac
  simp [Spec.Encoding.preflight, Spec.Encoding.storage, Spec.Plan.payloadSize, Spec.insertLength, Except.bind, hm]
theorem rust_outcome : encoding.preflight validated
    ⟨1#usize, 1#usize, 2#usize, 19#usize⟩ 163#usize ⦃ r => absEncodeResult absStorage r = .ok ⟨19, 163⟩ ⦄ := by
  apply spec_mono (preflight_refines validated ⟨1#usize, 1#usize, 2#usize, 19#usize⟩ 163#usize)
  intro r hr
  exact hr.trans outcome
def out : Slice U8 := Slice.from (List.replicate 163 165#u8) (by scalar_tac)
theorem valid : PlanWf validated :=
  (Spec.Plan.check_ok_iff _ _ _).mp (by decide)
theorem rust_staging : encoding.spool validated
    ⟨1#usize, 1#usize, 2#usize, 19#usize⟩ out ⦃ r buffer => absEncodeResult absStorage r = .ok ⟨19, 163⟩ ∧
      buffer.val.map (·.val) = List.replicate 144 0 ++ [1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 97] ++ List.replicate 0 165 ⦄ := by
  apply spec_mono (spool_refines validated ⟨1#usize, 1#usize, 2#usize, 19#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _⟩
  have hs : Spec.Encoding.spool Usize.max ⟨1, 1, 2, 19⟩ 1 [97]
      [⟨.delete, 1⟩, ⟨.insert, 1⟩] (List.replicate 163 165) = (.ok ⟨19, 163⟩, List.replicate 144 0 ++ [1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 97] ++ List.replicate 0 165) := by
    unfold Spec.Encoding.spool
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact Prod.mk.inj (hr.trans hs)
end VerifiedDiff.EncodingFixtures.nonoptimal_allowed

namespace VerifiedDiff.EncodingFixtures.insert_after_keep
open VerifiedDiff.PlanPublicFixtures.insert_after_keep
def validated : plan.ValidatedPlan := ⟨source, target, spans, .DpDeleteFirstV1⟩
theorem validated_origin : plan.validate source target spans .DpDeleteFirstV1
    ⦃ r => r = .Ok validated ⦄ := VerifiedDiff.PlanPublicFixtures.insert_after_keep.success
theorem outcome : Spec.Encoding.preflight Usize.max ⟨2, 4, 2, 20⟩
    2 4 [⟨.keep, 2⟩, ⟨.insert, 2⟩] 164 = .ok ⟨20, 164⟩ := by
  have hm : ¬ Usize.max < 164 := by scalar_tac
  simp [Spec.Encoding.preflight, Spec.Encoding.storage, Spec.Plan.payloadSize, Spec.insertLength, Except.bind, hm]
theorem rust_outcome : encoding.preflight validated
    ⟨2#usize, 4#usize, 2#usize, 20#usize⟩ 164#usize ⦃ r => absEncodeResult absStorage r = .ok ⟨20, 164⟩ ⦄ := by
  apply spec_mono (preflight_refines validated ⟨2#usize, 4#usize, 2#usize, 20#usize⟩ 164#usize)
  intro r hr
  exact hr.trans outcome
def out : Slice U8 := Slice.from (List.replicate 164 165#u8) (by scalar_tac)
theorem valid : PlanWf validated :=
  (Spec.Plan.check_ok_iff _ _ _).mp (by decide)
theorem rust_staging : encoding.spool validated
    ⟨2#usize, 4#usize, 2#usize, 20#usize⟩ out ⦃ r buffer => absEncodeResult absStorage r = .ok ⟨20, 164⟩ ∧
      buffer.val.map (·.val) = List.replicate 144 0 ++ [0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 99, 100] ++ List.replicate 0 165 ⦄ := by
  apply spec_mono (spool_refines validated ⟨2#usize, 4#usize, 2#usize, 20#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _⟩
  have hs : Spec.Encoding.spool Usize.max ⟨2, 4, 2, 20⟩ 2 [97, 98, 99, 100]
      [⟨.keep, 2⟩, ⟨.insert, 2⟩] (List.replicate 164 165) = (.ok ⟨20, 164⟩, List.replicate 144 0 ++ [0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 99, 100] ++ List.replicate 0 165) := by
    unfold Spec.Encoding.spool
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact Prod.mk.inj (hr.trans hs)
end VerifiedDiff.EncodingFixtures.insert_after_keep

namespace VerifiedDiff.EncodingFixtures.source_limit
open VerifiedDiff.PlanPublicFixtures.abc_axc
def validated : plan.ValidatedPlan := ⟨source, target, spans, .DpDeleteFirstV1⟩
theorem validated_origin : plan.validate source target spans .DpDeleteFirstV1
    ⦃ r => r = .Ok validated ⦄ := VerifiedDiff.PlanPublicFixtures.abc_axc.success
theorem outcome : Spec.Encoding.preflight Usize.max ⟨2, 3, 4, 37⟩
    3 3 [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] 181 = .error .sourceLimit := by
  decide
theorem rust_outcome : encoding.preflight validated
    ⟨2#usize, 3#usize, 4#usize, 37#usize⟩ 181#usize ⦃ r => absEncodeResult absStorage r = .error .sourceLimit ⦄ := by
  apply spec_mono (preflight_refines validated ⟨2#usize, 3#usize, 4#usize, 37#usize⟩ 181#usize)
  intro r hr
  exact hr.trans outcome
def out : Slice U8 := Slice.from (List.replicate 181 165#u8) (by scalar_tac)
theorem valid : PlanWf validated :=
  (Spec.Plan.check_ok_iff _ _ _).mp (by decide)
theorem rust_staging : encoding.spool validated
    ⟨2#usize, 3#usize, 4#usize, 37#usize⟩ out ⦃ r buffer => absEncodeResult absStorage r = .error .sourceLimit ∧
      buffer.val.map (·.val) = List.replicate 181 165 ⦄ := by
  apply spec_mono (spool_refines validated ⟨2#usize, 3#usize, 4#usize, 37#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _⟩
  have hs : Spec.Encoding.spool Usize.max ⟨2, 3, 4, 37⟩ 3 [65, 88, 67]
      [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] (List.replicate 181 165) = (.error .sourceLimit, List.replicate 181 165) := by
    unfold Spec.Encoding.spool
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact Prod.mk.inj (hr.trans hs)
end VerifiedDiff.EncodingFixtures.source_limit

namespace VerifiedDiff.EncodingFixtures.target_limit
open VerifiedDiff.PlanPublicFixtures.abc_axc
def validated : plan.ValidatedPlan := ⟨source, target, spans, .DpDeleteFirstV1⟩
theorem validated_origin : plan.validate source target spans .DpDeleteFirstV1
    ⦃ r => r = .Ok validated ⦄ := VerifiedDiff.PlanPublicFixtures.abc_axc.success
theorem outcome : Spec.Encoding.preflight Usize.max ⟨3, 2, 4, 37⟩
    3 3 [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] 181 = .error .targetLimit := by
  decide
theorem rust_outcome : encoding.preflight validated
    ⟨3#usize, 2#usize, 4#usize, 37#usize⟩ 181#usize ⦃ r => absEncodeResult absStorage r = .error .targetLimit ⦄ := by
  apply spec_mono (preflight_refines validated ⟨3#usize, 2#usize, 4#usize, 37#usize⟩ 181#usize)
  intro r hr
  exact hr.trans outcome
def out : Slice U8 := Slice.from (List.replicate 181 165#u8) (by scalar_tac)
theorem valid : PlanWf validated :=
  (Spec.Plan.check_ok_iff _ _ _).mp (by decide)
theorem rust_staging : encoding.spool validated
    ⟨3#usize, 2#usize, 4#usize, 37#usize⟩ out ⦃ r buffer => absEncodeResult absStorage r = .error .targetLimit ∧
      buffer.val.map (·.val) = List.replicate 181 165 ⦄ := by
  apply spec_mono (spool_refines validated ⟨3#usize, 2#usize, 4#usize, 37#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _⟩
  have hs : Spec.Encoding.spool Usize.max ⟨3, 2, 4, 37⟩ 3 [65, 88, 67]
      [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] (List.replicate 181 165) = (.error .targetLimit, List.replicate 181 165) := by
    unfold Spec.Encoding.spool
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact Prod.mk.inj (hr.trans hs)
end VerifiedDiff.EncodingFixtures.target_limit

namespace VerifiedDiff.EncodingFixtures.operation_limit
open VerifiedDiff.PlanPublicFixtures.abc_axc
def validated : plan.ValidatedPlan := ⟨source, target, spans, .DpDeleteFirstV1⟩
theorem validated_origin : plan.validate source target spans .DpDeleteFirstV1
    ⦃ r => r = .Ok validated ⦄ := VerifiedDiff.PlanPublicFixtures.abc_axc.success
theorem outcome : Spec.Encoding.preflight Usize.max ⟨3, 3, 3, 37⟩
    3 3 [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] 181 = .error .operationLimit := by
  decide
theorem rust_outcome : encoding.preflight validated
    ⟨3#usize, 3#usize, 3#usize, 37#usize⟩ 181#usize ⦃ r => absEncodeResult absStorage r = .error .operationLimit ⦄ := by
  apply spec_mono (preflight_refines validated ⟨3#usize, 3#usize, 3#usize, 37#usize⟩ 181#usize)
  intro r hr
  exact hr.trans outcome
def out : Slice U8 := Slice.from (List.replicate 181 165#u8) (by scalar_tac)
theorem valid : PlanWf validated :=
  (Spec.Plan.check_ok_iff _ _ _).mp (by decide)
theorem rust_staging : encoding.spool validated
    ⟨3#usize, 3#usize, 3#usize, 37#usize⟩ out ⦃ r buffer => absEncodeResult absStorage r = .error .operationLimit ∧
      buffer.val.map (·.val) = List.replicate 181 165 ⦄ := by
  apply spec_mono (spool_refines validated ⟨3#usize, 3#usize, 3#usize, 37#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _⟩
  have hs : Spec.Encoding.spool Usize.max ⟨3, 3, 3, 37⟩ 3 [65, 88, 67]
      [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] (List.replicate 181 165) = (.error .operationLimit, List.replicate 181 165) := by
    unfold Spec.Encoding.spool
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact Prod.mk.inj (hr.trans hs)
end VerifiedDiff.EncodingFixtures.operation_limit

namespace VerifiedDiff.EncodingFixtures.payload_limit
open VerifiedDiff.PlanPublicFixtures.abc_axc
def validated : plan.ValidatedPlan := ⟨source, target, spans, .DpDeleteFirstV1⟩
theorem validated_origin : plan.validate source target spans .DpDeleteFirstV1
    ⦃ r => r = .Ok validated ⦄ := VerifiedDiff.PlanPublicFixtures.abc_axc.success
theorem outcome : Spec.Encoding.preflight Usize.max ⟨3, 3, 4, 36⟩
    3 3 [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] 181 = .error .payloadLimit := by
  have hm : ¬ Usize.max < 181 := by scalar_tac
  simp [Spec.Encoding.preflight, Spec.Encoding.storage, Spec.Plan.payloadSize, Spec.insertLength, Except.bind, hm]
theorem rust_outcome : encoding.preflight validated
    ⟨3#usize, 3#usize, 4#usize, 36#usize⟩ 181#usize ⦃ r => absEncodeResult absStorage r = .error .payloadLimit ⦄ := by
  apply spec_mono (preflight_refines validated ⟨3#usize, 3#usize, 4#usize, 36#usize⟩ 181#usize)
  intro r hr
  exact hr.trans outcome
def out : Slice U8 := Slice.from (List.replicate 181 165#u8) (by scalar_tac)
theorem valid : PlanWf validated :=
  (Spec.Plan.check_ok_iff _ _ _).mp (by decide)
theorem rust_staging : encoding.spool validated
    ⟨3#usize, 3#usize, 4#usize, 36#usize⟩ out ⦃ r buffer => absEncodeResult absStorage r = .error .payloadLimit ∧
      buffer.val.map (·.val) = List.replicate 181 165 ⦄ := by
  apply spec_mono (spool_refines validated ⟨3#usize, 3#usize, 4#usize, 36#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _⟩
  have hs : Spec.Encoding.spool Usize.max ⟨3, 3, 4, 36⟩ 3 [65, 88, 67]
      [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] (List.replicate 181 165) = (.error .payloadLimit, List.replicate 181 165) := by
    unfold Spec.Encoding.spool
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact Prod.mk.inj (hr.trans hs)
end VerifiedDiff.EncodingFixtures.payload_limit

namespace VerifiedDiff.EncodingFixtures.capacity_short
open VerifiedDiff.PlanPublicFixtures.abc_axc
def validated : plan.ValidatedPlan := ⟨source, target, spans, .DpDeleteFirstV1⟩
theorem validated_origin : plan.validate source target spans .DpDeleteFirstV1
    ⦃ r => r = .Ok validated ⦄ := VerifiedDiff.PlanPublicFixtures.abc_axc.success
theorem outcome : Spec.Encoding.preflight Usize.max ⟨3, 3, 4, 37⟩
    3 3 [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] 180 = .error .outputCapacity := by
  have hm : ¬ Usize.max < 181 := by scalar_tac
  simp [Spec.Encoding.preflight, Spec.Encoding.storage, Spec.Plan.payloadSize, Spec.insertLength, Except.bind, hm]
theorem rust_outcome : encoding.preflight validated
    ⟨3#usize, 3#usize, 4#usize, 37#usize⟩ 180#usize ⦃ r => absEncodeResult absStorage r = .error .outputCapacity ⦄ := by
  apply spec_mono (preflight_refines validated ⟨3#usize, 3#usize, 4#usize, 37#usize⟩ 180#usize)
  intro r hr
  exact hr.trans outcome
def out : Slice U8 := Slice.from (List.replicate 180 165#u8) (by scalar_tac)
theorem valid : PlanWf validated :=
  (Spec.Plan.check_ok_iff _ _ _).mp (by decide)
theorem rust_staging : encoding.spool validated
    ⟨3#usize, 3#usize, 4#usize, 37#usize⟩ out ⦃ r buffer => absEncodeResult absStorage r = .error .outputCapacity ∧
      buffer.val.map (·.val) = List.replicate 180 165 ⦄ := by
  apply spec_mono (spool_refines validated ⟨3#usize, 3#usize, 4#usize, 37#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _⟩
  have hs : Spec.Encoding.spool Usize.max ⟨3, 3, 4, 37⟩ 3 [65, 88, 67]
      [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] (List.replicate 180 165) = (.error .outputCapacity, List.replicate 180 165) := by
    unfold Spec.Encoding.spool
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact Prod.mk.inj (hr.trans hs)
end VerifiedDiff.EncodingFixtures.capacity_short

namespace VerifiedDiff.EncodingFixtures.source_first
open VerifiedDiff.PlanPublicFixtures.abc_axc
def validated : plan.ValidatedPlan := ⟨source, target, spans, .DpDeleteFirstV1⟩
theorem validated_origin : plan.validate source target spans .DpDeleteFirstV1
    ⦃ r => r = .Ok validated ⦄ := VerifiedDiff.PlanPublicFixtures.abc_axc.success
theorem outcome : Spec.Encoding.preflight Usize.max ⟨0, 0, 0, 0⟩
    3 3 [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] 0 = .error .sourceLimit := by
  decide
theorem rust_outcome : encoding.preflight validated
    ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ 0#usize ⦃ r => absEncodeResult absStorage r = .error .sourceLimit ⦄ := by
  apply spec_mono (preflight_refines validated ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ 0#usize)
  intro r hr
  exact hr.trans outcome
def out : Slice U8 := Slice.from (List.replicate 0 165#u8) (by scalar_tac)
theorem valid : PlanWf validated :=
  (Spec.Plan.check_ok_iff _ _ _).mp (by decide)
theorem rust_staging : encoding.spool validated
    ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ out ⦃ r buffer => absEncodeResult absStorage r = .error .sourceLimit ∧
      buffer.val.map (·.val) = List.replicate 0 165 ⦄ := by
  apply spec_mono (spool_refines validated ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _⟩
  have hs : Spec.Encoding.spool Usize.max ⟨0, 0, 0, 0⟩ 3 [65, 88, 67]
      [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] (List.replicate 0 165) = (.error .sourceLimit, List.replicate 0 165) := by
    unfold Spec.Encoding.spool
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact Prod.mk.inj (hr.trans hs)
end VerifiedDiff.EncodingFixtures.source_first

namespace VerifiedDiff.EncodingFixtures.target_before_operations
open VerifiedDiff.PlanPublicFixtures.abc_axc
def validated : plan.ValidatedPlan := ⟨source, target, spans, .DpDeleteFirstV1⟩
theorem validated_origin : plan.validate source target spans .DpDeleteFirstV1
    ⦃ r => r = .Ok validated ⦄ := VerifiedDiff.PlanPublicFixtures.abc_axc.success
theorem outcome : Spec.Encoding.preflight Usize.max ⟨3, 0, 0, 0⟩
    3 3 [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] 0 = .error .targetLimit := by
  decide
theorem rust_outcome : encoding.preflight validated
    ⟨3#usize, 0#usize, 0#usize, 0#usize⟩ 0#usize ⦃ r => absEncodeResult absStorage r = .error .targetLimit ⦄ := by
  apply spec_mono (preflight_refines validated ⟨3#usize, 0#usize, 0#usize, 0#usize⟩ 0#usize)
  intro r hr
  exact hr.trans outcome
def out : Slice U8 := Slice.from (List.replicate 0 165#u8) (by scalar_tac)
theorem valid : PlanWf validated :=
  (Spec.Plan.check_ok_iff _ _ _).mp (by decide)
theorem rust_staging : encoding.spool validated
    ⟨3#usize, 0#usize, 0#usize, 0#usize⟩ out ⦃ r buffer => absEncodeResult absStorage r = .error .targetLimit ∧
      buffer.val.map (·.val) = List.replicate 0 165 ⦄ := by
  apply spec_mono (spool_refines validated ⟨3#usize, 0#usize, 0#usize, 0#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _⟩
  have hs : Spec.Encoding.spool Usize.max ⟨3, 0, 0, 0⟩ 3 [65, 88, 67]
      [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] (List.replicate 0 165) = (.error .targetLimit, List.replicate 0 165) := by
    unfold Spec.Encoding.spool
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact Prod.mk.inj (hr.trans hs)
end VerifiedDiff.EncodingFixtures.target_before_operations

namespace VerifiedDiff.EncodingFixtures.operations_before_payload
open VerifiedDiff.PlanPublicFixtures.abc_axc
def validated : plan.ValidatedPlan := ⟨source, target, spans, .DpDeleteFirstV1⟩
theorem validated_origin : plan.validate source target spans .DpDeleteFirstV1
    ⦃ r => r = .Ok validated ⦄ := VerifiedDiff.PlanPublicFixtures.abc_axc.success
theorem outcome : Spec.Encoding.preflight Usize.max ⟨3, 3, 0, 0⟩
    3 3 [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] 0 = .error .operationLimit := by
  decide
theorem rust_outcome : encoding.preflight validated
    ⟨3#usize, 3#usize, 0#usize, 0#usize⟩ 0#usize ⦃ r => absEncodeResult absStorage r = .error .operationLimit ⦄ := by
  apply spec_mono (preflight_refines validated ⟨3#usize, 3#usize, 0#usize, 0#usize⟩ 0#usize)
  intro r hr
  exact hr.trans outcome
def out : Slice U8 := Slice.from (List.replicate 0 165#u8) (by scalar_tac)
theorem valid : PlanWf validated :=
  (Spec.Plan.check_ok_iff _ _ _).mp (by decide)
theorem rust_staging : encoding.spool validated
    ⟨3#usize, 3#usize, 0#usize, 0#usize⟩ out ⦃ r buffer => absEncodeResult absStorage r = .error .operationLimit ∧
      buffer.val.map (·.val) = List.replicate 0 165 ⦄ := by
  apply spec_mono (spool_refines validated ⟨3#usize, 3#usize, 0#usize, 0#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _⟩
  have hs : Spec.Encoding.spool Usize.max ⟨3, 3, 0, 0⟩ 3 [65, 88, 67]
      [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] (List.replicate 0 165) = (.error .operationLimit, List.replicate 0 165) := by
    unfold Spec.Encoding.spool
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact Prod.mk.inj (hr.trans hs)
end VerifiedDiff.EncodingFixtures.operations_before_payload

namespace VerifiedDiff.EncodingFixtures.payload_before_capacity
open VerifiedDiff.PlanPublicFixtures.abc_axc
def validated : plan.ValidatedPlan := ⟨source, target, spans, .DpDeleteFirstV1⟩
theorem validated_origin : plan.validate source target spans .DpDeleteFirstV1
    ⦃ r => r = .Ok validated ⦄ := VerifiedDiff.PlanPublicFixtures.abc_axc.success
theorem outcome : Spec.Encoding.preflight Usize.max ⟨3, 3, 4, 0⟩
    3 3 [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] 0 = .error .payloadLimit := by
  have hm : ¬ Usize.max < 181 := by scalar_tac
  simp [Spec.Encoding.preflight, Spec.Encoding.storage, Spec.Plan.payloadSize, Spec.insertLength, Except.bind, hm]
theorem rust_outcome : encoding.preflight validated
    ⟨3#usize, 3#usize, 4#usize, 0#usize⟩ 0#usize ⦃ r => absEncodeResult absStorage r = .error .payloadLimit ⦄ := by
  apply spec_mono (preflight_refines validated ⟨3#usize, 3#usize, 4#usize, 0#usize⟩ 0#usize)
  intro r hr
  exact hr.trans outcome
def out : Slice U8 := Slice.from (List.replicate 0 165#u8) (by scalar_tac)
theorem valid : PlanWf validated :=
  (Spec.Plan.check_ok_iff _ _ _).mp (by decide)
theorem rust_staging : encoding.spool validated
    ⟨3#usize, 3#usize, 4#usize, 0#usize⟩ out ⦃ r buffer => absEncodeResult absStorage r = .error .payloadLimit ∧
      buffer.val.map (·.val) = List.replicate 0 165 ⦄ := by
  apply spec_mono (spool_refines validated ⟨3#usize, 3#usize, 4#usize, 0#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _⟩
  have hs : Spec.Encoding.spool Usize.max ⟨3, 3, 4, 0⟩ 3 [65, 88, 67]
      [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] (List.replicate 0 165) = (.error .payloadLimit, List.replicate 0 165) := by
    unfold Spec.Encoding.spool
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact Prod.mk.inj (hr.trans hs)
end VerifiedDiff.EncodingFixtures.payload_before_capacity
