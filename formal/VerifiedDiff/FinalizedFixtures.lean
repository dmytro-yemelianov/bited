-- Generated from conformance/finalized.tsv, encoding.tsv and plan.tsv.
import VerifiedDiff.EncodingFixtures
import VerifiedDiff.PlanFixtures

open Aeneas Aeneas.Std Result WP VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust
open VerifiedDiff VerifiedDiff.Refinement

set_option maxRecDepth 4096

namespace VerifiedDiff.FinalizedFixtures

-- A total, explicitly noncryptographic test provider.
def toyProvider : vdiff_contracts.encoding.DigestProvider Unit :=
  ⟨fun _ bytes => ok (Array.repeat 32#usize ⟨BitVec.ofNat 8 bytes.length⟩)⟩

theorem toyProvider_spec : DigestProviderSpec toyProvider () PlanFixtures.toyDigest := by
  intro bytes
  simp only [toyProvider, PlanFixtures.toyDigest, WP.spec_ok, Array.repeat_val, List.map_replicate, List.length_map]
  rfl

namespace empty_exact
open VerifiedDiff.EncodingFixtures.empty_exact
open VerifiedDiff.PlanPublicFixtures.empty
theorem finalized : encoding.encode toyProvider validated
    ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ out () ⦃ r buffer => absEncodeResult absEncoded r = .ok ⟨0, 144⟩ ∧
      buffer.val.map (·.val) = [86, 68, 80, 65, 84, 67, 72, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 0 165 ∧ EncodedPolicy .DpDeleteFirstV1 r ⦄ := by
  apply spec_mono (encode_refines toyProvider () PlanFixtures.toyDigest toyProvider_spec validated ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _, policy⟩
  have hs : Spec.Encoding.encode PlanFixtures.toyDigest Usize.max ⟨0, 0, 0, 0⟩ [] []
      [] (List.replicate 144 165) = (.ok ⟨0, 144⟩, [86, 68, 80, 65, 84, 67, 72, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 0 165) := by
    unfold Spec.Encoding.encode
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact ⟨(Prod.mk.inj (hr.trans hs)).1, (Prod.mk.inj (hr.trans hs)).2, policy⟩
end empty_exact

namespace empty_short
open VerifiedDiff.EncodingFixtures.empty_short
open VerifiedDiff.PlanPublicFixtures.empty
theorem finalized : encoding.encode toyProvider validated
    ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ out () ⦃ r buffer => absEncodeResult absEncoded r = .error .outputCapacity ∧
      buffer.val.map (·.val) = List.replicate 143 165 ∧ EncodedPolicy .DpDeleteFirstV1 r ⦄ := by
  apply spec_mono (encode_refines toyProvider () PlanFixtures.toyDigest toyProvider_spec validated ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _, policy⟩
  have hs : Spec.Encoding.encode PlanFixtures.toyDigest Usize.max ⟨0, 0, 0, 0⟩ [] []
      [] (List.replicate 143 165) = (.error .outputCapacity, List.replicate 143 165) := by
    unfold Spec.Encoding.encode
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact ⟨(Prod.mk.inj (hr.trans hs)).1, (Prod.mk.inj (hr.trans hs)).2, policy⟩
end empty_short

namespace empty_no_storage
open VerifiedDiff.EncodingFixtures.empty_no_storage
open VerifiedDiff.PlanPublicFixtures.empty
theorem finalized : encoding.encode toyProvider validated
    ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ out () ⦃ r buffer => absEncodeResult absEncoded r = .error .outputCapacity ∧
      buffer.val.map (·.val) = List.replicate 0 165 ∧ EncodedPolicy .DpDeleteFirstV1 r ⦄ := by
  apply spec_mono (encode_refines toyProvider () PlanFixtures.toyDigest toyProvider_spec validated ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _, policy⟩
  have hs : Spec.Encoding.encode PlanFixtures.toyDigest Usize.max ⟨0, 0, 0, 0⟩ [] []
      [] (List.replicate 0 165) = (.error .outputCapacity, List.replicate 0 165) := by
    unfold Spec.Encoding.encode
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact ⟨(Prod.mk.inj (hr.trans hs)).1, (Prod.mk.inj (hr.trans hs)).2, policy⟩
end empty_no_storage

namespace identity_exact
open VerifiedDiff.EncodingFixtures.identity_exact
open VerifiedDiff.PlanPublicFixtures.identity
theorem finalized : encoding.encode toyProvider validated
    ⟨3#usize, 3#usize, 1#usize, 9#usize⟩ out () ⦃ r buffer => absEncodeResult absEncoded r = .ok ⟨9, 153⟩ ∧
      buffer.val.map (·.val) = [86, 68, 80, 65, 84, 67, 72, 0, 1, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 3, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 0 165 ∧ EncodedPolicy .DpDeleteFirstV1 r ⦄ := by
  apply spec_mono (encode_refines toyProvider () PlanFixtures.toyDigest toyProvider_spec validated ⟨3#usize, 3#usize, 1#usize, 9#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _, policy⟩
  have hs : Spec.Encoding.encode PlanFixtures.toyDigest Usize.max ⟨3, 3, 1, 9⟩ [0, 1, 255] [0, 1, 255]
      [⟨.keep, 3⟩] (List.replicate 153 165) = (.ok ⟨9, 153⟩, [86, 68, 80, 65, 84, 67, 72, 0, 1, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 3, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 0 165) := by
    unfold Spec.Encoding.encode
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact ⟨(Prod.mk.inj (hr.trans hs)).1, (Prod.mk.inj (hr.trans hs)).2, policy⟩
end identity_exact

namespace insert_exact
open VerifiedDiff.EncodingFixtures.insert_exact
open VerifiedDiff.PlanPublicFixtures.insert_only
theorem finalized : encoding.encode toyProvider validated
    ⟨0#usize, 2#usize, 1#usize, 11#usize⟩ out () ⦃ r buffer => absEncodeResult absEncoded r = .ok ⟨11, 155⟩ ∧
      buffer.val.map (·.val) = [86, 68, 80, 65, 84, 67, 72, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 255] ++ List.replicate 0 165 ∧ EncodedPolicy .DpDeleteFirstV1 r ⦄ := by
  apply spec_mono (encode_refines toyProvider () PlanFixtures.toyDigest toyProvider_spec validated ⟨0#usize, 2#usize, 1#usize, 11#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _, policy⟩
  have hs : Spec.Encoding.encode PlanFixtures.toyDigest Usize.max ⟨0, 2, 1, 11⟩ [] [0, 255]
      [⟨.insert, 2⟩] (List.replicate 155 165) = (.ok ⟨11, 155⟩, [86, 68, 80, 65, 84, 67, 72, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 255] ++ List.replicate 0 165) := by
    unfold Spec.Encoding.encode
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact ⟨(Prod.mk.inj (hr.trans hs)).1, (Prod.mk.inj (hr.trans hs)).2, policy⟩
end insert_exact

namespace delete_exact
open VerifiedDiff.EncodingFixtures.delete_exact
open VerifiedDiff.PlanPublicFixtures.delete_only
theorem finalized : encoding.encode toyProvider validated
    ⟨2#usize, 0#usize, 1#usize, 9#usize⟩ out () ⦃ r buffer => absEncodeResult absEncoded r = .ok ⟨9, 153⟩ ∧
      buffer.val.map (·.val) = [86, 68, 80, 65, 84, 67, 72, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1, 2, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 0 165 ∧ EncodedPolicy .DpDeleteFirstV1 r ⦄ := by
  apply spec_mono (encode_refines toyProvider () PlanFixtures.toyDigest toyProvider_spec validated ⟨2#usize, 0#usize, 1#usize, 9#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _, policy⟩
  have hs : Spec.Encoding.encode PlanFixtures.toyDigest Usize.max ⟨2, 0, 1, 9⟩ [1, 2] []
      [⟨.delete, 2⟩] (List.replicate 153 165) = (.ok ⟨9, 153⟩, [86, 68, 80, 65, 84, 67, 72, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1, 2, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 0 165) := by
    unfold Spec.Encoding.encode
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact ⟨(Prod.mk.inj (hr.trans hs)).1, (Prod.mk.inj (hr.trans hs)).2, policy⟩
end delete_exact

namespace replacement_exact
open VerifiedDiff.EncodingFixtures.replacement_exact
open VerifiedDiff.PlanPublicFixtures.abc_axc
theorem finalized : encoding.encode toyProvider validated
    ⟨3#usize, 3#usize, 4#usize, 37#usize⟩ out () ⦃ r buffer => absEncodeResult absEncoded r = .ok ⟨37, 181⟩ ∧
      buffer.val.map (·.val) = [86, 68, 80, 65, 84, 67, 72, 0, 1, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 37, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 88, 0, 1, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 0 165 ∧ EncodedPolicy .DpDeleteFirstV1 r ⦄ := by
  apply spec_mono (encode_refines toyProvider () PlanFixtures.toyDigest toyProvider_spec validated ⟨3#usize, 3#usize, 4#usize, 37#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _, policy⟩
  have hs : Spec.Encoding.encode PlanFixtures.toyDigest Usize.max ⟨3, 3, 4, 37⟩ [65, 66, 67] [65, 88, 67]
      [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] (List.replicate 181 165) = (.ok ⟨37, 181⟩, [86, 68, 80, 65, 84, 67, 72, 0, 1, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 37, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 88, 0, 1, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 0 165) := by
    unfold Spec.Encoding.encode
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact ⟨(Prod.mk.inj (hr.trans hs)).1, (Prod.mk.inj (hr.trans hs)).2, policy⟩
end replacement_exact

namespace replacement_extra
open VerifiedDiff.EncodingFixtures.replacement_extra
open VerifiedDiff.PlanPublicFixtures.abc_axc
theorem finalized : encoding.encode toyProvider validated
    ⟨8#usize, 9#usize, 10#usize, 100#usize⟩ out () ⦃ r buffer => absEncodeResult absEncoded r = .ok ⟨37, 181⟩ ∧
      buffer.val.map (·.val) = [86, 68, 80, 65, 84, 67, 72, 0, 1, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 37, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 88, 0, 1, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 75 165 ∧ EncodedPolicy .DpDeleteFirstV1 r ⦄ := by
  apply spec_mono (encode_refines toyProvider () PlanFixtures.toyDigest toyProvider_spec validated ⟨8#usize, 9#usize, 10#usize, 100#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _, policy⟩
  have hs : Spec.Encoding.encode PlanFixtures.toyDigest Usize.max ⟨8, 9, 10, 100⟩ [65, 66, 67] [65, 88, 67]
      [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] (List.replicate 256 165) = (.ok ⟨37, 181⟩, [86, 68, 80, 65, 84, 67, 72, 0, 1, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 37, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 88, 0, 1, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 75 165) := by
    unfold Spec.Encoding.encode
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact ⟨(Prod.mk.inj (hr.trans hs)).1, (Prod.mk.inj (hr.trans hs)).2, policy⟩
end replacement_extra

namespace nonoptimal_allowed
open VerifiedDiff.EncodingFixtures.nonoptimal_allowed
open VerifiedDiff.PlanPublicFixtures.nonoptimal_identity
theorem finalized : encoding.encode toyProvider validated
    ⟨1#usize, 1#usize, 2#usize, 19#usize⟩ out () ⦃ r buffer => absEncodeResult absEncoded r = .ok ⟨19, 163⟩ ∧
      buffer.val.map (·.val) = [86, 68, 80, 65, 84, 67, 72, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 97] ++ List.replicate 0 165 ∧ EncodedPolicy .DpDeleteFirstV1 r ⦄ := by
  apply spec_mono (encode_refines toyProvider () PlanFixtures.toyDigest toyProvider_spec validated ⟨1#usize, 1#usize, 2#usize, 19#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _, policy⟩
  have hs : Spec.Encoding.encode PlanFixtures.toyDigest Usize.max ⟨1, 1, 2, 19⟩ [97] [97]
      [⟨.delete, 1⟩, ⟨.insert, 1⟩] (List.replicate 163 165) = (.ok ⟨19, 163⟩, [86, 68, 80, 65, 84, 67, 72, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 97] ++ List.replicate 0 165) := by
    unfold Spec.Encoding.encode
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact ⟨(Prod.mk.inj (hr.trans hs)).1, (Prod.mk.inj (hr.trans hs)).2, policy⟩
end nonoptimal_allowed

namespace insert_after_keep
open VerifiedDiff.EncodingFixtures.insert_after_keep
open VerifiedDiff.PlanPublicFixtures.insert_after_keep
theorem finalized : encoding.encode toyProvider validated
    ⟨2#usize, 4#usize, 2#usize, 20#usize⟩ out () ⦃ r buffer => absEncodeResult absEncoded r = .ok ⟨20, 164⟩ ∧
      buffer.val.map (·.val) = [86, 68, 80, 65, 84, 67, 72, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 99, 100] ++ List.replicate 0 165 ∧ EncodedPolicy .DpDeleteFirstV1 r ⦄ := by
  apply spec_mono (encode_refines toyProvider () PlanFixtures.toyDigest toyProvider_spec validated ⟨2#usize, 4#usize, 2#usize, 20#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _, policy⟩
  have hs : Spec.Encoding.encode PlanFixtures.toyDigest Usize.max ⟨2, 4, 2, 20⟩ [97, 98] [97, 98, 99, 100]
      [⟨.keep, 2⟩, ⟨.insert, 2⟩] (List.replicate 164 165) = (.ok ⟨20, 164⟩, [86, 68, 80, 65, 84, 67, 72, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 99, 100] ++ List.replicate 0 165) := by
    unfold Spec.Encoding.encode
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact ⟨(Prod.mk.inj (hr.trans hs)).1, (Prod.mk.inj (hr.trans hs)).2, policy⟩
end insert_after_keep

namespace source_limit
open VerifiedDiff.EncodingFixtures.source_limit
open VerifiedDiff.PlanPublicFixtures.abc_axc
theorem finalized : encoding.encode toyProvider validated
    ⟨2#usize, 3#usize, 4#usize, 37#usize⟩ out () ⦃ r buffer => absEncodeResult absEncoded r = .error .sourceLimit ∧
      buffer.val.map (·.val) = List.replicate 181 165 ∧ EncodedPolicy .DpDeleteFirstV1 r ⦄ := by
  apply spec_mono (encode_refines toyProvider () PlanFixtures.toyDigest toyProvider_spec validated ⟨2#usize, 3#usize, 4#usize, 37#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _, policy⟩
  have hs : Spec.Encoding.encode PlanFixtures.toyDigest Usize.max ⟨2, 3, 4, 37⟩ [65, 66, 67] [65, 88, 67]
      [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] (List.replicate 181 165) = (.error .sourceLimit, List.replicate 181 165) := by
    unfold Spec.Encoding.encode
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact ⟨(Prod.mk.inj (hr.trans hs)).1, (Prod.mk.inj (hr.trans hs)).2, policy⟩
end source_limit

namespace target_limit
open VerifiedDiff.EncodingFixtures.target_limit
open VerifiedDiff.PlanPublicFixtures.abc_axc
theorem finalized : encoding.encode toyProvider validated
    ⟨3#usize, 2#usize, 4#usize, 37#usize⟩ out () ⦃ r buffer => absEncodeResult absEncoded r = .error .targetLimit ∧
      buffer.val.map (·.val) = List.replicate 181 165 ∧ EncodedPolicy .DpDeleteFirstV1 r ⦄ := by
  apply spec_mono (encode_refines toyProvider () PlanFixtures.toyDigest toyProvider_spec validated ⟨3#usize, 2#usize, 4#usize, 37#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _, policy⟩
  have hs : Spec.Encoding.encode PlanFixtures.toyDigest Usize.max ⟨3, 2, 4, 37⟩ [65, 66, 67] [65, 88, 67]
      [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] (List.replicate 181 165) = (.error .targetLimit, List.replicate 181 165) := by
    unfold Spec.Encoding.encode
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact ⟨(Prod.mk.inj (hr.trans hs)).1, (Prod.mk.inj (hr.trans hs)).2, policy⟩
end target_limit

namespace operation_limit
open VerifiedDiff.EncodingFixtures.operation_limit
open VerifiedDiff.PlanPublicFixtures.abc_axc
theorem finalized : encoding.encode toyProvider validated
    ⟨3#usize, 3#usize, 3#usize, 37#usize⟩ out () ⦃ r buffer => absEncodeResult absEncoded r = .error .operationLimit ∧
      buffer.val.map (·.val) = List.replicate 181 165 ∧ EncodedPolicy .DpDeleteFirstV1 r ⦄ := by
  apply spec_mono (encode_refines toyProvider () PlanFixtures.toyDigest toyProvider_spec validated ⟨3#usize, 3#usize, 3#usize, 37#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _, policy⟩
  have hs : Spec.Encoding.encode PlanFixtures.toyDigest Usize.max ⟨3, 3, 3, 37⟩ [65, 66, 67] [65, 88, 67]
      [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] (List.replicate 181 165) = (.error .operationLimit, List.replicate 181 165) := by
    unfold Spec.Encoding.encode
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact ⟨(Prod.mk.inj (hr.trans hs)).1, (Prod.mk.inj (hr.trans hs)).2, policy⟩
end operation_limit

namespace payload_limit
open VerifiedDiff.EncodingFixtures.payload_limit
open VerifiedDiff.PlanPublicFixtures.abc_axc
theorem finalized : encoding.encode toyProvider validated
    ⟨3#usize, 3#usize, 4#usize, 36#usize⟩ out () ⦃ r buffer => absEncodeResult absEncoded r = .error .payloadLimit ∧
      buffer.val.map (·.val) = List.replicate 181 165 ∧ EncodedPolicy .DpDeleteFirstV1 r ⦄ := by
  apply spec_mono (encode_refines toyProvider () PlanFixtures.toyDigest toyProvider_spec validated ⟨3#usize, 3#usize, 4#usize, 36#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _, policy⟩
  have hs : Spec.Encoding.encode PlanFixtures.toyDigest Usize.max ⟨3, 3, 4, 36⟩ [65, 66, 67] [65, 88, 67]
      [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] (List.replicate 181 165) = (.error .payloadLimit, List.replicate 181 165) := by
    unfold Spec.Encoding.encode
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact ⟨(Prod.mk.inj (hr.trans hs)).1, (Prod.mk.inj (hr.trans hs)).2, policy⟩
end payload_limit

namespace capacity_short
open VerifiedDiff.EncodingFixtures.capacity_short
open VerifiedDiff.PlanPublicFixtures.abc_axc
theorem finalized : encoding.encode toyProvider validated
    ⟨3#usize, 3#usize, 4#usize, 37#usize⟩ out () ⦃ r buffer => absEncodeResult absEncoded r = .error .outputCapacity ∧
      buffer.val.map (·.val) = List.replicate 180 165 ∧ EncodedPolicy .DpDeleteFirstV1 r ⦄ := by
  apply spec_mono (encode_refines toyProvider () PlanFixtures.toyDigest toyProvider_spec validated ⟨3#usize, 3#usize, 4#usize, 37#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _, policy⟩
  have hs : Spec.Encoding.encode PlanFixtures.toyDigest Usize.max ⟨3, 3, 4, 37⟩ [65, 66, 67] [65, 88, 67]
      [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] (List.replicate 180 165) = (.error .outputCapacity, List.replicate 180 165) := by
    unfold Spec.Encoding.encode
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact ⟨(Prod.mk.inj (hr.trans hs)).1, (Prod.mk.inj (hr.trans hs)).2, policy⟩
end capacity_short

namespace source_first
open VerifiedDiff.EncodingFixtures.source_first
open VerifiedDiff.PlanPublicFixtures.abc_axc
theorem finalized : encoding.encode toyProvider validated
    ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ out () ⦃ r buffer => absEncodeResult absEncoded r = .error .sourceLimit ∧
      buffer.val.map (·.val) = List.replicate 0 165 ∧ EncodedPolicy .DpDeleteFirstV1 r ⦄ := by
  apply spec_mono (encode_refines toyProvider () PlanFixtures.toyDigest toyProvider_spec validated ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _, policy⟩
  have hs : Spec.Encoding.encode PlanFixtures.toyDigest Usize.max ⟨0, 0, 0, 0⟩ [65, 66, 67] [65, 88, 67]
      [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] (List.replicate 0 165) = (.error .sourceLimit, List.replicate 0 165) := by
    unfold Spec.Encoding.encode
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact ⟨(Prod.mk.inj (hr.trans hs)).1, (Prod.mk.inj (hr.trans hs)).2, policy⟩
end source_first

namespace target_before_operations
open VerifiedDiff.EncodingFixtures.target_before_operations
open VerifiedDiff.PlanPublicFixtures.abc_axc
theorem finalized : encoding.encode toyProvider validated
    ⟨3#usize, 0#usize, 0#usize, 0#usize⟩ out () ⦃ r buffer => absEncodeResult absEncoded r = .error .targetLimit ∧
      buffer.val.map (·.val) = List.replicate 0 165 ∧ EncodedPolicy .DpDeleteFirstV1 r ⦄ := by
  apply spec_mono (encode_refines toyProvider () PlanFixtures.toyDigest toyProvider_spec validated ⟨3#usize, 0#usize, 0#usize, 0#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _, policy⟩
  have hs : Spec.Encoding.encode PlanFixtures.toyDigest Usize.max ⟨3, 0, 0, 0⟩ [65, 66, 67] [65, 88, 67]
      [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] (List.replicate 0 165) = (.error .targetLimit, List.replicate 0 165) := by
    unfold Spec.Encoding.encode
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact ⟨(Prod.mk.inj (hr.trans hs)).1, (Prod.mk.inj (hr.trans hs)).2, policy⟩
end target_before_operations

namespace operations_before_payload
open VerifiedDiff.EncodingFixtures.operations_before_payload
open VerifiedDiff.PlanPublicFixtures.abc_axc
theorem finalized : encoding.encode toyProvider validated
    ⟨3#usize, 3#usize, 0#usize, 0#usize⟩ out () ⦃ r buffer => absEncodeResult absEncoded r = .error .operationLimit ∧
      buffer.val.map (·.val) = List.replicate 0 165 ∧ EncodedPolicy .DpDeleteFirstV1 r ⦄ := by
  apply spec_mono (encode_refines toyProvider () PlanFixtures.toyDigest toyProvider_spec validated ⟨3#usize, 3#usize, 0#usize, 0#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _, policy⟩
  have hs : Spec.Encoding.encode PlanFixtures.toyDigest Usize.max ⟨3, 3, 0, 0⟩ [65, 66, 67] [65, 88, 67]
      [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] (List.replicate 0 165) = (.error .operationLimit, List.replicate 0 165) := by
    unfold Spec.Encoding.encode
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact ⟨(Prod.mk.inj (hr.trans hs)).1, (Prod.mk.inj (hr.trans hs)).2, policy⟩
end operations_before_payload

namespace payload_before_capacity
open VerifiedDiff.EncodingFixtures.payload_before_capacity
open VerifiedDiff.PlanPublicFixtures.abc_axc
theorem finalized : encoding.encode toyProvider validated
    ⟨3#usize, 3#usize, 4#usize, 0#usize⟩ out () ⦃ r buffer => absEncodeResult absEncoded r = .error .payloadLimit ∧
      buffer.val.map (·.val) = List.replicate 0 165 ∧ EncodedPolicy .DpDeleteFirstV1 r ⦄ := by
  apply spec_mono (encode_refines toyProvider () PlanFixtures.toyDigest toyProvider_spec validated ⟨3#usize, 3#usize, 4#usize, 0#usize⟩ out valid)
  rintro ⟨r, buffer⟩ ⟨hr, _, policy⟩
  have hs : Spec.Encoding.encode PlanFixtures.toyDigest Usize.max ⟨3, 3, 4, 0⟩ [65, 66, 67] [65, 88, 67]
      [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] (List.replicate 0 165) = (.error .payloadLimit, List.replicate 0 165) := by
    unfold Spec.Encoding.encode
    simp only [List.length_cons, List.length_nil, List.length_replicate]
    rw [show Spec.Encoding.preflight _ _ _ _ _ _ = _ from outcome]
    try rfl
  simp [validated, source, target, spans, out, absLimits, absSpan, absKind] at hr
  exact ⟨(Prod.mk.inj (hr.trans hs)).1, (Prod.mk.inj (hr.trans hs)).2, policy⟩
end payload_before_capacity

end VerifiedDiff.FinalizedFixtures
