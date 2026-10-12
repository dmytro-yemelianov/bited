-- Generated from conformance/vdp1.tsv by tools/fixtures.py.
import VerifiedDiff.Public

open Aeneas Aeneas.Std Result WP VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust
open VerifiedDiff VerifiedDiff.Refinement

set_option maxRecDepth 100000

namespace VerifiedDiff.Vdp1PublicFixtures.axc
def source : Slice U8 := Slice.from (List.replicate 3 65#u8) (by scalar_tac)
def patch : Slice U8 := Slice.from [86#u8, 68#u8, 80#u8, 65#u8, 84#u8, 67#u8, 72#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 4#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 37#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8, 8#u8, 9#u8, 10#u8, 11#u8, 12#u8, 13#u8, 14#u8, 15#u8, 16#u8, 17#u8, 18#u8, 19#u8, 20#u8, 21#u8, 22#u8, 23#u8, 24#u8, 25#u8, 26#u8, 27#u8, 28#u8, 29#u8, 30#u8, 31#u8, 32#u8, 33#u8, 34#u8, 35#u8, 36#u8, 37#u8, 38#u8, 39#u8, 40#u8, 41#u8, 42#u8, 43#u8, 44#u8, 45#u8, 46#u8, 47#u8, 48#u8, 49#u8, 50#u8, 51#u8, 52#u8, 53#u8, 54#u8, 55#u8, 56#u8, 57#u8, 58#u8, 59#u8, 60#u8, 61#u8, 62#u8, 63#u8, 64#u8, 65#u8, 66#u8, 67#u8, 68#u8, 69#u8, 70#u8, 71#u8, 72#u8, 73#u8, 74#u8, 75#u8, 76#u8, 77#u8, 78#u8, 79#u8, 80#u8, 81#u8, 82#u8, 83#u8, 84#u8, 85#u8, 86#u8, 87#u8, 88#u8, 89#u8, 90#u8, 91#u8, 92#u8, 93#u8, 94#u8, 95#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 2#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 88#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by scalar_tac)
def out : Slice U8 := Slice.from (List.replicate 3 204#u8) (by scalar_tac)
def limits : vdiff_contracts.vdp1.Limits := ⟨100#usize, 100#usize, 100#usize, 1000#usize⟩
def doc : Spec.Vdp1.Document := ⟨⟨3, 3, 4, 37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63], [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]⟩, [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩], [88]⟩
theorem decodes : Spec.Vdp1.decode (absLimits limits) (patch.val.map (·.val)) = .ok doc := by
  decide
theorem success : vdp1.apply_patch source patch out limits ⦃ r out' => ∃ target : List Nat,
    Spec.meaning (source.val.map (·.val)) (Spec.edits doc.literals doc.spans) = some target ∧
    (∃ n : Usize, r = .Ok n ∧ n.val = target.length) ∧
    out'.val.map (·.val) = target ++ (out.val.map (·.val)).drop target.length ⦄ :=
  apply_patch_success source patch out limits doc
  (Spec.Vdp1.decode_sound (u8_bytes_lt patch.val) decodes).1
  (Spec.Vdp1.decode_sound (u8_bytes_lt patch.val) decodes).2
  (by decide) (by decide)
end VerifiedDiff.Vdp1PublicFixtures.axc

namespace VerifiedDiff.Vdp1PublicFixtures.empty
def source : Slice U8 := Slice.from (List.replicate 0 65#u8) (by scalar_tac)
def patch : Slice U8 := Slice.from [86#u8, 68#u8, 80#u8, 65#u8, 84#u8, 67#u8, 72#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8, 8#u8, 9#u8, 10#u8, 11#u8, 12#u8, 13#u8, 14#u8, 15#u8, 16#u8, 17#u8, 18#u8, 19#u8, 20#u8, 21#u8, 22#u8, 23#u8, 24#u8, 25#u8, 26#u8, 27#u8, 28#u8, 29#u8, 30#u8, 31#u8, 32#u8, 33#u8, 34#u8, 35#u8, 36#u8, 37#u8, 38#u8, 39#u8, 40#u8, 41#u8, 42#u8, 43#u8, 44#u8, 45#u8, 46#u8, 47#u8, 48#u8, 49#u8, 50#u8, 51#u8, 52#u8, 53#u8, 54#u8, 55#u8, 56#u8, 57#u8, 58#u8, 59#u8, 60#u8, 61#u8, 62#u8, 63#u8, 64#u8, 65#u8, 66#u8, 67#u8, 68#u8, 69#u8, 70#u8, 71#u8, 72#u8, 73#u8, 74#u8, 75#u8, 76#u8, 77#u8, 78#u8, 79#u8, 80#u8, 81#u8, 82#u8, 83#u8, 84#u8, 85#u8, 86#u8, 87#u8, 88#u8, 89#u8, 90#u8, 91#u8, 92#u8, 93#u8, 94#u8, 95#u8] (by scalar_tac)
def out : Slice U8 := Slice.from (List.replicate 0 204#u8) (by scalar_tac)
def limits : vdiff_contracts.vdp1.Limits := ⟨100#usize, 100#usize, 100#usize, 1000#usize⟩
def doc : Spec.Vdp1.Document := ⟨⟨0, 0, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63], [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]⟩, [], []⟩
theorem decodes : Spec.Vdp1.decode (absLimits limits) (patch.val.map (·.val)) = .ok doc := by
  decide
theorem success : vdp1.apply_patch source patch out limits ⦃ r out' => ∃ target : List Nat,
    Spec.meaning (source.val.map (·.val)) (Spec.edits doc.literals doc.spans) = some target ∧
    (∃ n : Usize, r = .Ok n ∧ n.val = target.length) ∧
    out'.val.map (·.val) = target ++ (out.val.map (·.val)).drop target.length ⦄ :=
  apply_patch_success source patch out limits doc
  (Spec.Vdp1.decode_sound (u8_bytes_lt patch.val) decodes).1
  (Spec.Vdp1.decode_sound (u8_bytes_lt patch.val) decodes).2
  (by decide) (by decide)
end VerifiedDiff.Vdp1PublicFixtures.empty

namespace VerifiedDiff.Vdp1PublicFixtures.identity
def source : Slice U8 := Slice.from (List.replicate 3 65#u8) (by scalar_tac)
def patch : Slice U8 := Slice.from [86#u8, 68#u8, 80#u8, 65#u8, 84#u8, 67#u8, 72#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 9#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8, 8#u8, 9#u8, 10#u8, 11#u8, 12#u8, 13#u8, 14#u8, 15#u8, 16#u8, 17#u8, 18#u8, 19#u8, 20#u8, 21#u8, 22#u8, 23#u8, 24#u8, 25#u8, 26#u8, 27#u8, 28#u8, 29#u8, 30#u8, 31#u8, 32#u8, 33#u8, 34#u8, 35#u8, 36#u8, 37#u8, 38#u8, 39#u8, 40#u8, 41#u8, 42#u8, 43#u8, 44#u8, 45#u8, 46#u8, 47#u8, 48#u8, 49#u8, 50#u8, 51#u8, 52#u8, 53#u8, 54#u8, 55#u8, 56#u8, 57#u8, 58#u8, 59#u8, 60#u8, 61#u8, 62#u8, 63#u8, 64#u8, 65#u8, 66#u8, 67#u8, 68#u8, 69#u8, 70#u8, 71#u8, 72#u8, 73#u8, 74#u8, 75#u8, 76#u8, 77#u8, 78#u8, 79#u8, 80#u8, 81#u8, 82#u8, 83#u8, 84#u8, 85#u8, 86#u8, 87#u8, 88#u8, 89#u8, 90#u8, 91#u8, 92#u8, 93#u8, 94#u8, 95#u8, 0#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by scalar_tac)
def out : Slice U8 := Slice.from (List.replicate 3 204#u8) (by scalar_tac)
def limits : vdiff_contracts.vdp1.Limits := ⟨100#usize, 100#usize, 100#usize, 1000#usize⟩
def doc : Spec.Vdp1.Document := ⟨⟨3, 3, 1, 9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63], [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]⟩, [⟨.keep, 3⟩], []⟩
theorem decodes : Spec.Vdp1.decode (absLimits limits) (patch.val.map (·.val)) = .ok doc := by
  decide
theorem success : vdp1.apply_patch source patch out limits ⦃ r out' => ∃ target : List Nat,
    Spec.meaning (source.val.map (·.val)) (Spec.edits doc.literals doc.spans) = some target ∧
    (∃ n : Usize, r = .Ok n ∧ n.val = target.length) ∧
    out'.val.map (·.val) = target ++ (out.val.map (·.val)).drop target.length ⦄ :=
  apply_patch_success source patch out limits doc
  (Spec.Vdp1.decode_sound (u8_bytes_lt patch.val) decodes).1
  (Spec.Vdp1.decode_sound (u8_bytes_lt patch.val) decodes).2
  (by decide) (by decide)
end VerifiedDiff.Vdp1PublicFixtures.identity

namespace VerifiedDiff.Vdp1PublicFixtures.insert_only
def source : Slice U8 := Slice.from (List.replicate 0 65#u8) (by scalar_tac)
def patch : Slice U8 := Slice.from [86#u8, 68#u8, 80#u8, 65#u8, 84#u8, 67#u8, 72#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 12#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8, 8#u8, 9#u8, 10#u8, 11#u8, 12#u8, 13#u8, 14#u8, 15#u8, 16#u8, 17#u8, 18#u8, 19#u8, 20#u8, 21#u8, 22#u8, 23#u8, 24#u8, 25#u8, 26#u8, 27#u8, 28#u8, 29#u8, 30#u8, 31#u8, 32#u8, 33#u8, 34#u8, 35#u8, 36#u8, 37#u8, 38#u8, 39#u8, 40#u8, 41#u8, 42#u8, 43#u8, 44#u8, 45#u8, 46#u8, 47#u8, 48#u8, 49#u8, 50#u8, 51#u8, 52#u8, 53#u8, 54#u8, 55#u8, 56#u8, 57#u8, 58#u8, 59#u8, 60#u8, 61#u8, 62#u8, 63#u8, 64#u8, 65#u8, 66#u8, 67#u8, 68#u8, 69#u8, 70#u8, 71#u8, 72#u8, 73#u8, 74#u8, 75#u8, 76#u8, 77#u8, 78#u8, 79#u8, 80#u8, 81#u8, 82#u8, 83#u8, 84#u8, 85#u8, 86#u8, 87#u8, 88#u8, 89#u8, 90#u8, 91#u8, 92#u8, 93#u8, 94#u8, 95#u8, 2#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 97#u8, 98#u8, 99#u8] (by scalar_tac)
def out : Slice U8 := Slice.from (List.replicate 3 204#u8) (by scalar_tac)
def limits : vdiff_contracts.vdp1.Limits := ⟨100#usize, 100#usize, 100#usize, 1000#usize⟩
def doc : Spec.Vdp1.Document := ⟨⟨0, 3, 1, 12, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63], [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]⟩, [⟨.insert, 3⟩], [97, 98, 99]⟩
theorem decodes : Spec.Vdp1.decode (absLimits limits) (patch.val.map (·.val)) = .ok doc := by
  decide
theorem success : vdp1.apply_patch source patch out limits ⦃ r out' => ∃ target : List Nat,
    Spec.meaning (source.val.map (·.val)) (Spec.edits doc.literals doc.spans) = some target ∧
    (∃ n : Usize, r = .Ok n ∧ n.val = target.length) ∧
    out'.val.map (·.val) = target ++ (out.val.map (·.val)).drop target.length ⦄ :=
  apply_patch_success source patch out limits doc
  (Spec.Vdp1.decode_sound (u8_bytes_lt patch.val) decodes).1
  (Spec.Vdp1.decode_sound (u8_bytes_lt patch.val) decodes).2
  (by decide) (by decide)
end VerifiedDiff.Vdp1PublicFixtures.insert_only

namespace VerifiedDiff.Vdp1PublicFixtures.delete_only
def source : Slice U8 := Slice.from (List.replicate 2 65#u8) (by scalar_tac)
def patch : Slice U8 := Slice.from [86#u8, 68#u8, 80#u8, 65#u8, 84#u8, 67#u8, 72#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 9#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8, 8#u8, 9#u8, 10#u8, 11#u8, 12#u8, 13#u8, 14#u8, 15#u8, 16#u8, 17#u8, 18#u8, 19#u8, 20#u8, 21#u8, 22#u8, 23#u8, 24#u8, 25#u8, 26#u8, 27#u8, 28#u8, 29#u8, 30#u8, 31#u8, 32#u8, 33#u8, 34#u8, 35#u8, 36#u8, 37#u8, 38#u8, 39#u8, 40#u8, 41#u8, 42#u8, 43#u8, 44#u8, 45#u8, 46#u8, 47#u8, 48#u8, 49#u8, 50#u8, 51#u8, 52#u8, 53#u8, 54#u8, 55#u8, 56#u8, 57#u8, 58#u8, 59#u8, 60#u8, 61#u8, 62#u8, 63#u8, 64#u8, 65#u8, 66#u8, 67#u8, 68#u8, 69#u8, 70#u8, 71#u8, 72#u8, 73#u8, 74#u8, 75#u8, 76#u8, 77#u8, 78#u8, 79#u8, 80#u8, 81#u8, 82#u8, 83#u8, 84#u8, 85#u8, 86#u8, 87#u8, 88#u8, 89#u8, 90#u8, 91#u8, 92#u8, 93#u8, 94#u8, 95#u8, 1#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by scalar_tac)
def out : Slice U8 := Slice.from (List.replicate 0 204#u8) (by scalar_tac)
def limits : vdiff_contracts.vdp1.Limits := ⟨100#usize, 100#usize, 100#usize, 1000#usize⟩
def doc : Spec.Vdp1.Document := ⟨⟨2, 0, 1, 9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63], [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]⟩, [⟨.delete, 2⟩], []⟩
theorem decodes : Spec.Vdp1.decode (absLimits limits) (patch.val.map (·.val)) = .ok doc := by
  decide
theorem success : vdp1.apply_patch source patch out limits ⦃ r out' => ∃ target : List Nat,
    Spec.meaning (source.val.map (·.val)) (Spec.edits doc.literals doc.spans) = some target ∧
    (∃ n : Usize, r = .Ok n ∧ n.val = target.length) ∧
    out'.val.map (·.val) = target ++ (out.val.map (·.val)).drop target.length ⦄ :=
  apply_patch_success source patch out limits doc
  (Spec.Vdp1.decode_sound (u8_bytes_lt patch.val) decodes).1
  (Spec.Vdp1.decode_sound (u8_bytes_lt patch.val) decodes).2
  (by decide) (by decide)
end VerifiedDiff.Vdp1PublicFixtures.delete_only

namespace VerifiedDiff.Vdp1PublicFixtures.replace_both_orders
def source : Slice U8 := Slice.from (List.replicate 3 65#u8) (by scalar_tac)
def patch : Slice U8 := Slice.from [86#u8, 68#u8, 80#u8, 65#u8, 84#u8, 67#u8, 72#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 5#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 47#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8, 8#u8, 9#u8, 10#u8, 11#u8, 12#u8, 13#u8, 14#u8, 15#u8, 16#u8, 17#u8, 18#u8, 19#u8, 20#u8, 21#u8, 22#u8, 23#u8, 24#u8, 25#u8, 26#u8, 27#u8, 28#u8, 29#u8, 30#u8, 31#u8, 32#u8, 33#u8, 34#u8, 35#u8, 36#u8, 37#u8, 38#u8, 39#u8, 40#u8, 41#u8, 42#u8, 43#u8, 44#u8, 45#u8, 46#u8, 47#u8, 48#u8, 49#u8, 50#u8, 51#u8, 52#u8, 53#u8, 54#u8, 55#u8, 56#u8, 57#u8, 58#u8, 59#u8, 60#u8, 61#u8, 62#u8, 63#u8, 64#u8, 65#u8, 66#u8, 67#u8, 68#u8, 69#u8, 70#u8, 71#u8, 72#u8, 73#u8, 74#u8, 75#u8, 76#u8, 77#u8, 78#u8, 79#u8, 80#u8, 81#u8, 82#u8, 83#u8, 84#u8, 85#u8, 86#u8, 87#u8, 88#u8, 89#u8, 90#u8, 91#u8, 92#u8, 93#u8, 94#u8, 95#u8, 1#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 2#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 120#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 2#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 121#u8, 1#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by scalar_tac)
def out : Slice U8 := Slice.from (List.replicate 3 204#u8) (by scalar_tac)
def limits : vdiff_contracts.vdp1.Limits := ⟨100#usize, 100#usize, 100#usize, 1000#usize⟩
def doc : Spec.Vdp1.Document := ⟨⟨3, 3, 5, 47, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63], [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]⟩, [⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩, ⟨.insert, 1⟩, ⟨.delete, 1⟩], [120, 121]⟩
theorem decodes : Spec.Vdp1.decode (absLimits limits) (patch.val.map (·.val)) = .ok doc := by
  decide
theorem success : vdp1.apply_patch source patch out limits ⦃ r out' => ∃ target : List Nat,
    Spec.meaning (source.val.map (·.val)) (Spec.edits doc.literals doc.spans) = some target ∧
    (∃ n : Usize, r = .Ok n ∧ n.val = target.length) ∧
    out'.val.map (·.val) = target ++ (out.val.map (·.val)).drop target.length ⦄ :=
  apply_patch_success source patch out limits doc
  (Spec.Vdp1.decode_sound (u8_bytes_lt patch.val) decodes).1
  (Spec.Vdp1.decode_sound (u8_bytes_lt patch.val) decodes).2
  (by decide) (by decide)
end VerifiedDiff.Vdp1PublicFixtures.replace_both_orders

namespace VerifiedDiff.Vdp1PublicFixtures.limits_exact
def source : Slice U8 := Slice.from (List.replicate 3 65#u8) (by scalar_tac)
def patch : Slice U8 := Slice.from [86#u8, 68#u8, 80#u8, 65#u8, 84#u8, 67#u8, 72#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 4#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 37#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8, 8#u8, 9#u8, 10#u8, 11#u8, 12#u8, 13#u8, 14#u8, 15#u8, 16#u8, 17#u8, 18#u8, 19#u8, 20#u8, 21#u8, 22#u8, 23#u8, 24#u8, 25#u8, 26#u8, 27#u8, 28#u8, 29#u8, 30#u8, 31#u8, 32#u8, 33#u8, 34#u8, 35#u8, 36#u8, 37#u8, 38#u8, 39#u8, 40#u8, 41#u8, 42#u8, 43#u8, 44#u8, 45#u8, 46#u8, 47#u8, 48#u8, 49#u8, 50#u8, 51#u8, 52#u8, 53#u8, 54#u8, 55#u8, 56#u8, 57#u8, 58#u8, 59#u8, 60#u8, 61#u8, 62#u8, 63#u8, 64#u8, 65#u8, 66#u8, 67#u8, 68#u8, 69#u8, 70#u8, 71#u8, 72#u8, 73#u8, 74#u8, 75#u8, 76#u8, 77#u8, 78#u8, 79#u8, 80#u8, 81#u8, 82#u8, 83#u8, 84#u8, 85#u8, 86#u8, 87#u8, 88#u8, 89#u8, 90#u8, 91#u8, 92#u8, 93#u8, 94#u8, 95#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 2#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 88#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by scalar_tac)
def out : Slice U8 := Slice.from (List.replicate 3 204#u8) (by scalar_tac)
def limits : vdiff_contracts.vdp1.Limits := ⟨3#usize, 3#usize, 4#usize, 37#usize⟩
def doc : Spec.Vdp1.Document := ⟨⟨3, 3, 4, 37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63], [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]⟩, [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩], [88]⟩
theorem decodes : Spec.Vdp1.decode (absLimits limits) (patch.val.map (·.val)) = .ok doc := by
  decide
theorem success : vdp1.apply_patch source patch out limits ⦃ r out' => ∃ target : List Nat,
    Spec.meaning (source.val.map (·.val)) (Spec.edits doc.literals doc.spans) = some target ∧
    (∃ n : Usize, r = .Ok n ∧ n.val = target.length) ∧
    out'.val.map (·.val) = target ++ (out.val.map (·.val)).drop target.length ⦄ :=
  apply_patch_success source patch out limits doc
  (Spec.Vdp1.decode_sound (u8_bytes_lt patch.val) decodes).1
  (Spec.Vdp1.decode_sound (u8_bytes_lt patch.val) decodes).2
  (by decide) (by decide)
end VerifiedDiff.Vdp1PublicFixtures.limits_exact
