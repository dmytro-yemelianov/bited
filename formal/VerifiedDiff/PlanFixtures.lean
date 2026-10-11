-- Generated from conformance/plan.tsv by tools/fixtures.py.
import VerifiedDiff.Proofs.Plan

namespace VerifiedDiff.PlanFixtures
open VerifiedDiff.Spec

set_option maxRecDepth 100000

def toyDigest (bytes : List Nat) : List Nat := List.replicate 32 (bytes.length % 256)

theorem empty_outcome : Plan.check ([] : List Nat) [] [] = .ok () := by decide
theorem empty_valid : Plan.Valid ([] : List Nat) [] [] :=
  (Plan.check_ok_iff _ _ _).mp empty_outcome
theorem empty_literals : Plan.literals ([] : List Nat) [] = [] := by decide
theorem empty_payload : Vdp1.payload (Plan.literals [] []) [] = [] := by decide
theorem empty_reconstructs : meaning [] (edits (Plan.lower toyDigest [] [] []).literals (Plan.lower toyDigest [] [] []).spans) = some [] :=
  Plan.lower_meaning toyDigest empty_valid
theorem empty_header : (Plan.lower toyDigest [] [] []).header =
    ⟨0, 0, 0, 0,
      List.replicate 32 0, List.replicate 32 0,
      List.replicate 32 0⟩ := by decide
theorem empty_roundtrip : Vdp1.strictDecode toyDigest
    ⟨0, 0, 0, 0⟩ (Plan.lower toyDigest [] [] []).encode = .ok (Plan.lower toyDigest [] [] []) := by decide

theorem identity_outcome : Plan.check ([0, 1, 255] : List Nat) [0, 1, 255] [⟨.keep, 3⟩] = .ok () := by decide
theorem identity_valid : Plan.Valid ([0, 1, 255] : List Nat) [0, 1, 255] [⟨.keep, 3⟩] :=
  (Plan.check_ok_iff _ _ _).mp identity_outcome
theorem identity_literals : Plan.literals ([0, 1, 255] : List Nat) [⟨.keep, 3⟩] = [] := by decide
theorem identity_payload : Vdp1.payload (Plan.literals [0, 1, 255] [⟨.keep, 3⟩]) [⟨.keep, 3⟩] = [0, 3, 0, 0, 0, 0, 0, 0, 0] := by decide
theorem identity_reconstructs : meaning [0, 1, 255] (edits (Plan.lower toyDigest [0, 1, 255] [0, 1, 255] [⟨.keep, 3⟩]).literals (Plan.lower toyDigest [0, 1, 255] [0, 1, 255] [⟨.keep, 3⟩]).spans) = some [0, 1, 255] :=
  Plan.lower_meaning toyDigest identity_valid
theorem identity_header : (Plan.lower toyDigest [0, 1, 255] [0, 1, 255] [⟨.keep, 3⟩]).header =
    ⟨3, 3, 1, 9,
      List.replicate 32 3, List.replicate 32 3,
      List.replicate 32 9⟩ := by decide
theorem identity_roundtrip : Vdp1.strictDecode toyDigest
    ⟨3, 3, 1, 9⟩ (Plan.lower toyDigest [0, 1, 255] [0, 1, 255] [⟨.keep, 3⟩]).encode = .ok (Plan.lower toyDigest [0, 1, 255] [0, 1, 255] [⟨.keep, 3⟩]) := by decide

theorem insert_only_outcome : Plan.check ([] : List Nat) [0, 255] [⟨.insert, 2⟩] = .ok () := by decide
theorem insert_only_valid : Plan.Valid ([] : List Nat) [0, 255] [⟨.insert, 2⟩] :=
  (Plan.check_ok_iff _ _ _).mp insert_only_outcome
theorem insert_only_literals : Plan.literals ([0, 255] : List Nat) [⟨.insert, 2⟩] = [0, 255] := by decide
theorem insert_only_payload : Vdp1.payload (Plan.literals [0, 255] [⟨.insert, 2⟩]) [⟨.insert, 2⟩] = [2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 255] := by decide
theorem insert_only_reconstructs : meaning [] (edits (Plan.lower toyDigest [] [0, 255] [⟨.insert, 2⟩]).literals (Plan.lower toyDigest [] [0, 255] [⟨.insert, 2⟩]).spans) = some [0, 255] :=
  Plan.lower_meaning toyDigest insert_only_valid
theorem insert_only_header : (Plan.lower toyDigest [] [0, 255] [⟨.insert, 2⟩]).header =
    ⟨0, 2, 1, 11,
      List.replicate 32 0, List.replicate 32 2,
      List.replicate 32 11⟩ := by decide
theorem insert_only_roundtrip : Vdp1.strictDecode toyDigest
    ⟨0, 2, 1, 11⟩ (Plan.lower toyDigest [] [0, 255] [⟨.insert, 2⟩]).encode = .ok (Plan.lower toyDigest [] [0, 255] [⟨.insert, 2⟩]) := by decide

theorem delete_only_outcome : Plan.check ([1, 2] : List Nat) [] [⟨.delete, 2⟩] = .ok () := by decide
theorem delete_only_valid : Plan.Valid ([1, 2] : List Nat) [] [⟨.delete, 2⟩] :=
  (Plan.check_ok_iff _ _ _).mp delete_only_outcome
theorem delete_only_literals : Plan.literals ([] : List Nat) [⟨.delete, 2⟩] = [] := by decide
theorem delete_only_payload : Vdp1.payload (Plan.literals [] [⟨.delete, 2⟩]) [⟨.delete, 2⟩] = [1, 2, 0, 0, 0, 0, 0, 0, 0] := by decide
theorem delete_only_reconstructs : meaning [1, 2] (edits (Plan.lower toyDigest [1, 2] [] [⟨.delete, 2⟩]).literals (Plan.lower toyDigest [1, 2] [] [⟨.delete, 2⟩]).spans) = some [] :=
  Plan.lower_meaning toyDigest delete_only_valid
theorem delete_only_header : (Plan.lower toyDigest [1, 2] [] [⟨.delete, 2⟩]).header =
    ⟨2, 0, 1, 9,
      List.replicate 32 2, List.replicate 32 0,
      List.replicate 32 9⟩ := by decide
theorem delete_only_roundtrip : Vdp1.strictDecode toyDigest
    ⟨2, 0, 1, 9⟩ (Plan.lower toyDigest [1, 2] [] [⟨.delete, 2⟩]).encode = .ok (Plan.lower toyDigest [1, 2] [] [⟨.delete, 2⟩]) := by decide

theorem abc_axc_outcome : Plan.check ([65, 66, 67] : List Nat) [65, 88, 67] [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] = .ok () := by decide
theorem abc_axc_valid : Plan.Valid ([65, 66, 67] : List Nat) [65, 88, 67] [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] :=
  (Plan.check_ok_iff _ _ _).mp abc_axc_outcome
theorem abc_axc_literals : Plan.literals ([65, 88, 67] : List Nat) [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] = [88] := by decide
theorem abc_axc_payload : Vdp1.payload (Plan.literals [65, 88, 67] [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩]) [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] = [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 88, 0, 1, 0, 0, 0, 0, 0, 0, 0] := by decide
theorem abc_axc_reconstructs : meaning [65, 66, 67] (edits (Plan.lower toyDigest [65, 66, 67] [65, 88, 67] [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩]).literals (Plan.lower toyDigest [65, 66, 67] [65, 88, 67] [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩]).spans) = some [65, 88, 67] :=
  Plan.lower_meaning toyDigest abc_axc_valid
theorem abc_axc_header : (Plan.lower toyDigest [65, 66, 67] [65, 88, 67] [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩]).header =
    ⟨3, 3, 4, 37,
      List.replicate 32 3, List.replicate 32 3,
      List.replicate 32 37⟩ := by decide
theorem abc_axc_roundtrip : Vdp1.strictDecode toyDigest
    ⟨3, 3, 4, 37⟩ (Plan.lower toyDigest [65, 66, 67] [65, 88, 67] [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩]).encode = .ok (Plan.lower toyDigest [65, 66, 67] [65, 88, 67] [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩]) := by decide

theorem nonoptimal_identity_outcome : Plan.check ([97] : List Nat) [97] [⟨.delete, 1⟩, ⟨.insert, 1⟩] = .ok () := by decide
theorem nonoptimal_identity_valid : Plan.Valid ([97] : List Nat) [97] [⟨.delete, 1⟩, ⟨.insert, 1⟩] :=
  (Plan.check_ok_iff _ _ _).mp nonoptimal_identity_outcome
theorem nonoptimal_identity_literals : Plan.literals ([97] : List Nat) [⟨.delete, 1⟩, ⟨.insert, 1⟩] = [97] := by decide
theorem nonoptimal_identity_payload : Vdp1.payload (Plan.literals [97] [⟨.delete, 1⟩, ⟨.insert, 1⟩]) [⟨.delete, 1⟩, ⟨.insert, 1⟩] = [1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 97] := by decide
theorem nonoptimal_identity_reconstructs : meaning [97] (edits (Plan.lower toyDigest [97] [97] [⟨.delete, 1⟩, ⟨.insert, 1⟩]).literals (Plan.lower toyDigest [97] [97] [⟨.delete, 1⟩, ⟨.insert, 1⟩]).spans) = some [97] :=
  Plan.lower_meaning toyDigest nonoptimal_identity_valid
theorem nonoptimal_identity_header : (Plan.lower toyDigest [97] [97] [⟨.delete, 1⟩, ⟨.insert, 1⟩]).header =
    ⟨1, 1, 2, 19,
      List.replicate 32 1, List.replicate 32 1,
      List.replicate 32 19⟩ := by decide
theorem nonoptimal_identity_roundtrip : Vdp1.strictDecode toyDigest
    ⟨1, 1, 2, 19⟩ (Plan.lower toyDigest [97] [97] [⟨.delete, 1⟩, ⟨.insert, 1⟩]).encode = .ok (Plan.lower toyDigest [97] [97] [⟨.delete, 1⟩, ⟨.insert, 1⟩]) := by decide

theorem insert_after_keep_outcome : Plan.check ([97, 98] : List Nat) [97, 98, 99, 100] [⟨.keep, 2⟩, ⟨.insert, 2⟩] = .ok () := by decide
theorem insert_after_keep_valid : Plan.Valid ([97, 98] : List Nat) [97, 98, 99, 100] [⟨.keep, 2⟩, ⟨.insert, 2⟩] :=
  (Plan.check_ok_iff _ _ _).mp insert_after_keep_outcome
theorem insert_after_keep_literals : Plan.literals ([97, 98, 99, 100] : List Nat) [⟨.keep, 2⟩, ⟨.insert, 2⟩] = [99, 100] := by decide
theorem insert_after_keep_payload : Vdp1.payload (Plan.literals [97, 98, 99, 100] [⟨.keep, 2⟩, ⟨.insert, 2⟩]) [⟨.keep, 2⟩, ⟨.insert, 2⟩] = [0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 99, 100] := by decide
theorem insert_after_keep_reconstructs : meaning [97, 98] (edits (Plan.lower toyDigest [97, 98] [97, 98, 99, 100] [⟨.keep, 2⟩, ⟨.insert, 2⟩]).literals (Plan.lower toyDigest [97, 98] [97, 98, 99, 100] [⟨.keep, 2⟩, ⟨.insert, 2⟩]).spans) = some [97, 98, 99, 100] :=
  Plan.lower_meaning toyDigest insert_after_keep_valid
theorem insert_after_keep_header : (Plan.lower toyDigest [97, 98] [97, 98, 99, 100] [⟨.keep, 2⟩, ⟨.insert, 2⟩]).header =
    ⟨2, 4, 2, 20,
      List.replicate 32 2, List.replicate 32 4,
      List.replicate 32 20⟩ := by decide
theorem insert_after_keep_roundtrip : Vdp1.strictDecode toyDigest
    ⟨2, 4, 2, 20⟩ (Plan.lower toyDigest [97, 98] [97, 98, 99, 100] [⟨.keep, 2⟩, ⟨.insert, 2⟩]).encode = .ok (Plan.lower toyDigest [97, 98] [97, 98, 99, 100] [⟨.keep, 2⟩, ⟨.insert, 2⟩]) := by decide

theorem zero_keep_outcome : Plan.check ([] : List Nat) [] [⟨.keep, 0⟩] = .error .zeroLength := by decide

theorem zero_delete_outcome : Plan.check ([] : List Nat) [] [⟨.delete, 0⟩] = .error .zeroLength := by decide

theorem zero_insert_outcome : Plan.check ([] : List Nat) [] [⟨.insert, 0⟩] = .error .zeroLength := by decide

theorem zero_before_adjacency_outcome : Plan.check ([97] : List Nat) [97] [⟨.keep, 1⟩, ⟨.keep, 0⟩] = .error .zeroLength := by decide

theorem adjacency_before_bounds_outcome : Plan.check ([97] : List Nat) [97] [⟨.keep, 1⟩, ⟨.keep, 1⟩] = .error .adjacentKind := by decide

theorem adjacent_deletes_outcome : Plan.check ([97, 98] : List Nat) [] [⟨.delete, 1⟩, ⟨.delete, 1⟩] = .error .adjacentKind := by decide

theorem adjacent_inserts_outcome : Plan.check ([] : List Nat) [97, 98] [⟨.insert, 1⟩, ⟨.insert, 1⟩] = .error .adjacentKind := by decide

theorem keep_source_overrun_outcome : Plan.check ([] : List Nat) [97] [⟨.keep, 1⟩] = .error .sourceOverrun := by decide

theorem keep_target_overrun_outcome : Plan.check ([97] : List Nat) [] [⟨.keep, 1⟩] = .error .targetOverrun := by decide

theorem source_before_target_outcome : Plan.check ([] : List Nat) [] [⟨.keep, 1⟩] = .error .sourceOverrun := by decide

theorem delete_overrun_outcome : Plan.check ([97] : List Nat) [] [⟨.delete, 2⟩] = .error .sourceOverrun := by decide

theorem insert_truncation_outcome : Plan.check ([] : List Nat) [97] [⟨.insert, 2⟩] = .error .targetOverrun := by decide

theorem insert_huge_outcome : Plan.check ([] : List Nat) [97] [⟨.insert, 18446744073709551615⟩] = .error .targetOverrun := by decide

theorem keep_mismatch_outcome : Plan.check ([97, 98] : List Nat) [98, 97] [⟨.keep, 2⟩] = .error .unequalKeep := by decide

theorem target_bounds_before_comparison_outcome : Plan.check ([97, 98] : List Nat) [99] [⟨.keep, 2⟩] = .error .targetOverrun := by decide

theorem earlier_mismatch_before_later_zero_outcome : Plan.check ([97, 98] : List Nat) [99, 98] [⟨.keep, 1⟩, ⟨.insert, 0⟩] = .error .unequalKeep := by decide

theorem source_remainder_outcome : Plan.check ([97, 98] : List Nat) [97] [⟨.keep, 1⟩] = .error .sourceRemainder := by decide

theorem target_remainder_outcome : Plan.check ([97] : List Nat) [97, 98] [⟨.keep, 1⟩] = .error .targetRemainder := by decide

theorem source_before_target_remainder_outcome : Plan.check ([97] : List Nat) [98] [] = .error .sourceRemainder := by decide

-- This accepted plan costs two, although keeping the byte costs zero.
theorem acceptance_is_not_optimality :
    cost (planEdits [97] [⟨.delete, 1⟩, ⟨.insert, 1⟩]) = 2 ∧
    meaning [97] [.keep 1] = some [97] ∧
    cost ([.keep 1] : List (Edit Nat)) = 0 := by decide

end VerifiedDiff.PlanFixtures
