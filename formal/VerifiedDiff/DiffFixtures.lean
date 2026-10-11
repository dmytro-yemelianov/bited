-- Generated from conformance/diff.tsv by tools/fixtures.py.
import VerifiedDiff.Spec.Diff

namespace VerifiedDiff.DiffFixtures
open VerifiedDiff.Spec

theorem empty : diff ([] : List Nat) [] = [] := by decide

theorem identity : diff ([65, 66, 67] : List Nat) [65, 66, 67] = [⟨.keep, 3⟩] := by decide

theorem insert_only : diff ([] : List Nat) [65, 66, 67] = [⟨.insert, 3⟩] := by decide

theorem delete_only : diff ([65, 66, 67] : List Nat) [] = [⟨.delete, 3⟩] := by decide

theorem axc : diff ([65, 66, 67] : List Nat) [65, 88, 67] = [⟨.keep, 1⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩] := by decide

theorem ab_bb : diff ([97, 98] : List Nat) [98, 98] = [⟨.delete, 1⟩, ⟨.keep, 1⟩, ⟨.insert, 1⟩] := by decide

theorem replace_all : diff ([65, 66] : List Nat) [88, 89] = [⟨.delete, 2⟩, ⟨.insert, 2⟩] := by decide

theorem trim_suffix : diff ([97, 98, 99] : List Nat) [97, 98] = [⟨.keep, 2⟩, ⟨.delete, 1⟩] := by decide

theorem extend_suffix : diff ([97, 98] : List Nat) [97, 98, 99] = [⟨.keep, 2⟩, ⟨.insert, 1⟩] := by decide

theorem trim_prefix : diff ([97, 98, 99] : List Nat) [98, 99] = [⟨.delete, 1⟩, ⟨.keep, 2⟩] := by decide

theorem extend_prefix : diff ([98, 99] : List Nat) [97, 98, 99] = [⟨.insert, 1⟩, ⟨.keep, 2⟩] := by decide

theorem swap : diff ([97, 98] : List Nat) [98, 97] = [⟨.delete, 1⟩, ⟨.keep, 1⟩, ⟨.insert, 1⟩] := by decide

theorem repeated_shrink : diff ([97, 97, 97, 97] : List Nat) [97, 97] = [⟨.keep, 2⟩, ⟨.delete, 2⟩] := by decide

theorem repeated_grow : diff ([97, 97] : List Nat) [97, 97, 97, 97] = [⟨.keep, 2⟩, ⟨.insert, 2⟩] := by decide

theorem binary : diff ([0, 1, 0, 1, 1, 0, 1, 0] : List Nat) [1, 0, 0, 1, 0, 1, 1, 1] = [⟨.insert, 1⟩, ⟨.keep, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 4⟩, ⟨.delete, 1⟩, ⟨.keep, 1⟩, ⟨.delete, 1⟩] := by decide

theorem zero_bytes : diff ([0, 255, 0] : List Nat) [255, 0, 255] = [⟨.delete, 1⟩, ⟨.keep, 2⟩, ⟨.insert, 1⟩] := by decide

theorem kitten : diff ([107, 105, 116, 116, 101, 110] : List Nat) [115, 105, 116, 116, 105, 110, 103] = [⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 3⟩, ⟨.delete, 1⟩, ⟨.insert, 1⟩, ⟨.keep, 1⟩, ⟨.insert, 1⟩] := by decide

theorem shifted_block : diff ([97, 98, 99, 120, 121, 122] : List Nat) [120, 121, 122, 97, 98, 99] = [⟨.delete, 3⟩, ⟨.keep, 3⟩, ⟨.insert, 3⟩] := by decide

theorem alternating : diff ([97, 98, 97, 98] : List Nat) [98, 97, 98, 97] = [⟨.delete, 1⟩, ⟨.keep, 3⟩, ⟨.insert, 1⟩] := by decide
end VerifiedDiff.DiffFixtures
