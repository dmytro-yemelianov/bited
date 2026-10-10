import Mathlib.Data.List.Basic

namespace VerifiedDiff.Spec

/-- Semantic edits contain literal bytes, independent of storage and Rust. -/
inductive Edit (Byte : Type) where
  | keep (count : Nat)
  | delete (count : Nat)
  | insert (bytes : List Byte)
  deriving DecidableEq, Repr

/-- The unbounded byte meaning: operations must be nonempty and consume all input. -/
def meaning {Byte : Type} : List Byte → List (Edit Byte) → Option (List Byte)
  | source, [] => if source = [] then some [] else none
  | source, .keep n :: rest =>
      if n = 0 ∨ source.length < n then none
      else (meaning (source.drop n) rest).map (source.take n ++ ·)
  | source, .delete n :: rest =>
      if n = 0 ∨ source.length < n then none
      else meaning (source.drop n) rest
  | source, .insert bytes :: rest =>
      if bytes = [] then none
      else (meaning source rest).map (bytes ++ ·)

def Valid {Byte : Type} (source : List Byte) (edits : List (Edit Byte)) : Prop :=
  ∃ target, meaning source edits = some target

theorem deterministic {Byte : Type} {source : List Byte} {edits a b}
    (ha : meaning source edits = some a) (hb : meaning source edits = some b) : a = b := by
  simpa [ha] using hb

end VerifiedDiff.Spec
