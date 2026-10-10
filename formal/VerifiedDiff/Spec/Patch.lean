import VerifiedDiff.Spec.Edit

namespace VerifiedDiff.Spec

/-- The represented program uses ranges in a separate immutable literal pool. -/
inductive Op where
  | keep (count : Nat)
  | delete (count : Nat)
  | insert (offset count : Nat)
  deriving DecidableEq, Repr

inductive Error where
  | zeroLength | sourceRange | literalRange | outputCapacity | incompleteSource
  deriving DecidableEq, Repr

def toEdit {Byte : Type} (literals : List Byte) : Op → Edit Byte
  | .keep n => .keep n
  | .delete n => .delete n
  | .insert offset n => .insert ((literals.drop offset).take n)

def LiteralRanges {Byte : Type} (literals : List Byte) (ops : List Op) : Prop :=
  ∀ offset n, Op.insert offset n ∈ ops → offset + n ≤ literals.length

def ProgramValid {Byte : Type} (source literals : List Byte) (ops : List Op) (target : List Byte) : Prop :=
  LiteralRanges literals ops ∧ meaning source (ops.map (toEdit literals)) = some target

def write {Byte : Type} (buffer : List Byte) (dest : Nat) (bytes : List Byte) : List Byte :=
  buffer.take dest ++ bytes ++ buffer.drop (dest + bytes.length)

/-- A bounded operation; byte copies are list concatenations. -/
def step {Byte : Type} (source literals : List Byte) (op : Op)
    (s d : Nat) (buffer : List Byte) : Except Error (Nat × Nat) × List Byte :=
  match op with
  | .keep n =>
      if n = 0 then (.error .zeroLength, buffer)
      else if source.length < s + n then (.error .sourceRange, buffer)
      else if buffer.length < d + n then (.error .outputCapacity, buffer)
      else (.ok (s+n, d+n), write buffer d ((source.drop s).take n))
  | .delete n =>
      if n = 0 then (.error .zeroLength, buffer)
      else if source.length < s + n then (.error .sourceRange, buffer)
      else (.ok (s+n, d), buffer)
  | .insert offset n =>
      if n = 0 then (.error .zeroLength, buffer)
      else if literals.length < offset + n then (.error .literalRange, buffer)
      else if buffer.length < d + n then (.error .outputCapacity, buffer)
      else (.ok (s, d+n), write buffer d ((literals.drop offset).take n))

/-- Total specification on lists, including invalid programs and partial staging. -/
def run {Byte : Type} (source literals : List Byte) :
    List Op → Nat → Nat → List Byte → Except Error Nat × List Byte
  | [], s, d, buffer =>
      (if s = source.length then .ok d else .error .incompleteSource, buffer)
  | op :: rest, s, d, buffer =>
      match step source literals op s d buffer with
      | (.error e, buffer') => (.error e, buffer')
      | (.ok (s', d'), buffer') => run source literals rest s' d' buffer'

def apply {Byte : Type} (source literals : List Byte) (ops : List Op) (buffer : List Byte) :=
  run source literals ops 0 0 buffer

end VerifiedDiff.Spec
