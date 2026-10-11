import VerifiedDiff.Spec.Cost

namespace VerifiedDiff.Spec

inductive Kind where
  | keep | delete | insert
  deriving DecidableEq, Repr

/-- A cursor-based operation. Insert spans read the next `count` bytes of a
    separate literal stream, as VDP1 ADD data and diff-plan target spans do. -/
structure Span where
  kind : Kind
  count : Nat
  deriving DecidableEq, Repr

/-- The semantic script of a span program; inserted bytes are taken in order. -/
def edits {Byte : Type} : List Byte → List Span → List (Edit Byte)
  | _, [] => []
  | literals, ⟨.keep, n⟩ :: rest => .keep n :: edits literals rest
  | literals, ⟨.delete, n⟩ :: rest => .delete n :: edits literals rest
  | literals, ⟨.insert, n⟩ :: rest => .insert (literals.take n) :: edits (literals.drop n) rest

/-- Literal bytes read by the insert spans. -/
def insertLength : List Span → Nat
  | [] => 0
  | ⟨.insert, n⟩ :: rest => n + insertLength rest
  | _ :: rest => insertLength rest

/-- One kind per symbol position: the information canonicalization must keep. -/
def expand : List Span → List Kind
  | [] => []
  | s :: rest => List.replicate s.count s.kind ++ expand rest

/-- Section 3.5: every span is nonempty and adjacent spans differ in kind. -/
def Canonical : List Span → Prop
  | [] => True
  | [s] => s.count ≠ 0
  | s :: t :: rest => s.count ≠ 0 ∧ s.kind ≠ t.kind ∧ Canonical (t :: rest)

/-- Puts a span in front of a canonical program, merging equal kinds. -/
def cons (s : Span) : List Span → List Span
  | [] => [s]
  | t :: rest => if s.kind = t.kind then ⟨s.kind, s.count + t.count⟩ :: rest else s :: t :: rest

/-- Canonicalization: reject empty spans and merge adjacent spans of the same kind. -/
def normalize : List Span → Option (List Span)
  | [] => some []
  | s :: rest => if s.count = 0 then none else (normalize rest).map (cons s)

inductive NormalizeError where
  | zeroLength | lengthOverflow
  deriving DecidableEq, Repr

/-- One bounded step of the Rust normalizer: merged counts must not exceed `limit`. -/
def prepend (limit : Nat) (s : Span) (rest : List Span) : Except NormalizeError (List Span) :=
  if s.count = 0 then .error .zeroLength
  else match rest with
    | [] => .ok [s]
    | t :: ts =>
        if s.kind = t.kind then
          if limit < s.count + t.count then .error .lengthOverflow
          else .ok (⟨s.kind, s.count + t.count⟩ :: ts)
        else .ok (s :: t :: ts)

/-- Total bounded normalization with the Rust error precedence: spans are
    processed from the end, so the error nearest the end is reported. -/
def normalizeBounded (limit : Nat) : List Span → Except NormalizeError (List Span)
  | [] => .ok []
  | s :: rest => (normalizeBounded limit rest).bind (prepend limit s)

end VerifiedDiff.Spec
