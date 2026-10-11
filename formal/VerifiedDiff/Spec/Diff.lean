import VerifiedDiff.Spec.Normalization

/-! M1c reference diff (specification sections 3.3 and 7.1): the
    suffix-distance recurrence, the `dp-delete-first-v1` traceback and the
    bounded entry point. Its independent contract is `meaning` and `cost`:
    the script reconstructs the target, and no script reconstructing it costs
    less. -/

namespace VerifiedDiff.Spec

variable {α : Type} [DecidableEq α]

/-- One row of the recurrence: `distRow x a d b` is the distance from `x :: a`
    to `b`, given `d = dist a`. -/
def distRow (x : α) (a : List α) (d : List α → Nat) : List α → Nat
  | [] => a.length + 1
  | y :: b => if x = y then d b else min (d (y :: b)) (distRow x a d b) + 1

/-- The suffix-distance recurrence: equal heads are kept, otherwise the
    cheaper of deleting the source head and inserting the target head. -/
def dist : List α → List α → Nat
  | [], b => b.length
  | x :: a, b => distRow x a (dist a) b

/-- One row of the traceback, given `t = trace a`. -/
def traceRow (x : α) (a : List α) (t : List α → List Kind) : List α → List Kind
  | [] => List.replicate (a.length + 1) .delete
  | y :: b =>
      if x = y then .keep :: t b
      else if dist a (y :: b) ≤ dist (x :: a) b then .delete :: t (y :: b)
      else .insert :: traceRow x a t b

/-- `dp-delete-first-v1`, one kind per transition: keep equal symbols;
    otherwise take the successor with the smaller remaining distance,
    preferring deletion on equal distance. -/
def trace : List α → List α → List Kind
  | [], b => List.replicate b.length .insert
  | x :: a, b => traceRow x a (trace a) b

/-- Groups transitions into spans, merging runs of one kind. -/
def runs : List Kind → List Span
  | [] => []
  | k :: ks => cons ⟨k, 1⟩ (runs ks)

/-- The reference diff as canonical spans. -/
def diff (a b : List α) : List Span := runs (trace a b)

/-- The semantic script of a diff plan (section 3.4): KEEP and INSERT advance
    a target cursor, and INSERT takes its symbols from the target. -/
def planEdits : List α → List Span → List (Edit α)
  | _, [] => []
  | b, ⟨.keep, n⟩ :: rest => .keep n :: planEdits (b.drop n) rest
  | b, ⟨.delete, n⟩ :: rest => .delete n :: planEdits b rest
  | b, ⟨.insert, n⟩ :: rest => .insert (b.take n) :: planEdits (b.drop n) rest

inductive DiffError where
  | workspace | outputCapacity
  deriving DecidableEq, Repr

/-- Distance-table cells for inputs of lengths `n` and `m`. -/
def cells (n m : Nat) : Nat := (n + 1) * (m + 1)

/-- The bounded entry point: a table of `tableLen` cells and room for `outLen`
    spans. The table is checked first, before any work. -/
def diffBounded (tableLen outLen : Nat) (a b : List α) : Except DiffError (List Span) :=
  if tableLen < cells a.length b.length then .error .workspace
  else if outLen < (diff a b).length then .error .outputCapacity
  else .ok (diff a b)

end VerifiedDiff.Spec
