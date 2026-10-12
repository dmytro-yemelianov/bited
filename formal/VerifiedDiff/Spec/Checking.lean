import VerifiedDiff.Spec.Plan
import VerifiedDiff.Spec.Slicing

/-! M1e bounded strict checking as a unit machine over the strict plan reading
    (ADR 0013). A unit inspects one span, compares one KEEP byte, or finishes
    coverage. Every reachable state's `meaning` is the strict checker's result on
    its remaining plan, so units preserve the specification `Plan.check`. -/

namespace VerifiedDiff.Spec.Checking

variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  spans : List Span
  a : List α
  b : List α
  previous : Option Kind
  offset : Nat
  comparing : Bool
  error : Option Plan.Error
  done : Bool

def initial (spans : List Span) (a b : List α) : State α :=
  ⟨spans, a, b, none, 0, false, none, false⟩

def terminal (st : State α) : Bool := st.error.isSome || st.done

/-- One span: the strict precedence, with KEEP entering byte mode. -/
def inspectSpan (st : State α) : State α :=
  match st.spans with
  | [] => st
  | s :: rest =>
    if s.count = 0 then { st with error := some .zeroLength }
    else if st.previous = some s.kind then { st with error := some .adjacentKind }
    else match s.kind with
      | .keep =>
          if st.a.length < s.count then { st with error := some .sourceOverrun }
          else if st.b.length < s.count then { st with error := some .targetOverrun }
          else { st with comparing := true, offset := 0 }
      | .delete =>
          if st.a.length < s.count then { st with error := some .sourceOverrun }
          else { st with spans := rest, a := st.a.drop s.count, previous := some .delete }
      | .insert =>
          if st.b.length < s.count then { st with error := some .targetOverrun }
          else { st with spans := rest, b := st.b.drop s.count, previous := some .insert }

/-- One KEEP byte at the current offset of the head span. -/
def compareByte (st : State α) : State α :=
  match st.spans with
  | [] => st
  | s :: rest =>
    if st.a[st.offset]? ≠ st.b[st.offset]? then { st with error := some .unequalKeep }
    else if st.offset + 1 = s.count then
      { st with spans := rest, a := st.a.drop s.count, b := st.b.drop s.count, previous := some .keep, offset := 0, comparing := false }
    else { st with offset := st.offset + 1 }

/-- Coverage: source then target remainder, as the strict reading orders them. -/
def finishCoverage (st : State α) : State α :=
  if !st.a.isEmpty then { st with error := some .sourceRemainder }
  else if !st.b.isEmpty then { st with error := some .targetRemainder }
  else { st with done := true }

/-- One unit. A terminal state is unchanged. -/
def step (st : State α) : State α :=
  if terminal st then st
  else if st.comparing then compareByte st
  else if st.spans.isEmpty then finishCoverage st
  else inspectSpan st

/-- Units charged to one span: one inspection, plus one per KEEP byte. -/
def spanCost : Span → Nat
  | ⟨.keep, n⟩ => 1 + n
  | ⟨.delete, _⟩ => 1
  | ⟨.insert, _⟩ => 1

def rankSpans : List Span → Nat
  | [] => 1
  | s :: rest => spanCost s + rankSpans rest

/-- Remaining units. Strictly decreases on every unit of a reachable state. -/
def rank (st : State α) : Nat :=
  if terminal st then 0
  else if st.comparing then
    match st.spans with
    | s :: rest => (s.count - st.offset) + rankSpans rest
    | [] => 0
  else rankSpans st.spans

/-- Nonterminal comparing states: a KEEP head, a matched prefix and room left. -/
def Inv (st : State α) : Prop :=
  st.comparing = true → st.error = none → st.done = false →
    ∃ s rest, st.spans = s :: rest ∧ s.kind = .keep ∧ 0 < s.count ∧ st.offset < s.count ∧
      s.count ≤ st.a.length ∧ s.count ≤ st.b.length ∧
      st.a.take st.offset = st.b.take st.offset ∧ st.previous ≠ some .keep

/-- The strict checker's result on the remaining plan. -/
def meaning (st : State α) : Except Plan.Error Unit :=
  match st.error with
  | some e => .error e
  | none => if st.done then .ok () else Plan.checkFrom st.previous st.a st.b st.spans

theorem spanCost_pos (s : Span) : 0 < spanCost s := by
  obtain ⟨k, n⟩ := s
  cases k <;> simp [spanCost] <;> omega

theorem rankSpans_pos (spans : List Span) : 0 < rankSpans spans := by
  cases spans with
  | nil => simp [rankSpans]
  | cons s rest =>
    simp only [rankSpans]
    have := spanCost_pos s
    omega

omit [DecidableEq α] in
theorem not_terminal_fields (st : State α) (h : terminal st = false) :
    st.error = none ∧ st.done = false := by
  cases he : st.error <;> simp_all [terminal]

omit [DecidableEq α] in
/-- A nonterminal reachable state has positive rank. -/
theorem rank_pos (st : State α) (hi : Inv st) (hn : terminal st = false) : 0 < rank st := by
  obtain ⟨he, hd⟩ := not_terminal_fields st hn
  unfold rank
  rw [hn]
  simp only [Bool.false_eq_true, if_false]
  split
  · rename_i hc
    obtain ⟨s, rest, hs, _, hk, hoff, _, _, _, _⟩ := hi hc he hd
    rw [hs]
    simp only
    have := rankSpans_pos rest
    omega
  · exact rankSpans_pos _

omit [DecidableEq α] in
theorem rank_zero_terminal (st : State α) (hi : Inv st) (h : rank st = 0) : terminal st = true := by
  by_contra hn
  have hn' : terminal st = false := by simpa using hn
  have := rank_pos st hi hn'
  omega

end VerifiedDiff.Spec.Checking
