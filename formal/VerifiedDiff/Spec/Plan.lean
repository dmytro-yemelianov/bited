import VerifiedDiff.Spec.Diff
import VerifiedDiff.Spec.Vdp1

/-! M1d: input-bound plans, strict checking, and lowering to a self-contained
    VDP1 document. No definition here grants an optimality claim. -/

namespace VerifiedDiff.Spec.Plan

variable {α : Type}

/-- Strict reading, independent of the executable checker. In particular,
    `take` is never allowed to truncate an INSERT or KEEP. -/
def Reads : List α → List α → List Span → Prop
  | a, b, [] => a = [] ∧ b = []
  | a, b, ⟨.keep, n⟩ :: rest =>
      n ≠ 0 ∧ n ≤ a.length ∧ n ≤ b.length ∧ a.take n = b.take n ∧
        Reads (a.drop n) (b.drop n) rest
  | a, b, ⟨.delete, n⟩ :: rest =>
      n ≠ 0 ∧ n ≤ a.length ∧ Reads (a.drop n) b rest
  | a, b, ⟨.insert, n⟩ :: rest =>
      n ≠ 0 ∧ n ≤ b.length ∧ Reads a (b.drop n) rest

def Valid (a b : List α) (spans : List Span) : Prop :=
  Canonical spans ∧ Reads a b spans

inductive Error where
  | zeroLength | adjacentKind | sourceOverrun | targetOverrun | unequalKeep
  | sourceRemainder | targetRemainder
  deriving DecidableEq, Repr

/-- First offending span wins; source bounds precede target bounds and byte
    comparison. At end, source consumption precedes target consumption. -/
def checkFrom [DecidableEq α] (previous : Option Kind) :
    List α → List α → List Span → Except Error Unit
  | a, b, [] =>
      if a ≠ [] then .error .sourceRemainder
      else if b ≠ [] then .error .targetRemainder
      else .ok ()
  | a, b, s :: rest =>
      if s.count = 0 then .error .zeroLength
      else if previous = some s.kind then .error .adjacentKind
      else match s.kind with
      | .keep =>
          if a.length < s.count then .error .sourceOverrun
          else if b.length < s.count then .error .targetOverrun
          else if a.take s.count ≠ b.take s.count then .error .unequalKeep
          else checkFrom (some s.kind) (a.drop s.count) (b.drop s.count) rest
      | .delete =>
          if a.length < s.count then .error .sourceOverrun
          else checkFrom (some s.kind) (a.drop s.count) b rest
      | .insert =>
          if b.length < s.count then .error .targetOverrun
          else checkFrom (some s.kind) a (b.drop s.count) rest

def check [DecidableEq α] (a b : List α) (spans : List Span) : Except Error Unit :=
  checkFrom none a b spans

/-- Target bytes referenced by INSERT spans, in their original order. -/
def literals : List α → List Span → List α
  | _, [] => []
  | b, ⟨.keep, n⟩ :: rest => literals (b.drop n) rest
  | b, ⟨.delete, _⟩ :: rest => literals b rest
  | b, ⟨.insert, n⟩ :: rest => b.take n ++ literals (b.drop n) rest

/-- Nine framing bytes per operation, plus exactly the inserted bytes. -/
def payloadSize (spans : List Span) : Nat := 9 * spans.length + insertLength spans

/-- Representability and caller quotas, separate from semantic plan validity.
    This is an unbounded specification; Rust must check arithmetic first. -/
def Admitted (limits : Vdp1.Limits) (a b : List α) (spans : List Span) : Prop :=
  a.length < 2 ^ 64 ∧ b.length < 2 ^ 64 ∧ spans.length < 2 ^ 64 ∧
  payloadSize spans < 2 ^ 64 ∧
  a.length ≤ limits.source ∧ b.length ≤ limits.target ∧
  spans.length ≤ limits.operations ∧ payloadSize spans ≤ limits.payload

/-- Only the shape of provider output is proved here, not SHA-256 correctness. -/
def DigestShape (digest : List Nat → List Nat) : Prop :=
  ∀ bytes, (digest bytes).length = 32 ∧ ∀ b ∈ digest bytes, b < 256

/-- Finalization is parameterized by a host digest provider. Policy metadata
    remains detached from the VDP1 wire document. -/
def lower (digest : List Nat → List Nat) (a b : List Nat) (spans : List Span) : Vdp1.Document :=
  let lits := literals b spans
  let payload := Vdp1.payload lits spans
  ⟨⟨a.length, b.length, spans.length, payload.length,
      digest a, digest b, digest payload⟩, spans, lits⟩

end VerifiedDiff.Spec.Plan
