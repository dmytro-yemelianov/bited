/-! The commit lifecycle of one sealed artifact (ADR 0021). Tentative admission is
    not final: sealing, final validation, the single-use authorization and the
    commit are separate transitions in that order. Cancellation is allowed until
    the authorization is outstanding. A refused event returns its error and no
    state, so the caller keeps the state it passed. -/

namespace VerifiedDiff.Spec.Lifecycle

inductive Phase where
  | tentative | sealed | validated | authorized | committed | cancelled | rejected
  deriving DecidableEq, Repr

inductive Error where
  | length | exhausted | phase | cutoff | binding | duplicate
  deriving DecidableEq, Repr

/-- `last` bounds the identities this lifecycle may issue: identity `i` is issued
    only while `next = i < last`, so the counter never wraps. -/
structure State where
  phase : Phase
  expected : Nat
  next : Nat
  last : Nat
  artifact : Nat
  destination : Nat
  deriving DecidableEq, Repr

inductive Event where
  | seal (len : Nat)
  | validate (ok : Bool)
  | authorize (destination : Nat)
  | cancel
  | commit (artifact destination : Nat)
  deriving DecidableEq, Repr

def admit (expected last : Nat) : State :=
  ⟨.tentative, expected, 0, last, 0, 0⟩

def step (s : State) : Event → Except Error State
  | .seal len =>
    if s.phase ≠ .tentative then .error .phase
    else if len ≠ s.expected then .error .length
    else if s.next < s.last then
      .ok { s with phase := .sealed, next := s.next + 1, artifact := s.next }
    else .error .exhausted
  | .validate ok =>
    if s.phase ≠ .sealed then .error .phase
    else if ok then .ok { s with phase := .validated }
    else .ok { s with phase := .rejected }
  | .authorize destination =>
    if s.phase ≠ .validated then .error .phase
    else .ok { s with phase := .authorized, destination := destination }
  | .cancel =>
    match s.phase with
    | .tentative | .sealed | .validated => .ok { s with phase := .cancelled }
    | .authorized => .error .cutoff
    | .committed | .cancelled | .rejected => .error .phase
  | .commit artifact destination =>
    if s.phase = .committed then .error .duplicate
    else if s.phase ≠ .authorized then .error .phase
    else if artifact ≠ s.artifact ∨ destination ≠ s.destination then .error .binding
    else .ok { s with phase := .committed }

end VerifiedDiff.Spec.Lifecycle
