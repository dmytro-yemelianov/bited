/-! The commit lifecycle of one sealed artifact (ADR 0021), and the issuer that gives
    each lifecycle a fresh identity. Tentative admission is not final: sealing, final
    validation, the single-use authorization and the commit are separate transitions
    in that order. Cancellation is allowed until the authorization is outstanding. A
    refused event returns its error and no state, so the caller keeps the state it
    passed. -/

namespace VerifiedDiff.Spec.Lifecycle

inductive Phase where
  | tentative | sealed | validated | authorized | committed | cancelled | rejected
  deriving DecidableEq, Repr

inductive Error where
  | length | exhausted | phase | cutoff | binding | duplicate
  deriving DecidableEq, Repr

/-- `identity` is the artifact identity admitted with the lifecycle; a commit must
    name it. `destination` is the destination the authorization recorded. -/
structure State where
  phase : Phase
  expected : Nat
  identity : Nat
  destination : Nat
  deriving DecidableEq, Repr

inductive Event where
  | seal (len : Nat)
  | validate (ok : Bool)
  | authorize (destination : Nat)
  | cancel
  | commit (artifact destination : Nat)
  deriving DecidableEq, Repr

def admit (identity expected : Nat) : State :=
  ⟨.tentative, expected, identity, 0⟩

def step (s : State) : Event → Except Error State
  | .seal len =>
    if s.phase ≠ .tentative then .error .phase
    else if len ≠ s.expected then .error .length
    else .ok { s with phase := .sealed }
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
    else if artifact ≠ s.identity ∨ destination ≠ s.destination then .error .binding
    else .ok { s with phase := .committed }

/-- An issuer hands out identities in `next..last`, and its successor starts after the
    identity it gave. -/
structure Issuer where
  next : Nat
  last : Nat
  deriving DecidableEq, Repr

def issue (i : Issuer) : Except Error (Nat × Issuer) :=
  if i.next < i.last then .ok (i.next, ⟨i.next + 1, i.last⟩) else .error .exhausted

end VerifiedDiff.Spec.Lifecycle
