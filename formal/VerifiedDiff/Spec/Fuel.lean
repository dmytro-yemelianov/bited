namespace VerifiedDiff.Spec.Fuel

inductive Error where
  | cleanupLimit | activeGrant | zeroMinimum | exhausted | belowMinimum
  | noGrant | overreported
  deriving DecidableEq, Repr

structure Ledger where
  computation : Nat
  cleanup : Nat
  grant : Nat
  active : Bool
  cleaning : Bool
  deriving DecidableEq, Repr

def balance (s : Ledger) : Nat := if s.cleaning then s.cleanup else s.computation

def potential (s : Ledger) : Nat := s.computation + s.cleanup

def Valid (max : Nat) (s : Ledger) : Prop :=
  potential s ≤ max ∧ if s.active then s.grant ≤ balance s else s.grant = 0

def create (total cleanup : Nat) : Except Error Ledger :=
  if total < cleanup then .error .cleanupLimit
  else .ok ⟨total - cleanup, cleanup, 0, false, false⟩

def reserve (s : Ledger) (requested minimum : Nat) : Except Error Nat × Ledger :=
  if s.active then (.error .activeGrant, s)
  else if minimum = 0 then (.error .zeroMinimum, s)
  else if requested = 0 then (.ok 0, { s with grant := 0, active := true })
  else if balance s < minimum then (.error .exhausted, s)
  else if requested < minimum then (.error .belowMinimum, s)
  else let grant := min requested (balance s)
       (.ok grant, { s with grant, active := true })

def settle (s : Ledger) (used : Nat) : Except Error Unit × Ledger :=
  if !s.active then (.error .noGrant, s)
  else if s.grant < used then (.error .overreported, s)
  else (.ok (), if s.cleaning then
    { s with cleanup := s.cleanup - used, grant := 0, active := false }
    else { s with computation := s.computation - used, grant := 0, active := false })

def startCleanup (s : Ledger) : Except Error Unit × Ledger :=
  if s.active then (.error .activeGrant, s)
  else (.ok (), { s with cleaning := true })

inductive Action where
  | reserve (requested minimum : Nat)
  | settle (used : Nat)
  | startCleanup
  deriving DecidableEq, Repr

def next (s : Ledger) : Action → Ledger
  | .reserve requested minimum => (reserve s requested minimum).2
  | .settle used => (settle s used).2
  | .startCleanup => (startCleanup s).2

def run (s : Ledger) : List Action → Ledger
  | [] => s
  | action :: rest => run (next s action) rest

end VerifiedDiff.Spec.Fuel
