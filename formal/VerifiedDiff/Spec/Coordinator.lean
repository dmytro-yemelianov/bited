import VerifiedDiff.Spec.Fuel

namespace VerifiedDiff.Spec.Coordinator

inductive Error where
  | cleanupLimit | correlation | terminal | phase
  | fuel (e : Fuel.Error)
  deriving DecidableEq, Repr

inductive Phase where
  | preparing | diffing | checking | encoding | cleaning | done | failed
  deriving DecidableEq, Repr

structure JobRef where
  job : Nat
  request : Nat
  generation : Nat
  deriving DecidableEq, Repr

structure Coordinator where
  job : JobRef
  ledger : Fuel.Ledger
  phase : Phase
  deriving DecidableEq, Repr

structure Snapshot where
  job : JobRef
  phase : Phase
  fuel : Fuel.Ledger
  deriving DecidableEq, Repr

def correlated (c : Coordinator) (who : JobRef) : Bool :=
  c.job.job = who.job ∧ c.job.request = who.request ∧ c.job.generation = who.generation

def computation (p : Phase) : Bool :=
  match p with
  | .preparing | .diffing | .checking | .encoding => true
  | _ => false

def Valid (max : Nat) (c : Coordinator) : Prop :=
  Fuel.Valid max c.ledger

def admit (job : JobRef) (total cleanup : Nat) : Except Error Coordinator :=
  match Fuel.create total cleanup with
  | .ok ledger => .ok ⟨job, ledger, .preparing⟩
  | .error .cleanupLimit => .error .cleanupLimit
  | .error e => .error (.fuel e)

def reserve (c : Coordinator) (who : JobRef) (requested minimum : Nat) :
    Except Error Nat × Coordinator :=
  if !correlated c who then (.error .correlation, c)
  else if c.phase == .done ∨ c.phase == .failed then (.error .terminal, c)
  else match Fuel.reserve c.ledger requested minimum with
    | (.ok grant, ledger) => (.ok grant, { c with ledger })
    | (.error e, _) => (.error (.fuel e), c)

def settle (c : Coordinator) (who : JobRef) (used : Nat) :
    Except Error Unit × Coordinator :=
  if !correlated c who then (.error .correlation, c)
  else match Fuel.settle c.ledger used with
    | (.ok (), ledger) => (.ok (), { c with ledger })
    | (.error e, _) => (.error (.fuel e), c)

def enter (c : Coordinator) (who : JobRef) (prev dst : Phase) :
    Except Error Unit × Coordinator :=
  if !correlated c who then (.error .correlation, c)
  else if c.phase != prev then (.error .phase, c)
  else if c.ledger.active then (.error (.fuel .activeGrant), c)
  else (.ok (), { c with phase := dst })

def enterDiffing (c : Coordinator) (who : JobRef) : Except Error Unit × Coordinator :=
  enter c who .preparing .diffing

def enterChecking (c : Coordinator) (who : JobRef) : Except Error Unit × Coordinator :=
  enter c who .diffing .checking

def enterEncoding (c : Coordinator) (who : JobRef) : Except Error Unit × Coordinator :=
  enter c who .checking .encoding

def startCleanup (c : Coordinator) (who : JobRef) : Except Error Unit × Coordinator :=
  if !correlated c who then (.error .correlation, c)
  else if c.phase == .done then (.error .terminal, c)
  else match Fuel.startCleanup c.ledger with
    | (.ok (), ledger) => (.ok (), { c with ledger, phase := .cleaning })
    | (.error e, _) => (.error (.fuel e), c)

def fail (c : Coordinator) (who : JobRef) : Except Error Unit × Coordinator :=
  if !correlated c who then (.error .correlation, c)
  else if !(computation c.phase) && c.phase != .failed then (.error .phase, c)
  else if c.ledger.active then (.error (.fuel .activeGrant), c)
  else (.ok (), { c with phase := .failed })

def finish (c : Coordinator) (who : JobRef) : Except Error Unit × Coordinator :=
  if !correlated c who then (.error .correlation, c)
  else if c.phase != .cleaning then (.error .phase, c)
  else if c.ledger.active then (.error (.fuel .activeGrant), c)
  else (.ok (), { c with phase := .done })

def observe (c : Coordinator) : Snapshot := ⟨c.job, c.phase, c.ledger⟩

inductive Action where
  | reserve (who : JobRef) (requested minimum : Nat)
  | settle (who : JobRef) (used : Nat)
  | enterDiffing (who : JobRef)
  | enterChecking (who : JobRef)
  | enterEncoding (who : JobRef)
  | startCleanup (who : JobRef)
  | fail (who : JobRef)
  | finish (who : JobRef)
  deriving DecidableEq, Repr

def next (c : Coordinator) : Action → Coordinator
  | .reserve who requested minimum => (reserve c who requested minimum).2
  | .settle who used => (settle c who used).2
  | .enterDiffing who => (enterDiffing c who).2
  | .enterChecking who => (enterChecking c who).2
  | .enterEncoding who => (enterEncoding c who).2
  | .startCleanup who => (startCleanup c who).2
  | .fail who => (fail c who).2
  | .finish who => (finish c who).2

def run (c : Coordinator) : List Action → Coordinator
  | [] => c
  | action :: rest => run (next c action) rest

end VerifiedDiff.Spec.Coordinator
