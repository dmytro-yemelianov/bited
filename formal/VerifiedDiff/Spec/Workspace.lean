import VerifiedDiff.Spec.Admission

namespace VerifiedDiff.Spec.Workspace

inductive Error where
  | sizeOverflow | cellLimit | spanLimit | allocationLimit | byteLimit
  deriving DecidableEq, Repr

structure Layout where
  cellBytes : Nat
  spanBytes : Nat
  allocationMax : Nat
  deriving DecidableEq, Repr

structure Limits where
  cells : Nat
  spans : Nat
  bytes : Nat
  deriving DecidableEq, Repr

structure Storage where
  cells : Nat
  spans : Nat
  bytes : Nat
  deriving DecidableEq, Repr

def required (layout : Layout) (n m : Nat) : Storage :=
  ⟨Spec.cells n m, n + m, Spec.cells n m * layout.cellBytes + (n + m) * layout.spanBytes⟩

def Fits (max : Nat) (layout : Layout) (limits : Limits) (n m : Nat) : Prop :=
  Spec.cells n m ≤ max ∧ Spec.cells n m ≤ limits.cells ∧
  n + m ≤ max ∧ n + m ≤ limits.spans ∧
  Spec.cells n m * layout.cellBytes ≤ max ∧
  Spec.cells n m * layout.cellBytes ≤ layout.allocationMax ∧
  (n + m) * layout.spanBytes ≤ max ∧
  (n + m) * layout.spanBytes ≤ layout.allocationMax ∧
  (required layout n m).bytes ≤ max ∧ (required layout n m).bytes ≤ limits.bytes

def bufferBytes (max allocation count size : Nat) : Except Error Nat :=
  if max < count * size then .error .sizeOverflow
  else if allocation < count * size then .error .allocationLimit
  else .ok (count * size)

def referenceStorage (max : Nat) (layout : Layout) (limits : Limits) (n m : Nat) :
    Except Error Storage :=
  if max < Spec.cells n m then .error .sizeOverflow
  else if limits.cells < Spec.cells n m then .error .cellLimit
  else if max < n + m then .error .sizeOverflow
  else if limits.spans < n + m then .error .spanLimit
  else do
    let tableBytes ← bufferBytes max layout.allocationMax (Spec.cells n m) layout.cellBytes
    let spanBytes ← bufferBytes max layout.allocationMax (n + m) layout.spanBytes
    if max < tableBytes + spanBytes then .error .sizeOverflow
    else if limits.bytes < tableBytes + spanBytes then .error .byteLimit
    else .ok (required layout n m)

end VerifiedDiff.Spec.Workspace
