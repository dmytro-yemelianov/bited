namespace VerifiedDiff.Spec.Digest

/-- The chunk a scan reports from `offset` with `grant`: the grant, or the rest. -/
def chunkLen (total offset grant : Nat) : Nat := min grant (total - offset)

/-- The chunks a scan reports from `offset`, as (start, length), for a sequence of
    grants. -/
def scanFrom (total : Nat) : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | o, g :: gs => (o, chunkLen total o g) :: scanFrom total (o + chunkLen total o g) gs

/-- The bytes the scan feeds, in the order it reports them. -/
def fedFrom {α : Type} (input : List α) (total : Nat) (o : Nat) (gs : List Nat) : List α :=
  ((scanFrom total o gs).map fun c => (input.drop c.1).take c.2).flatten

/-- The bytes a scan from zero feeds for a sequence of grants. -/
def fed {α : Type} (input : List α) (total : Nat) (gs : List Nat) : List α :=
  fedFrom input total 0 gs

end VerifiedDiff.Spec.Digest
