namespace VerifiedDiff.Spec.Slicing

variable {S : Type}

def drive (step : S → S) (done : S → Bool) : Nat → S → Nat × S
  | 0, s => (0, s)
  | fuel + 1, s =>
    if done s then (0, s)
    else let result := drive step done fuel (step s)
         (result.1 + 1, result.2)

def partition (step : S → S) (done : S → Bool) : List Nat → S → Nat × S
  | [], s => (0, s)
  | fuel :: rest, s =>
    let a := drive step done fuel s
    let b := partition step done rest a.2
    (a.1 + b.1, b.2)

end VerifiedDiff.Spec.Slicing
