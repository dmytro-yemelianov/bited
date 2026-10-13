namespace VerifiedDiff.Spec.Cleanup

/-- The cursor where a scan loop stops: at the end of the buffer or once the
    grant is spent, and unchanged when the cursor is already at or past the end. -/
def loopEnd (len grant i used : Nat) : Nat :=
  if len ≤ i then i else min len (i + (grant - used))

/-- The cursor after one scan of at most `grant` bytes from `next`. A cursor at or
    past the end does no work. -/
def stop (len next grant : Nat) : Nat :=
  if len ≤ next then next else min len (next + grant)

/-- Zero the positions in `[a, b)` and keep the rest. -/
def zeroRange (buf : List Nat) (a b : Nat) : List Nat :=
  buf.mapIdx fun j x => if a ≤ j ∧ j < b then 0 else x

/-- One scan: the new buffer, the work used and the new cursor. -/
def scrub (buf : List Nat) (next grant : Nat) : List Nat × Nat × Nat :=
  let e := stop buf.length next grant
  (zeroRange buf next e, e - next, e)

/-- Scans with the given grants in order: the final buffer, the cursor and the
    total work. -/
def drive (buf : List Nat) (next : Nat) : List Nat → List Nat × Nat × Nat
  | [] => (buf, next, 0)
  | g :: gs =>
    let (b, u, e) := scrub buf next g
    let (b', e', w) := drive b e gs
    (b', e', u + w)

end VerifiedDiff.Spec.Cleanup
