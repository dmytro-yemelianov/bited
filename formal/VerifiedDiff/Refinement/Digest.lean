import VerifiedDiff.Generated.VdiffVerify
import VerifiedDiff.Proofs.Digest

open Aeneas Aeneas.Std Result WP
open VerifiedDiffRust.vdiff_kernel VerifiedDiffRust

namespace VerifiedDiff.Refinement

/-- One advance reports the specification's chunk: the grant, or the bytes left
    when fewer remain, and the offset moves by exactly that chunk. -/
@[step] theorem digest_advance_spec (s : vdiff_kernel.digest.Scan) (grant : Usize)
    (hoff : s.offset.val ≤ s.total.val) :
    vdiff_kernel.digest.advance s grant ⦃ r s' =>
      r.val = min grant.val (s.total.val - s.offset.val) ∧
      s'.total.val = s.total.val ∧
      s'.offset.val = s.offset.val + r.val ⦄ := by
  unfold vdiff_kernel.digest.advance
  step as ⟨remaining, hr⟩
  split
  · step*
    all_goals (try simp_all)
    all_goals (try omega)
  · step*
    all_goals (try simp_all)
    all_goals (try omega)

end VerifiedDiff.Refinement
