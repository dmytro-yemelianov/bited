import VerifiedDiff.Statements
import VerifiedDiff.Public

/-! Each claimed theorem must prove its reviewed statement from
    `Statements.lean`, so weakening or otherwise changing a claim fails this
    module. Changing either module, or the definitions they read, makes the
    recorded independent review stale; see `evidence/m0-review-pin.json`. -/

namespace VerifiedDiff.Contract

theorem refines : VerifiedDiff.Statements.Refines := VerifiedDiff.Refinement.apply_refines
theorem terminates : VerifiedDiff.Statements.Terminates := VerifiedDiff.apply_terminates
theorem success : VerifiedDiff.Statements.Success := VerifiedDiff.apply_success
theorem sound : VerifiedDiff.Statements.Sound := VerifiedDiff.apply_sound

end VerifiedDiff.Contract
