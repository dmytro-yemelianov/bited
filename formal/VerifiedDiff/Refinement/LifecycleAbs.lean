import VerifiedDiff.Refinement.Abstraction
import VerifiedDiff.Spec.Lifecycle

/-! Abstraction of the commit lifecycle kernel and its issuer into `Spec.Lifecycle`
    (ADR 0021). This module imports no proofs, so reviewed statements may name these
    functions. -/

open Aeneas Aeneas.Std Result WP
open VerifiedDiffRust

namespace VerifiedDiff.Refinement

open VerifiedDiff.Spec

def absLifecyclePhase : vdiff_kernel.lifecycle.Phase → Lifecycle.Phase
  | .Tentative => .tentative
  | .Sealed => .sealed
  | .Validated => .validated
  | .Authorized => .authorized
  | .Committed => .committed
  | .Cancelled => .cancelled
  | .Rejected => .rejected

def absLifecycleState (s : vdiff_kernel.lifecycle.State) : Lifecycle.State :=
  ⟨absLifecyclePhase s.phase, s.expected.val, s.identity.val, s.destination.val⟩

def absLifecycleEvent : vdiff_kernel.lifecycle.Event → Lifecycle.Event
  | .Seal len => .seal len.val
  | .Validate ok => .validate ok
  | .Authorize destination => .authorize destination.val
  | .Cancel => .cancel
  | .Commit artifact destination => .commit artifact.val destination.val

def absLifecycleError : vdiff_kernel.lifecycle.Error → Lifecycle.Error
  | .Length => .length
  | .Exhausted => .exhausted
  | .Phase => .phase
  | .Cutoff => .cutoff
  | .Binding => .binding
  | .Duplicate => .duplicate

def absLifecycleResult
    (r : core.result.Result vdiff_kernel.lifecycle.State vdiff_kernel.lifecycle.Error) :
    Except Lifecycle.Error Lifecycle.State :=
  match r with
  | .Ok s => .ok (absLifecycleState s)
  | .Err e => .error (absLifecycleError e)

def absIssuer (i : vdiff_kernel.lifecycle.Issuer) : Lifecycle.Issuer :=
  ⟨i.next.val, i.last.val⟩

def absIssueResult
    (r : core.result.Result (Std.Usize × vdiff_kernel.lifecycle.Issuer)
      vdiff_kernel.lifecycle.Error) :
    Except Lifecycle.Error (Nat × Lifecycle.Issuer) :=
  match r with
  | .Ok (n, i) => .ok (n.val, absIssuer i)
  | .Err e => .error (absLifecycleError e)

end VerifiedDiff.Refinement
