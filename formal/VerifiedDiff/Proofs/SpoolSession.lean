import VerifiedDiff.Proofs.Encoding
import VerifiedDiff.Proofs.Apply

/-! List facts for the bounded spool session (ADR 0017). -/

namespace VerifiedDiff.Spec.Encoding

theorem payloadSize_append (A B : List Span) :
    Plan.payloadSize (A ++ B) = Plan.payloadSize A + Plan.payloadSize B := by
  induction A with
  | nil => simp [Plan.payloadSize, insertLength]
  | cons s rest ih =>
    rw [List.cons_append, payloadSize_cons, payloadSize_cons, ih]
    omega

theorem targetCount_append (A B : List Span) :
    Vdp1.targetCount (A ++ B) = Vdp1.targetCount A + Vdp1.targetCount B := by
  induction A with
  | nil => simp [Vdp1.targetCount]
  | cons s rest ih =>
    rw [List.cons_append, targetCount_cons, targetCount_cons, ih]
    omega

/-- A payload traversal over a concatenation is the traversal of the first part,
    followed by the traversal of the second part from where the first ended. -/
theorem payloadFrom_append (target : List Nat) (A B : List Span) :
    payloadFrom target (A ++ B) =
      payloadFrom target A ++ payloadFrom (target.drop (Vdp1.targetCount A)) B := by
  induction A generalizing target with
  | nil => simp [payloadFrom, Vdp1.targetCount]
  | cons s rest ih =>
    rw [List.cons_append, payloadFrom, payloadFrom, targetCount_cons, ih, List.append_assoc,
      List.drop_drop]

/-- The staged document, with the traversal written out span by span. -/
theorem staged_eq_stage (target : List Nat) (spans : List Span)
    (h : Vdp1.targetCount spans ≤ target.length) :
    staged target spans = List.replicate 144 0 ++ payloadFrom target spans := by
  unfold staged
  rw [payloadFrom_eq target spans h]

theorem payloadSize_take_add_drop (L : List Span) (k : Nat) :
    Plan.payloadSize (L.take k) + Plan.payloadSize (L.drop k) = Plan.payloadSize L := by
  conv_rhs => rw [← List.take_append_drop k L]
  rw [payloadSize_append]

theorem targetCount_take_add_drop (L : List Span) (k : Nat) :
    Vdp1.targetCount (L.take k) + Vdp1.targetCount (L.drop k) = Vdp1.targetCount L := by
  conv_rhs => rw [← List.take_append_drop k L]
  rw [targetCount_append]

/-- The cleared header and the records before a cursor are exactly the staged
    prefix of that length. -/
theorem stage_take_payload (tg : List Nat) (L : List Span) (k : Nat)
    (h : Vdp1.targetCount L ≤ tg.length) :
    (List.replicate 144 0 ++ payloadFrom tg L).take (144 + Plan.payloadSize (L.take k)) =
      List.replicate 144 0 ++ payloadFrom tg (L.take k) := by
  have hk : Vdp1.targetCount (L.take k) ≤ tg.length := by
    have := targetCount_take_add_drop L k
    omega
  have hlen : (List.replicate 144 0 ++ payloadFrom tg (L.take k)).length =
      144 + Plan.payloadSize (L.take k) := by
    rw [List.length_append, List.length_replicate, payloadFrom_length tg _ hk]
  have key : List.replicate 144 0 ++ payloadFrom tg L =
      (List.replicate 144 0 ++ payloadFrom tg (L.take k)) ++
        payloadFrom (tg.drop (Vdp1.targetCount (L.take k))) (L.drop k) := by
    conv_lhs => rw [← List.take_append_drop k L]
    rw [payloadFrom_append, List.append_assoc]
  rw [key, ← hlen]
  exact List.take_left

end VerifiedDiff.Spec.Encoding
