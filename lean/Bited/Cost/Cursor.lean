import Bited.Cost.Decoder
import Bited.Refinement.CursorLifecycle

namespace Bited.SourceAccess
open Aeneas Aeneas.Std Aeneas.Std.Result Bited.Refinement

def decoder64 (input : Slice U8) (policy : Generated.decode.DecodePolicy) :=
  prefix64 (scan64 input policy) input policy

theorem cursorByte_erases (self : Generated.cursor.Cursor) (reads : Nat) :
    erase (cursorByte self) reads = Generated.cursor.Cursor.read_u8 self := by
  simp only [cursorByte, Generated.cursor.Cursor.read_u8, erase_bind_liftR,
    erase_if, erase_pure, erase_bind_readByte]

theorem cursor32_erases (self : Generated.cursor.Cursor) (policy : Generated.decode.DecodePolicy)
    (reads : Nat) :
    erase (cursor32 scan32 self policy) reads = Generated.cursor.Cursor.read_u32 self policy := by
  unfold cursor32 Generated.cursor.Cursor.read_u32
  simp only [erase_bind_liftR]
  congr 1
  funext input
  -- The decoder is the only operation in this wrapper that reads payload bytes.
  unfold erase
  obtain ⟨result, he, hs⟩ := WP.spec_exists (spec_self (scan32_contract input policy reads))
  rcases result with ⟨result, reads'⟩
  simp only [run_bind, he, bind_ok, hs.1]
  cases result <;> simp [liftR, Bind.bind, Pure.pure]

theorem cursor64_erases (self : Generated.cursor.Cursor) (policy : Generated.decode.DecodePolicy)
    (reads : Nat) :
    erase (cursor64 decoder64 self policy) reads = Generated.cursor.Cursor.read_u64 self policy := by
  unfold cursor64 Generated.cursor.Cursor.read_u64
  simp only [erase_bind_liftR]
  congr 1
  funext input
  unfold erase
  obtain ⟨result, he, hs⟩ := WP.spec_exists (spec_self (prefix64_contract input policy reads))
  rcases result with ⟨result, reads'⟩
  simp only [decoder64, run_bind, he, bind_ok, hs.1]
  cases result <;> simp [liftR, Bind.bind, Pure.pure]

theorem cursorByte_reads (self : Generated.cursor.Cursor) (reads : Nat) (hi : cursorInvariant self) :
    (cursorByte self).run reads ⦃ result => result.2 ≤ reads + 1 ⦄ := by
  have hbound := Slice.length_ineq self.input
  simp only [cursorByte, run_bind_liftR, run_if, run_pure, run_bind_readByte]
  apply WP.spec_bind (cursor_remaining_refines self hi)
  intro remaining hr
  step*
  all_goals simp_all [cursorInvariant]
  all_goals scalar_tac

set_option maxHeartbeats 2000000 in
theorem cursor64_reads (self : Generated.cursor.Cursor) (policy : Generated.decode.DecodePolicy)
    (reads : Nat) (hi : cursorInvariant self) :
    (cursor64 decoder64 self policy).run reads ⦃ result => result.2 ≤ reads + 12 ⦄ := by
  have hbound := Slice.length_ineq self.input
  have hpos : self.position.val ≤ self.input.length := hi
  simp only [cursor64, run_bind_liftR]
  apply WP.spec_bind (cursor_remaining_bytes_refines self hi)
  intro input hs
  rw [run_bind]
  simp only [decoder64]
  apply WP.spec_bind (prefix64_contract input policy reads)
  rintro ⟨result, reads'⟩ ⟨he, hc, hconsumed⟩
  cases result with
  | Err error => simpa using hc
  | Ok decoded =>
    simp only [consumed] at hconsumed
    change ((do
      let position ← liftR (self.position + decoded.consumed)
      pure (core.result.Result.Ok decoded, { self with position })) :
        Metered ((core.result.Result (Generated.decode.Decoded U64) Generated.cursor.CursorError) ×
          Generated.cursor.Cursor)).run reads' ⦃
        result => result.2 ≤ reads + 12 ⦄
    simp only [run_bind_liftR, run_pure]
    step*

set_option maxHeartbeats 2000000 in
theorem cursor32_reads (self : Generated.cursor.Cursor) (policy : Generated.decode.DecodePolicy)
    (reads : Nat) (hi : cursorInvariant self) :
    (cursor32 scan32 self policy).run reads ⦃ result => result.2 ≤ reads + 5 ⦄ := by
  have hbound := Slice.length_ineq self.input
  have hpos : self.position.val ≤ self.input.length := hi
  simp only [cursor32, run_bind_liftR]
  apply WP.spec_bind (cursor_remaining_bytes_refines self hi)
  intro input hs
  rw [run_bind]
  apply WP.spec_bind (scan32_contract input policy reads)
  rintro ⟨result, reads'⟩ ⟨he, hc⟩
  have hconsumed := decode_u32_consumption_bounded input policy
  rw [he] at hconsumed
  simp only [WP.spec_ok] at hconsumed
  cases result with
  | Err error => simpa using hc
  | Ok decoded =>
    simp only [referenceOutcome32, Reference.consumed] at hconsumed
    change ((do
      let position ← liftR (self.position + decoded.consumed)
      pure (core.result.Result.Ok decoded, { self with position })) :
        Metered ((core.result.Result (Generated.decode.Decoded U32) Generated.cursor.CursorError) ×
          Generated.cursor.Cursor)).run reads' ⦃
        result => result.2 ≤ reads + 5 ⦄
    simp only [run_bind_liftR, run_pure]
    step*


def actionBudget : CursorAction → Nat
  | .readByte => 1
  | .readU32 _ => 5
  | .readU64 _ => 12
  | _ => 0

/-- Zero-charge methods use the reviewed byte-free call graph. Its digests are
    pinned by access-model.json and checked by generate-access-model. -/
def cursorAction (self : Generated.cursor.Cursor) (action : CursorAction) : Metered Generated.cursor.Cursor :=
  match action with
  | .readByte => do let result ← cursorByte self; pure result.2
  | .readU32 policy => do let result ← cursor32 scan32 self policy; pure result.2
  | .readU64 policy => do let result ← cursor64 decoder64 self policy; pure result.2
  | _ => liftR (cursorStep self action)

theorem cursorAction_erases (self : Generated.cursor.Cursor) (action : CursorAction) (reads : Nat) :
    erase (cursorAction self action) reads = cursorStep self action := by
  cases action <;> simp only [cursorAction, erase_map, erase_liftR,
    cursorByte_erases, cursor32_erases, cursor64_erases, cursorStep]

theorem cursorAction_budget (self : Generated.cursor.Cursor) (action : CursorAction)
    (reads : Nat) (hi : cursorInvariant self) :
    (cursorAction self action).run reads ⦃ result => result.2 ≤ reads + actionBudget action ⦄ := by
  cases action with
  | readByte =>
    simp only [cursorAction, run_bind]
    apply WP.spec_bind (cursorByte_reads self reads hi)
    rintro ⟨result, count⟩ hr
    simpa [run_pure, actionBudget] using hr
  | readU32 policy =>
    simp only [cursorAction, run_bind]
    apply WP.spec_bind (cursor32_reads self policy reads hi)
    rintro ⟨result, count⟩ hr
    simpa [run_pure, actionBudget] using hr
  | readU64 policy =>
    simp only [cursorAction, run_bind]
    apply WP.spec_bind (cursor64_reads self policy reads hi)
    rintro ⟨result, count⟩ hr
    simpa [run_pure, actionBudget] using hr
  | _ =>
    simp only [cursorAction, liftR]
    apply WP.spec_bind (cursor_step_preserves self _ hi)
    intro result _
    simp [actionBudget]

theorem cursorAction_contract (self : Generated.cursor.Cursor) (action : CursorAction)
    (reads : Nat) (hi : cursorInvariant self) :
    (cursorAction self action).run reads ⦃ result =>
      cursorInvariant result.1 ∧ result.1.input = self.input ∧
      result.2 ≤ reads + actionBudget action ⦄ := by
  have hout := spec_of_erase (cursorAction self action) reads _
    (by rw [cursorAction_erases]; exact cursor_step_preserves self action hi)
  apply WP.spec_mono (WP.spec_and hout (cursorAction_budget self action reads hi))
  intro result hr
  exact ⟨hr.1.1, hr.1.2, hr.2⟩

def cursorSequence (self : Generated.cursor.Cursor) : List CursorAction → Metered Generated.cursor.Cursor
  | [] => pure self
  | action :: rest => do
      let next ← cursorAction self action
      cursorSequence next rest

theorem cursorSequence_erases (self : Generated.cursor.Cursor) (actions : List CursorAction) (reads : Nat) :
    erase (cursorSequence self actions) reads = cursorRun self actions := by
  induction actions generalizing self reads with
  | nil => simp [cursorSequence, cursorRun]
  | cons action rest ih =>
    unfold cursorSequence cursorRun
    rw [erase_bind _ _ (fun next => cursorRun next rest) reads (fun next count => ih next count)]
    rw [cursorAction_erases]

theorem cursorSequence_reads (self : Generated.cursor.Cursor) (actions : List CursorAction)
    (reads : Nat) (hi : cursorInvariant self) :
    (cursorSequence self actions).run reads ⦃ result =>
      cursorInvariant result.1 ∧ result.1.input = self.input ∧
      result.2 ≤ reads + (actions.map actionBudget).sum ⦄ := by
  induction actions generalizing self reads with
  | nil => simp [cursorSequence, run_pure, hi]
  | cons action rest ih =>
    simp only [cursorSequence, run_bind]
    apply WP.spec_bind (cursorAction_contract self action reads hi)
    rintro ⟨next, reads'⟩ ⟨hn, hinput, hcost⟩
    apply WP.spec_mono (ih next reads' hn)
    intro result hr
    refine ⟨hr.1, hr.2.1.trans hinput, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    omega

end Bited.SourceAccess
