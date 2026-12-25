import Bited.Cost.Cursor

namespace Bited.Parsers.Accounting
open Aeneas Aeneas.Std Aeneas.Std.Result Bited.SourceAccess

/-- A read bound on successful traces. Totality is proved separately by erasure
    to the source refinement, so impossible panic arms need no duplicated proof. -/
def ReadBound (action : Metered α) (budget : Nat) : Prop :=
  ∀ before value after, action.run before = .ok (value, after) → after ≤ before + budget

theorem bound_pure (value : α) : ReadBound (pure value) 0 := by
  intro before result after he
  simp [run_pure] at he
  rcases he with ⟨_, rfl⟩
  exact Nat.le_refl _

theorem bound_liftR (action : Result α) : ReadBound (liftR action) 0 := by
  intro before result after he
  cases ha : action <;> simp_all [liftR]

theorem bound_bind {action : Metered α} {next : α → Metered β} {left right : Nat}
    (ha : ReadBound action left) (hb : ∀ value, ReadBound (next value) right) :
    ReadBound (action >>= next) (left + right) := by
  intro before result after he
  rw [run_bind] at he
  cases hx : action.run before with
  | ret pair =>
    rcases pair with ⟨value, count⟩
    simp only [hx, bind_ok] at he
    have hleft := ha before value count hx
    have hright := hb value count result after he
    omega
  | vis effect continuation => simp [hx] at he
  | div => simp [hx] at he

theorem bound_bind_zero {action : Metered α} {next : α → Metered β}
    (ha : ReadBound action 0) (hb : ∀ value, ReadBound (next value) 0) :
    ReadBound (action >>= next) 0 := bound_bind ha hb

theorem bound_mono {action : Metered α} {small large : Nat}
    (h : ReadBound action small) (hb : small ≤ large) : ReadBound action large := by
  intro before result after he
  have := h before result after he
  omega

theorem bound_of_spec {action : Metered α} {budget : Nat}
    (h : ∀ before, action.run before ⦃ result => result.2 ≤ before + budget ⦄) : ReadBound action budget := by
  intro before result after he
  have hp := h before
  simpa [he] using hp

def Erases (action : Metered α) (source : Result α) : Prop :=
  ∀ before, erase action before = source

theorem erases_pure (value : α) : Erases (pure value) (.ok value) := erase_pure value
theorem erases_liftR (source : Result α) : Erases (liftR source) source := erase_liftR source

theorem erases_bind {action : Metered α} {source : Result α}
    {next : α → Metered β} {sourceNext : α → Result β}
    (ha : Erases action source) (hb : ∀ value, Erases (next value) (sourceNext value)) :
    Erases (action >>= next) (do let value ← source; sourceNext value) := by
  intro before
  rw [erase_bind action next sourceNext before hb, ha before]

theorem total_bound {action : Metered α} {source : Result α} {post : α → Prop} {budget : Nat}
    (he : Erases action source) (hb : ReadBound action budget) (hs : source ⦃ result => post result ⦄)
    (before : Nat) :
    action.run before ⦃ result => post result.1 ∧ result.2 ≤ before + budget ⦄ := by
  have ht := spec_self (spec_of_erase action before post (by rw [he]; exact hs))
  apply WP.spec_mono ht
  rintro ⟨value, after⟩ ⟨hr, hp⟩
  exact ⟨hp, hb before value after hr⟩

end Bited.Parsers.Accounting
