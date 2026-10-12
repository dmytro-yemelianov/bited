import VerifiedDiff.Spec.Fuel
import Aeneas

namespace VerifiedDiff.Spec.Fuel

theorem create_ok_iff (total cleanup : Nat) (s : Ledger) :
    create total cleanup = .ok s ↔
      cleanup ≤ total ∧ s = ⟨total - cleanup, cleanup, 0, false, false⟩ := by
  simp only [create]
  split_ifs <;> simp_all [eq_comm]

theorem create_valid (total cleanup max : Nat) (s : Ledger)
    (ht : total ≤ max) (h : create total cleanup = .ok s) :
    Valid max s ∧ potential s = total := by
  obtain ⟨hc, rfl⟩ := (create_ok_iff total cleanup s).mp h
  simp [Valid, potential]
  omega

theorem reserve_valid (s : Ledger) (requested minimum max : Nat)
    (h : Valid max s) : Valid max (reserve s requested minimum).2 ∧
      potential (reserve s requested minimum).2 = potential s := by
  unfold reserve
  split_ifs <;> simp_all [Valid, potential, balance]

theorem reserve_success (s : Ledger) (requested minimum grant : Nat) (t : Ledger)
    (h : reserve s requested minimum = (.ok grant, t)) :
    grant ≤ requested ∧ grant ≤ balance s ∧ minimum > 0 ∧
      (requested > 0 → minimum ≤ grant) ∧
      t = { s with grant, active := true } := by
  unfold reserve at h
  split_ifs at h <;> simp at h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals simp_all
  all_goals omega

theorem reserve_exhausted (s : Ledger) (requested minimum : Nat)
    (ha : s.active = false) (hm : minimum > 0) (hr : requested > 0)
    (hb : balance s < minimum) :
    reserve s requested minimum = (.error .exhausted, s) := by
  simp [reserve, ha, Nat.ne_of_gt hm, Nat.ne_of_gt hr, hb]

theorem reserve_progress (s : Ledger) (requested minimum : Nat)
    (ha : s.active = false) (hm : minimum > 0)
    (hr : minimum ≤ requested) (hb : minimum ≤ balance s) :
    reserve s requested minimum =
      (.ok (min requested (balance s)),
        { s with grant := min requested (balance s), active := true }) := by
  have hn : requested ≠ 0 := by omega
  simp [reserve, ha, Nat.ne_of_gt hm, hn, Nat.not_lt.mpr hb, Nat.not_lt.mpr hr]

theorem reserve_error (s : Ledger) (requested minimum : Nat) (e : Error) (t : Ledger)
    (h : reserve s requested minimum = (.error e, t)) : t = s := by
  unfold reserve at h
  split_ifs at h <;> simp_all

theorem settle_valid (s : Ledger) (used max : Nat) (h : Valid max s) :
    Valid max (settle s used).2 ∧ potential (settle s used).2 ≤ potential s := by
  have hp : s.computation + s.cleanup ≤ max := h.1
  unfold settle
  split_ifs <;> simp_all [Valid, potential]
  all_goals omega

theorem settle_charges (s : Ledger) (used max : Nat) (t : Ledger)
    (hv : Valid max s) (h : settle s used = (.ok (), t)) :
    potential t + used = potential s ∧ t.active = false ∧ t.grant = 0 ∧
      t.cleaning = s.cleaning ∧
      (s.cleaning = false → t.cleanup = s.cleanup) ∧
      (s.cleaning = true → t.computation = s.computation) := by
  have hg := hv.2
  unfold settle at h
  split_ifs at h <;> simp at h
  all_goals subst t
  all_goals simp only [Valid, potential, balance] at hv hg ⊢
  all_goals split_ifs at hv hg <;> simp_all
  all_goals omega

theorem cleanup_valid (s : Ledger) (max : Nat) (h : Valid max s) :
    Valid max (startCleanup s).2 ∧ potential (startCleanup s).2 = potential s := by
  unfold startCleanup
  split_ifs <;> simp_all [Valid, potential]

theorem settle_error (s : Ledger) (used : Nat) (e : Error) (t : Ledger)
    (h : settle s used = (.error e, t)) : t = s := by
  unfold settle at h
  split_ifs at h <;> simp_all

theorem cleanup_error (s : Ledger) (e : Error) (t : Ledger)
    (h : startCleanup s = (.error e, t)) : t = s := by
  unfold startCleanup at h
  split_ifs at h <;> simp_all

theorem cleanup_irreversible (s : Ledger) (t : Ledger)
    (h : startCleanup s = (.ok (), t)) :
    t.cleaning = true ∧ t.computation = s.computation ∧ t.cleanup = s.cleanup := by
  unfold startCleanup at h
  split_ifs at h <;> simp at h
  subst t; simp

theorem next_valid (s : Ledger) (a : Action) (max : Nat) (h : Valid max s) :
    Valid max (next s a) ∧ potential (next s a) ≤ potential s := by
  cases a with
  | reserve requested minimum =>
    obtain ⟨hv, hp⟩ := reserve_valid s requested minimum max h
    exact ⟨hv, Nat.le_of_eq hp⟩
  | settle used => exact settle_valid s used max h
  | startCleanup =>
    obtain ⟨hv, hp⟩ := cleanup_valid s max h
    exact ⟨hv, Nat.le_of_eq hp⟩

theorem run_bounded (s : Ledger) (actions : List Action) (max : Nat)
    (h : Valid max s) :
    Valid max (run s actions) ∧ potential (run s actions) ≤ potential s := by
  induction actions generalizing s with
  | nil => exact ⟨h, Nat.le_refl _⟩
  | cons a rest ih =>
    obtain ⟨hv, hp⟩ := next_valid s a max h
    obtain ⟨hr, hb⟩ := ih (next s a) hv
    exact ⟨hr, hb.trans hp⟩

theorem run_cleanup (s : Ledger) (actions : List Action) (h : s.cleaning = true) :
    (run s actions).cleaning = true := by
  induction actions generalizing s with
  | nil => exact h
  | cons a rest ih =>
    apply ih
    cases a <;> unfold next reserve settle startCleanup
    all_goals split_ifs <;> simp_all
    all_goals split_ifs <;> simp_all

end VerifiedDiff.Spec.Fuel
