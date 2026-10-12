import VerifiedDiff.Spec.Coordinator
import VerifiedDiff.Proofs.Fuel
import Aeneas

namespace VerifiedDiff.Spec.Fuel

theorem settle_cleaning (s : Ledger) (used : Nat) :
    (settle s used).2.cleaning = s.cleaning := by
  unfold settle
  split_ifs <;> rfl

end VerifiedDiff.Spec.Fuel

namespace VerifiedDiff.Spec.Coordinator

theorem admit_ok_iff (job : JobRef) (total cleanup : Nat) (c : Coordinator) :
    admit job total cleanup = .ok c ↔
      cleanup ≤ total ∧ c = ⟨job, ⟨total - cleanup, cleanup, 0, false, false⟩, .preparing⟩ := by
  unfold admit Fuel.create
  split_ifs with h
  · simp [Nat.not_le.mpr h]
  · simp [Nat.le_of_not_lt h, eq_comm]

theorem admit_valid (job : JobRef) (total cleanup max : Nat) (c : Coordinator)
    (ht : total ≤ max) (h : admit job total cleanup = .ok c) :
    Valid max c ∧ Fuel.potential c.ledger = total ∧ c.phase = .preparing ∧ c.job = job := by
  obtain ⟨hc, rfl⟩ := (admit_ok_iff job total cleanup c).mp h
  simp [Valid, Fuel.Valid, Fuel.potential]
  omega

theorem reserve_valid (c : Coordinator) (who : JobRef) (requested minimum max : Nat)
    (h : Valid max c) : Valid max (reserve c who requested minimum).2 ∧
      Fuel.potential (reserve c who requested minimum).2.ledger = Fuel.potential c.ledger := by
  unfold reserve
  split_ifs with hcorr hterm
  · exact ⟨h, rfl⟩
  · exact ⟨h, rfl⟩
  · cases hr : Fuel.reserve c.ledger requested minimum with
    | mk res ledger =>
      cases res with
      | ok grant =>
        obtain ⟨hv, hp⟩ := Fuel.reserve_valid c.ledger requested minimum max h
        rw [hr] at hv hp
        exact ⟨hv, hp⟩
      | error e => exact ⟨h, rfl⟩

theorem reserve_success (c : Coordinator) (who : JobRef) (requested minimum grant : Nat)
    (t : Coordinator) (h : reserve c who requested minimum = (.ok grant, t)) :
    grant ≤ requested ∧ grant ≤ Fuel.balance c.ledger ∧ minimum > 0 ∧
      (requested > 0 → minimum ≤ grant) ∧ t.phase = c.phase ∧ t.job = c.job ∧
      t.ledger = { c.ledger with grant, active := true } := by
  unfold reserve at h
  split_ifs at h with hcorr hterm
  · simp at h
  · simp at h
  · cases hr : Fuel.reserve c.ledger requested minimum with
    | mk res ledger =>
      cases res with
      | ok g =>
        simp [hr] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hg1, hg2, hm, hg3, hled⟩ :=
          Fuel.reserve_success c.ledger requested minimum g ledger hr
        exact ⟨hg1, hg2, hm, hg3, rfl, rfl, hled⟩
      | error e => simp [hr] at h

theorem reserve_terminal (c : Coordinator) (who : JobRef) (requested minimum : Nat)
    (hcorr : correlated c who = true) (hp : c.phase = .done ∨ c.phase = .failed) :
    reserve c who requested minimum = (.error .terminal, c) := by
  rcases hp with hp | hp <;> simp [reserve, hcorr, hp]

theorem reserve_correlation (c : Coordinator) (who : JobRef) (requested minimum : Nat)
    (hcorr : correlated c who = false) :
    reserve c who requested minimum = (.error .correlation, c) := by
  simp [reserve, hcorr]

theorem reserve_error (c : Coordinator) (who : JobRef) (requested minimum : Nat)
    (e : Error) (t : Coordinator)
    (h : reserve c who requested minimum = (.error e, t)) : t = c := by
  unfold reserve at h
  split_ifs at h with hcorr hterm
  · simp_all
  · simp_all
  · cases hr : Fuel.reserve c.ledger requested minimum with
    | mk res ledger =>
      cases res with
      | ok g => simp [hr] at h
      | error fe => simp [hr] at h; exact h.2.symm

theorem settle_valid (c : Coordinator) (who : JobRef) (used max : Nat) (h : Valid max c) :
    Valid max (settle c who used).2 ∧
      Fuel.potential (settle c who used).2.ledger ≤ Fuel.potential c.ledger := by
  unfold settle
  split_ifs with hcorr
  · exact ⟨h, Nat.le_refl _⟩
  · cases hs : Fuel.settle c.ledger used with
    | mk res ledger =>
      cases res with
      | ok u =>
        obtain ⟨hv, hp⟩ := Fuel.settle_valid c.ledger used max h
        rw [hs] at hv hp
        exact ⟨hv, hp⟩
      | error e => exact ⟨h, Nat.le_refl _⟩

theorem settle_charges (c : Coordinator) (who : JobRef) (used max : Nat) (t : Coordinator)
    (hv : Valid max c) (h : settle c who used = (.ok (), t)) :
    Fuel.potential t.ledger + used = Fuel.potential c.ledger ∧ t.phase = c.phase ∧
      t.job = c.job ∧ t.ledger.active = false ∧ t.ledger.grant = 0 ∧
      t.ledger.cleaning = c.ledger.cleaning ∧
      (c.ledger.cleaning = false → t.ledger.cleanup = c.ledger.cleanup) ∧
      (c.ledger.cleaning = true → t.ledger.computation = c.ledger.computation) := by
  unfold settle at h
  split_ifs at h with hcorr
  · simp at h
  · cases hs : Fuel.settle c.ledger used with
    | mk res ledger =>
      cases res with
      | ok u =>
        simp [hs] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hp, ha, hg, hcl, h1, h2⟩ :=
          Fuel.settle_charges c.ledger used max ledger hv hs
        exact ⟨hp, rfl, rfl, ha, hg, hcl, h1, h2⟩
      | error e => simp [hs] at h

theorem settle_error (c : Coordinator) (who : JobRef) (used : Nat) (e : Error)
    (t : Coordinator) (h : settle c who used = (.error e, t)) : t = c := by
  unfold settle at h
  split_ifs at h with hcorr
  · simp_all
  · cases hs : Fuel.settle c.ledger used with
    | mk res ledger =>
      cases res with
      | ok u => simp [hs] at h
      | error fe => simp [hs] at h; exact h.2.symm

theorem enter_success (c : Coordinator) (who : JobRef) (prev dst : Phase)
    (hcorr : correlated c who = true) (hp : c.phase = prev) (ha : c.ledger.active = false) :
    enter c who prev dst = (.ok (), { c with phase := dst }) := by
  simp [enter, hcorr, hp, ha]

theorem enter_wrong_phase (c : Coordinator) (who : JobRef) (prev dst : Phase)
    (hcorr : correlated c who = true) (hp : c.phase != prev) :
    enter c who prev dst = (.error .phase, c) := by
  simp [enter, hcorr, hp]

theorem enter_blocked (c : Coordinator) (who : JobRef) (prev dst : Phase)
    (hcorr : correlated c who = true) (hp : c.phase = prev) (ha : c.ledger.active = true) :
    enter c who prev dst = (.error (.fuel .activeGrant), c) := by
  simp [enter, hcorr, hp, ha]

theorem enter_correlation (c : Coordinator) (who : JobRef) (prev dst : Phase)
    (hcorr : correlated c who = false) :
    enter c who prev dst = (.error .correlation, c) := by
  simp [enter, hcorr]

theorem enter_error (c : Coordinator) (who : JobRef) (prev dst : Phase) (e : Error)
    (t : Coordinator) (h : enter c who prev dst = (.error e, t)) : t = c := by
  unfold enter at h
  split_ifs at h <;> simp_all

theorem enter_valid (c : Coordinator) (who : JobRef) (prev dst : Phase) (max : Nat)
    (h : Valid max c) : Valid max (enter c who prev dst).2 ∧
      Fuel.potential (enter c who prev dst).2.ledger = Fuel.potential c.ledger := by
  unfold enter
  split_ifs <;> simp_all [Valid]

theorem cleanup_success (c : Coordinator) (who : JobRef)
    (hcorr : correlated c who = true) (hp : c.phase ≠ .done) (ha : c.ledger.active = false) :
    startCleanup c who =
      (.ok (), { c with ledger := { c.ledger with cleaning := true }, phase := .cleaning }) := by
  simp [startCleanup, hcorr, hp, ha, Fuel.startCleanup]

theorem cleanup_idempotent (c : Coordinator) (who : JobRef)
    (hcorr : correlated c who = true) (hp : c.phase = .cleaning)
    (hcl : c.ledger.cleaning = true) (ha : c.ledger.active = false) :
    startCleanup c who = (.ok (), c) := by
  cases c with | mk job ledger phase
  cases ledger with | mk computation cleanup grant active cleaning
  simp only [] at hp ha hcl
  simp only [startCleanup, Fuel.startCleanup, hcorr]
  simp [hp, ha, hcl]

theorem cleanup_terminal (c : Coordinator) (who : JobRef)
    (hcorr : correlated c who = true) (hp : c.phase = .done) :
    startCleanup c who = (.error .terminal, c) := by
  simp [startCleanup, hcorr, hp]

theorem cleanup_error (c : Coordinator) (who : JobRef) (e : Error) (t : Coordinator)
    (h : startCleanup c who = (.error e, t)) : t = c := by
  unfold startCleanup at h
  split_ifs at h with hcorr hterm
  · simp_all
  · simp_all
  · cases hs : Fuel.startCleanup c.ledger with
    | mk res ledger =>
      cases res with
      | ok u => simp [hs] at h
      | error fe => simp [hs] at h; exact h.2.symm

theorem cleanup_valid (c : Coordinator) (who : JobRef) (max : Nat) (h : Valid max c) :
    Valid max (startCleanup c who).2 ∧
      Fuel.potential (startCleanup c who).2.ledger = Fuel.potential c.ledger := by
  unfold startCleanup
  split_ifs with hcorr hterm
  · exact ⟨h, rfl⟩
  · exact ⟨h, rfl⟩
  · cases hs : Fuel.startCleanup c.ledger with
    | mk res ledger =>
      cases res with
      | ok u =>
        obtain ⟨hv, hp⟩ := Fuel.cleanup_valid c.ledger max h
        rw [hs] at hv hp
        exact ⟨hv, hp⟩
      | error e => exact ⟨h, rfl⟩

theorem fail_latches (c : Coordinator) (who : JobRef)
    (hcorr : correlated c who = true) (hp : computation c.phase = true)
    (ha : c.ledger.active = false) :
    fail c who = (.ok (), { c with phase := .failed }) := by
  simp [fail, hcorr, hp, ha]

theorem fail_idempotent (c : Coordinator) (who : JobRef)
    (hcorr : correlated c who = true) (hp : c.phase = .failed) (ha : c.ledger.active = false) :
    fail c who = (.ok (), c) := by
  cases c with | mk job ledger phase
  simp only [] at hp ha
  simp only [fail, hcorr]
  simp [hp, ha]

theorem fail_rejects (c : Coordinator) (who : JobRef)
    (hcorr : correlated c who = true) (hp : computation c.phase = false)
    (hne : c.phase != .failed) :
    fail c who = (.error .phase, c) := by
  simp [fail, hcorr, hp, hne]

theorem fail_blocked (c : Coordinator) (who : JobRef)
    (hcorr : correlated c who = true) (hp : computation c.phase = true)
    (ha : c.ledger.active = true) :
    fail c who = (.error (.fuel .activeGrant), c) := by
  simp [fail, hcorr, hp, ha]

theorem fail_blocks_reserve (c : Coordinator) (who : JobRef) (requested minimum : Nat)
    (hcorr : correlated c who = true) (hp : c.phase = .failed) :
    reserve c who requested minimum = (.error .terminal, c) := by
  simp [reserve, hcorr, hp]

theorem fail_error (c : Coordinator) (who : JobRef) (e : Error) (t : Coordinator)
    (h : fail c who = (.error e, t)) : t = c := by
  unfold fail at h
  split_ifs at h <;> simp_all

theorem fail_valid (c : Coordinator) (who : JobRef) (max : Nat) (h : Valid max c) :
    Valid max (fail c who).2 ∧
      Fuel.potential (fail c who).2.ledger = Fuel.potential c.ledger := by
  unfold fail
  split_ifs <;> simp_all [Valid]

theorem finish_success (c : Coordinator) (who : JobRef)
    (hcorr : correlated c who = true) (hp : c.phase = .cleaning)
    (ha : c.ledger.active = false) :
    finish c who = (.ok (), { c with phase := .done }) := by
  simp [finish, hcorr, hp, ha]

theorem finish_error (c : Coordinator) (who : JobRef) (e : Error) (t : Coordinator)
    (h : finish c who = (.error e, t)) : t = c := by
  unfold finish at h
  split_ifs at h <;> simp_all

theorem finish_valid (c : Coordinator) (who : JobRef) (max : Nat) (h : Valid max c) :
    Valid max (finish c who).2 ∧
      Fuel.potential (finish c who).2.ledger = Fuel.potential c.ledger := by
  unfold finish
  split_ifs <;> simp_all [Valid]

theorem terminal_identity (c : Coordinator) (who : JobRef) (requested minimum used : Nat)
    (hcorr : correlated c who = true) (hp : c.phase = .done) (ha : c.ledger.active = false) :
    reserve c who requested minimum = (.error .terminal, c) ∧
    settle c who used = (.error (.fuel .noGrant), c) ∧
    enterDiffing c who = (.error .phase, c) ∧
    enterChecking c who = (.error .phase, c) ∧
    enterEncoding c who = (.error .phase, c) ∧
    startCleanup c who = (.error .terminal, c) ∧
    fail c who = (.error .phase, c) ∧
    finish c who = (.error .phase, c) := by
  have hsettle : settle c who used = (.error (.fuel .noGrant), c) := by
    simp [settle, hcorr, Fuel.settle, ha]
  simp [reserve, enterDiffing, enterChecking, enterEncoding, startCleanup, fail, finish,
    enter, hcorr, hp, computation, hsettle]

theorem reserve_phase (c : Coordinator) (who : JobRef) (requested minimum : Nat) :
    (reserve c who requested minimum).2.phase = c.phase := by
  unfold reserve
  split_ifs <;> simp_all
  cases Fuel.reserve c.ledger requested minimum with
  | mk res ledger =>
    cases res <;> simp_all

theorem settle_phase (c : Coordinator) (who : JobRef) (used : Nat) :
    (settle c who used).2.phase = c.phase := by
  unfold settle
  split_ifs <;> simp_all
  cases Fuel.settle c.ledger used with
  | mk res ledger =>
    cases res <;> simp_all

theorem next_valid (c : Coordinator) (a : Action) (max : Nat) (h : Valid max c) :
    Valid max (next c a) ∧ Fuel.potential (next c a).ledger ≤ Fuel.potential c.ledger := by
  cases a with
  | reserve who requested minimum =>
    obtain ⟨hv, hp⟩ := reserve_valid c who requested minimum max h
    exact ⟨hv, Nat.le_of_eq hp⟩
  | settle who used =>
    obtain ⟨hv, hp⟩ := settle_valid c who used max h
    exact ⟨hv, hp⟩
  | enterDiffing who =>
    obtain ⟨hv, hp⟩ := enter_valid c who .preparing .diffing max h
    exact ⟨hv, Nat.le_of_eq hp⟩
  | enterChecking who =>
    obtain ⟨hv, hp⟩ := enter_valid c who .diffing .checking max h
    exact ⟨hv, Nat.le_of_eq hp⟩
  | enterEncoding who =>
    obtain ⟨hv, hp⟩ := enter_valid c who .checking .encoding max h
    exact ⟨hv, Nat.le_of_eq hp⟩
  | startCleanup who =>
    obtain ⟨hv, hp⟩ := cleanup_valid c who max h
    exact ⟨hv, Nat.le_of_eq hp⟩
  | fail who =>
    obtain ⟨hv, hp⟩ := fail_valid c who max h
    exact ⟨hv, Nat.le_of_eq hp⟩
  | finish who =>
    obtain ⟨hv, hp⟩ := finish_valid c who max h
    exact ⟨hv, Nat.le_of_eq hp⟩

theorem run_bounded (c : Coordinator) (actions : List Action) (max : Nat)
    (h : Valid max c) :
    Valid max (run c actions) ∧ Fuel.potential (run c actions).ledger ≤ Fuel.potential c.ledger := by
  induction actions generalizing c with
  | nil => exact ⟨h, Nat.le_refl _⟩
  | cons a rest ih =>
    obtain ⟨hv, hp⟩ := next_valid c a max h
    obtain ⟨hr, hb⟩ := ih (next c a) hv
    exact ⟨hr, hb.trans hp⟩

theorem next_cleaning (c : Coordinator) (a : Action) (h : c.ledger.cleaning = true) :
    (next c a).ledger.cleaning = true := by
  cases a with
  | reserve who requested minimum =>
    show (reserve c who requested minimum).2.ledger.cleaning = true
    unfold reserve
    split_ifs with hcorr hterm
    · exact h
    · exact h
    · cases hr : Fuel.reserve c.ledger requested minimum with
      | mk res ledger =>
        cases res with
        | ok grant =>
          obtain ⟨_, _, _, _, hled⟩ :=
            Fuel.reserve_success c.ledger requested minimum grant ledger hr
          rw [hled]
          exact h
        | error e => exact h
  | settle who used =>
    show (settle c who used).2.ledger.cleaning = true
    unfold settle
    split_ifs with hcorr
    · exact h
    · cases hs : Fuel.settle c.ledger used with
      | mk res ledger =>
        cases res with
        | ok u =>
          have hc := Fuel.settle_cleaning c.ledger used
          rw [hs] at hc
          exact hc.trans h
        | error e => exact h
  | enterDiffing who =>
    show (enterDiffing c who).2.ledger.cleaning = true
    unfold enterDiffing enter
    split_ifs <;> exact h
  | enterChecking who =>
    show (enterChecking c who).2.ledger.cleaning = true
    unfold enterChecking enter
    split_ifs <;> exact h
  | enterEncoding who =>
    show (enterEncoding c who).2.ledger.cleaning = true
    unfold enterEncoding enter
    split_ifs <;> exact h
  | startCleanup who =>
    show (startCleanup c who).2.ledger.cleaning = true
    unfold startCleanup
    split_ifs with hcorr hterm
    · exact h
    · exact h
    · cases hs : Fuel.startCleanup c.ledger with
      | mk res ledger =>
        cases res with
        | ok u =>
          obtain ⟨hcl, _, _⟩ := Fuel.cleanup_irreversible c.ledger ledger hs
          exact hcl
        | error e => exact h
  | fail who =>
    show (fail c who).2.ledger.cleaning = true
    unfold fail
    split_ifs <;> exact h
  | finish who =>
    show (finish c who).2.ledger.cleaning = true
    unfold finish
    split_ifs <;> exact h

theorem run_cleanup (c : Coordinator) (actions : List Action) (h : c.ledger.cleaning = true) :
    (run c actions).ledger.cleaning = true := by
  induction actions generalizing c with
  | nil => exact h
  | cons a rest ih => exact ih (next c a) (next_cleaning c a h)

theorem next_done (c : Coordinator) (a : Action) (h : c.phase = .done) :
    (next c a).phase = .done := by
  cases a with
  | reserve who requested minimum => simp [next, reserve_phase, h]
  | settle who used => simp [next, settle_phase, h]
  | enterDiffing who => simp [next, enterDiffing, enter]; split_ifs <;> simp_all
  | enterChecking who => simp [next, enterChecking, enter]; split_ifs <;> simp_all
  | enterEncoding who => simp [next, enterEncoding, enter]; split_ifs <;> simp_all
  | startCleanup who => simp [next, startCleanup]; split_ifs <;> simp_all
  | fail who => simp [next, fail]; split_ifs <;> simp_all [computation]
  | finish who => simp [next, finish]; split_ifs <;> simp_all

theorem run_done (c : Coordinator) (actions : List Action) (h : c.phase = .done) :
    (run c actions).phase = .done := by
  induction actions generalizing c with
  | nil => exact h
  | cons a rest ih => exact ih (next c a) (next_done c a h)

theorem next_failed (c : Coordinator) (a : Action) (h : c.phase = .failed) :
    (next c a).phase = .failed ∨ (next c a).phase = .cleaning := by
  cases a with
  | reserve who requested minimum => simp [next, reserve_phase, h]
  | settle who used => simp [next, settle_phase, h]
  | enterDiffing who => simp [next, enterDiffing, enter]; split_ifs <;> simp_all
  | enterChecking who => simp [next, enterChecking, enter]; split_ifs <;> simp_all
  | enterEncoding who => simp [next, enterEncoding, enter]; split_ifs <;> simp_all
  | startCleanup who =>
    simp [next, startCleanup]
    split_ifs with hcorr hterm
    · simp_all
    · simp_all
    · cases hs : Fuel.startCleanup c.ledger with
      | mk res ledger =>
        cases res with
        | ok u => simp_all
        | error e => simp_all
  | fail who => simp [next, fail]; split_ifs <;> simp_all
  | finish who => simp [next, finish]; split_ifs <;> simp_all

theorem next_cleaning_phase (c : Coordinator) (a : Action) (h : c.phase = .cleaning) :
    (next c a).phase = .cleaning ∨ (next c a).phase = .done := by
  cases a with
  | reserve who requested minimum => simp [next, reserve_phase, h]
  | settle who used => simp [next, settle_phase, h]
  | enterDiffing who => simp [next, enterDiffing, enter]; split_ifs <;> simp_all
  | enterChecking who => simp [next, enterChecking, enter]; split_ifs <;> simp_all
  | enterEncoding who => simp [next, enterEncoding, enter]; split_ifs <;> simp_all
  | startCleanup who =>
    simp [next, startCleanup]
    split_ifs with hcorr hterm
    · simp_all
    · simp_all
    · cases hs : Fuel.startCleanup c.ledger with
      | mk res ledger =>
        cases res with
        | ok u => simp_all
        | error e => simp_all
  | fail who => simp [next, fail]; split_ifs <;> simp_all [computation]
  | finish who => simp [next, finish]; split_ifs <;> simp_all

theorem run_cleaning_phase (c : Coordinator) (actions : List Action) (h : c.phase = .cleaning) :
    (run c actions).phase = .cleaning ∨ (run c actions).phase = .done := by
  induction actions generalizing c with
  | nil => exact Or.inl h
  | cons a rest ih =>
    have hn := next_cleaning_phase c a h
    rcases hn with hn | hn
    · rcases ih (next c a) hn with hr | hr
      · exact Or.inl hr
      · exact Or.inr hr
    · exact Or.inr (run_done (next c a) rest hn)

theorem run_failed (c : Coordinator) (actions : List Action) (h : c.phase = .failed) :
    (run c actions).phase = .failed ∨ (run c actions).phase = .cleaning ∨
      (run c actions).phase = .done := by
  induction actions generalizing c with
  | nil => exact Or.inl h
  | cons a rest ih =>
    obtain hn := next_failed c a h
    rcases hn with hn | hn
    · rcases ih (next c a) hn with hr | hr | hr
      · exact Or.inl hr
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr hr)
    · have hc := run_cleaning_phase (next c a) rest hn
      rcases hc with hc | hc
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr hc)

end VerifiedDiff.Spec.Coordinator
