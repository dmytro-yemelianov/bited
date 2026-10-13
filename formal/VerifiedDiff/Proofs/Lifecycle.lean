import VerifiedDiff.Spec.Lifecycle

/-! Safety of the commit lifecycle and its issuer, proved over the specification
    (ADR 0021). -/

namespace VerifiedDiff.Spec.Lifecycle

theorem admit_tentative (identity expected : Nat) :
    (admit identity expected).phase = .tentative := rfl

theorem admit_identity (identity expected : Nat) :
    (admit identity expected).identity = identity := rfl

/-- A commit succeeds only from the authorized phase, and names exactly the admitted
    identity and the authorized destination. -/
theorem commit_requires_authorization (s s' : State) (artifact destination : Nat)
    (h : step s (.commit artifact destination) = .ok s') :
    s.phase = .authorized ∧ s'.phase = .committed ∧
      artifact = s.identity ∧ destination = s.destination := by
  simp only [step] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i h1 h2 h3
        cases h
        obtain ⟨ha, hb⟩ := not_or.mp h3
        exact ⟨Classical.not_not.mp h2, rfl, Classical.not_not.mp ha, Classical.not_not.mp hb⟩

/-- Cancellation succeeds only before the authorization is outstanding. -/
theorem cancel_only_before_authorization (s s' : State) (h : step s .cancel = .ok s') :
    (s.phase = .tentative ∨ s.phase = .sealed ∨ s.phase = .validated) ∧
      s'.phase = .cancelled := by
  rcases s with ⟨p, e, i, d⟩
  cases p <;> simp only [step] at h <;> cases h <;> simp

/-- Once the authorization is outstanding, cancellation is cut off. -/
theorem authorized_cancel_cutoff (s : State) (h : s.phase = .authorized) :
    step s .cancel = .error .cutoff := by
  rcases s with ⟨p, e, i, d⟩
  simp only at h
  subst h
  rfl

/-- A committed lifecycle refuses every further event: the commit is single-use. -/
theorem committed_is_final (s : State) (h : s.phase = .committed) (e : Event) :
    ∃ err, step s e = .error err := by
  rcases s with ⟨p, e0, i, d⟩
  simp only at h
  subst h
  cases e
  · exact ⟨.phase, by simp [step]⟩
  · exact ⟨.phase, by simp [step]⟩
  · exact ⟨.phase, by simp [step]⟩
  · exact ⟨.phase, by simp [step]⟩
  · exact ⟨.duplicate, by simp [step]⟩

/-- A rejected artifact is terminal: every event is refused. -/
theorem rejected_is_final (s : State) (h : s.phase = .rejected) (e : Event) :
    ∃ err, step s e = .error err := by
  rcases s with ⟨p, e0, i, d⟩
  simp only at h
  subst h
  cases e
  · exact ⟨.phase, by simp [step]⟩
  · exact ⟨.phase, by simp [step]⟩
  · exact ⟨.phase, by simp [step]⟩
  · exact ⟨.phase, by simp [step]⟩
  · exact ⟨.phase, by simp [step]⟩

/-- A cancelled lifecycle is terminal: every event is refused. -/
theorem cancelled_is_final (s : State) (h : s.phase = .cancelled) (e : Event) :
    ∃ err, step s e = .error err := by
  rcases s with ⟨p, e0, i, d⟩
  simp only at h
  subst h
  cases e
  · exact ⟨.phase, by simp [step]⟩
  · exact ⟨.phase, by simp [step]⟩
  · exact ⟨.phase, by simp [step]⟩
  · exact ⟨.phase, by simp [step]⟩
  · exact ⟨.phase, by simp [step]⟩

/-- Authorization requires a validated artifact: final validation is separate from
    sealing and from the tentative admission. -/
theorem authorize_requires_validation (s s' : State) (d : Nat)
    (h : step s (.authorize d) = .ok s') :
    s.phase = .validated ∧ s'.phase = .authorized ∧ s'.destination = d := by
  simp only [step] at h
  split at h
  · simp at h
  · rename_i h1
    cases h
    exact ⟨Classical.not_not.mp h1, rfl, rfl⟩

theorem validate_requires_seal (s s' : State) (ok : Bool) (h : step s (.validate ok) = .ok s') :
    s.phase = .sealed := by
  simp only [step] at h
  split at h
  · simp at h
  · rename_i h1
    exact Classical.not_not.mp h1

/-- A successful seal comes from the tentative phase with the admitted length, and
    keeps the admitted identity. -/
theorem seal_requires_tentative (s s' : State) (len : Nat)
    (h : step s (.seal len) = .ok s') :
    s.phase = .tentative ∧ len = s.expected ∧ s'.phase = .sealed ∧
      s'.identity = s.identity := by
  simp only [step] at h
  split at h
  · simp at h
  · rename_i h1
    split at h
    · simp at h
    · rename_i h2
      cases h
      exact ⟨Classical.not_not.mp h1, Classical.not_not.mp h2, rfl, rfl⟩

/-- An issue succeeds exactly when an identity remains below the bound: it gives the
    next identity, and the successor issuer continues after it, under the same bound. -/
theorem issue_fresh (i : Issuer) (n : Nat) (i' : Issuer)
    (h : issue i = .ok (n, i')) :
    n = i.next ∧ n < i.last ∧ i'.next = n + 1 ∧ i'.last = i.last := by
  unfold issue at h
  split at h
  · rename_i hl
    cases h
    exact ⟨rfl, hl, rfl, rfl⟩
  · simp at h

/-- An exhausted issuer refuses to issue, with the typed exhaustion error. -/
theorem issue_exhausted (i : Issuer) (he : i.last ≤ i.next) :
    issue i = .error .exhausted := by
  unfold issue
  have hn : ¬ i.next < i.last := Nat.not_lt.mpr he
  simp only [hn, if_false]

/-- Identities from one issuer strictly increase, so no identity is ever issued twice. -/
theorem issued_identities_increase (i i' i'' : Issuer) (a b : Nat)
    (h1 : issue i = .ok (a, i')) (h2 : issue i' = .ok (b, i'')) : a < b := by
  obtain ⟨ha, _, hn, _⟩ := issue_fresh i a i' h1
  obtain ⟨hb, _, _, _⟩ := issue_fresh i' b i'' h2
  omega

end VerifiedDiff.Spec.Lifecycle
