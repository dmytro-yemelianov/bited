import VerifiedDiff.Spec.Lifecycle

/-! Safety of the commit lifecycle, proved over the specification (ADR 0021). -/

namespace VerifiedDiff.Spec.Lifecycle

theorem admit_tentative (expected last : Nat) : (admit expected last).phase = .tentative := rfl

/-- A commit succeeds only from the authorized phase, and binds exactly the
    artifact and destination the authorization recorded. -/
theorem commit_requires_authorization (s s' : State) (artifact destination : Nat)
    (h : step s (.commit artifact destination) = .ok s') :
    s.phase = .authorized ∧ s'.phase = .committed ∧
      artifact = s.artifact ∧ destination = s.destination := by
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
  rcases s with ⟨p, e, n, l, a, d⟩
  cases p <;> simp only [step] at h <;> cases h <;> simp

/-- Once the authorization is outstanding, cancellation is cut off. -/
theorem authorized_cancel_cutoff (s : State) (h : s.phase = .authorized) :
    step s .cancel = .error .cutoff := by
  rcases s with ⟨p, e, n, l, a, d⟩
  simp only at h
  subst h
  rfl

/-- A committed lifecycle refuses every further event: the commit is single-use. -/
theorem committed_is_final (s : State) (h : s.phase = .committed) (e : Event) :
    ∃ err, step s e = .error err := by
  rcases s with ⟨p, e0, n, l, a, d⟩
  simp only at h
  subst h
  cases e
  · exact ⟨.phase, by simp [step]⟩
  · exact ⟨.phase, by simp [step]⟩
  · exact ⟨.phase, by simp [step]⟩
  · exact ⟨.phase, by simp [step]⟩
  · exact ⟨.duplicate, by simp [step]⟩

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

/-- A successful seal admits the expected length, from the tentative phase, and
    issues the next identity below the bound. -/
theorem seal_issues_next_identity (s s' : State) (len : Nat)
    (h : step s (.seal len) = .ok s') :
    s.phase = .tentative ∧ len = s.expected ∧ s.next < s.last ∧
      s'.artifact = s.next ∧ s'.next = s.next + 1 := by
  simp only [step] at h
  split at h
  · simp at h
  · rename_i h1
    split at h
    · simp at h
    · rename_i h2
      split at h
      · rename_i h3
        cases h
        exact ⟨Classical.not_not.mp h1, Classical.not_not.mp h2, h3, rfl, rfl⟩
      · simp at h

/-- An exhausted lifecycle refuses to seal, with the typed exhaustion error. -/
theorem seal_exhausted (s : State) (len : Nat) (hp : s.phase = .tentative)
    (hl : len = s.expected) (he : s.last ≤ s.next) :
    step s (.seal len) = .error .exhausted := by
  rcases s with ⟨p, e, n, l, a, d⟩
  simp only at hp he
  subst hp hl
  have hn : ¬ n < l := Nat.not_lt.mpr he
  simp only [step, ne_eq, not_true_eq_false, if_false, hn]

end VerifiedDiff.Spec.Lifecycle
