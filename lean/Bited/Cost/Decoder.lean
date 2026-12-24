import Bited.Cost.Generated
import Bited.Refinement.Decode32

namespace Bited.SourceAccess
open Aeneas Aeneas.Std Aeneas.Std.Result Aeneas.Std.ControlFlow Bited.Refinement

theorem body32_erases (input : Slice U8) (policy : Generated.decode.DecodePolicy)
    (acc : U64) (index : Usize) (reads : Nat) :
    erase (body32 input policy acc index) reads =
      Generated.decode.decode_u32_loop.body input policy acc index := by
  unfold body32 Generated.decode.decode_u32_loop.body
  by_cases hi : index < 5#usize
  · by_cases he : index = input.len
    · simp [hi, he]
    simp only [hi, he, if_true, if_false, erase_bind_readByte, erase_bind_liftR]
    congr 1
    funext byte
    congr 1
    funext result
    cases result with
    | Ok tuple => rcases tuple with ⟨value, done, canonical⟩; simp
    | Err error => simp
  · simp [hi]

theorem body64_erases (input : Slice U8) (policy : Generated.decode.DecodePolicy)
    (acc : U64) (index : Usize) (reads : Nat) :
    erase (body64 input policy acc index) reads =
      Generated.decode.decode_u64_scan_loop.body input policy acc index := by
  by_cases hz : index = 0#usize
  all_goals simp only [body64, Generated.decode.decode_u64_scan_loop.body, hz, if_true,
    if_false, erase_if, erase_bind_liftR, erase_bind_readByte, erase_pure,
    erase_bind_if, erase_bind_pure, bind_ok]

set_option maxHeartbeats 2000000 in
theorem body64_reads (input : Slice U8) (policy : Generated.decode.DecodePolicy)
    (acc : U64) (index : Usize) (reads : Nat)
    (hi : index.val ≤ 10) (hlen : index.val ≤ input.length) :
    (body64 input policy acc index).run reads ⦃ result =>
      result.2 ≤ reads + 1 ∧ (index.val = 10 → result.2 = reads) ⦄ := by
  simp only [body64, run_if, run_bind_liftR, run_bind_readByte, run_pure,
    run_bind_if, run_bind_pure]
  cases policy <;> simp only [Generated.decode.DecodePolicy.Insts.CoreCmpPartialEqDecodePolicy.eq]
  all_goals step*
  all_goals try
    have hstrict : index.val < input.length := by scalar_tac
    omega
  all_goals by_cases hz : index = 0#usize
  all_goals simp_all
  all_goals step*

set_option maxHeartbeats 2000000 in
theorem body32_reads (input : Slice U8) (policy : Generated.decode.DecodePolicy)
    (acc : U64) (index : Usize) (reads : Nat)
    (hi : index.val ≤ 5) (hlen : index.val ≤ input.length)
    (ha : acc.val < 2 ^ (7 * index.val)) :
    (body32 input policy acc index).run reads ⦃ result =>
      result.2 ≤ reads + 1 ∧ (index.val = 5 → result.2 = reads) ⦄ := by
  simp only [body32, run_if, run_bind_liftR, run_bind_readByte, run_pure]
  step*
  cases value with
  | Ok tuple =>
    rcases tuple with ⟨next, isDone, canonical⟩
    dsimp only [] at *
    simp only [run_bind_liftR, run_if, run_pure]
    step*
  | Err error => simp; scalar_tac
  all_goals try simp_all
  all_goals step*

/-- Fuel is ghost-only; one extra iteration permits the source's terminal guard.
    The erasure theorem below proves equality with the actual unbounded loop. -/
def scan {α : Type} (body : U64 → Usize → Metered (ControlFlow (U64 × Usize) α)) :
    Nat → U64 → Usize → Metered α
  | 0, _, _ => liftR .div
  | fuel + 1, acc, index => do
      let result ← body acc index
      match result with
      | .done value => pure value
      | .cont (next, index') => scan body fuel next index'

theorem run_bind (action : Metered α) (next : α → Metered β) (reads : Nat) :
    (action >>= next).run reads = (do
      let (value, reads') ← action.run reads
      (next value).run reads') := by rfl

theorem scan_contract {α : Type} (limit : Nat)
    (body : U64 → Usize → Metered (ControlFlow (U64 × Usize) α))
    (source : U64 → Usize → Result α) (valid : U64 → Usize → Prop)
    (index_bound : ∀ acc index, valid acc index → index.val ≤ limit)
    (unfold_source : ∀ acc index, source acc index = (do
      let result ← erase (body acc index) 0
      match result with
      | .done value => .ok value
      | .cont (next, index') => source next index'))
    (body_contract : ∀ acc index reads, valid acc index →
      (body acc index).run reads ⦃ result =>
        erase (body acc index) 0 = .ok result.1 ∧
        result.2 ≤ reads + 1 ∧ (index.val = limit → result.2 = reads) ∧
        (match result.1 with
        | .done _ => True
        | .cont (next, index') => valid next index' ∧ index'.val = index.val + 1) ⦄)
    (fuel : Nat) (acc : U64) (index : Usize) (reads : Nat)
    (hv : valid acc index) (hf : limit < index.val + fuel) :
    (scan body fuel acc index).run reads ⦃ result =>
      source acc index = .ok result.1 ∧ result.2 ≤ reads + (limit - index.val) ⦄ := by
  induction fuel generalizing acc index reads with
  | zero => have := index_bound acc index hv; omega
  | succ fuel ih =>
    simp only [scan, run_bind]
    apply WP.spec_bind (body_contract acc index reads hv)
    rintro ⟨result, reads'⟩ ⟨he, hc, hlast, hr⟩
    have hi := index_bound acc index hv
    rw [unfold_source acc index, he]
    cases result with
    | done value =>
      simp only [bind_ok]
      change (.ok (value, reads') : Result (α × Nat)) ⦃ result =>
        .ok value = (.ok result.1 : Result α) ∧ result.2 ≤ reads + (limit - index.val) ⦄
      simp only [WP.spec_ok]
      refine ⟨True.intro, ?_⟩
      by_cases ht : index.val = limit
      · have heq : reads' = reads := hlast ht
        omega
      · omega
    | cont state =>
      rcases state with ⟨next, index'⟩
      dsimp only at hr ⊢
      simp only [bind_ok]
      apply WP.spec_mono (ih next index' reads' hr.1 (by omega))
      intro result hresult
      have hnext := index_bound next index' hr.1
      exact ⟨hresult.1, by omega⟩

def scan64 (input : Slice U8) (policy : Generated.decode.DecodePolicy) :=
  scan (body64 input policy) 11 0#u64 0#usize

def scan32 (input : Slice U8) (policy : Generated.decode.DecodePolicy) :=
  scan (body32 input policy) 6 0#u64 0#usize

theorem scan64_contract (input : Slice U8) (policy : Generated.decode.DecodePolicy) (reads : Nat) :
    (scan64 input policy).run reads ⦃ result =>
      Generated.decode.decode_u64_scan input policy = .ok result.1 ∧ result.2 ≤ reads + 10 ⦄ := by
  apply scan_contract 10 (body64 input policy)
    (Generated.decode.decode_u64_scan_loop input policy)
    (fun _ index => index.val ≤ 10 ∧ index.val ≤ input.length)
    (fun _ _ h => h.1)
  · intro acc index
    rw [body64_erases]
    rw [decode_u64_scan_loop_unfold]
    congr 1
    funext result
    cases result with
    | done _ => rfl
    | cont state => cases state; rfl
  · intro acc index reads hi
    have hout := spec_of_erase (body64 input policy acc index) reads _
      (by rw [body64_erases]; exact spec_self (decode_u64_body_total input policy acc index hi.1 hi.2))
    apply WP.spec_mono (WP.spec_and hout (body64_reads input policy acc index reads hi.1 hi.2))
    rintro ⟨result, reads'⟩ ⟨⟨he, hr⟩, hc⟩
    rw [body64_erases]
    refine ⟨he, hc.1, hc.2, ?_⟩
    cases result with
    | done _ => trivial
    | cont state => exact ⟨⟨hr.1, hr.2.1⟩, hr.2.2⟩
  · simp
  · decide

theorem scan32_contract (input : Slice U8) (policy : Generated.decode.DecodePolicy) (reads : Nat) :
    (scan32 input policy).run reads ⦃ result =>
      Generated.decode.decode_u32 input policy = .ok result.1 ∧ result.2 ≤ reads + 5 ⦄ := by
  apply scan_contract 5 (body32 input policy)
    (Generated.decode.decode_u32_loop input policy)
    (fun acc index => index.val ≤ 5 ∧ index.val ≤ input.length ∧ acc.val < 2 ^ (7 * index.val))
    (fun _ _ h => h.1)
  · intro acc index
    rw [body32_erases]
    unfold Generated.decode.decode_u32_loop
    rw [loop]
    simp only
    congr 1
    funext result
    cases result <;> rfl
  · intro acc index reads hi
    have hout := spec_of_erase (body32 input policy acc index) reads _
      (by rw [body32_erases]; exact spec_self (decode_u32_body_refines input policy acc index hi.1 hi.2.1 hi.2.2))
    apply WP.spec_mono (WP.spec_and hout (body32_reads input policy acc index reads hi.1 hi.2.1 hi.2.2))
    rintro ⟨result, reads'⟩ ⟨⟨he, _, hr⟩, hc⟩
    rw [body32_erases]
    refine ⟨he, hc.1, hc.2, ?_⟩
    cases result with
    | done _ => trivial
    | cont state => exact ⟨⟨hr.2.1, hr.2.2.1, hr.2.2.2⟩, hr.1⟩
  · simp
  · decide

theorem scan64_erases (input : Slice U8) (policy : Generated.decode.DecodePolicy) (reads : Nat) :
    erase (scan64 input policy) reads = Generated.decode.decode_u64_scan input policy := by
  obtain ⟨result, he, hs⟩ := WP.spec_exists (spec_self (scan64_contract input policy reads))
  simpa [erase, he] using hs.1.symm

theorem prefix64_erases (input : Slice U8) (policy : Generated.decode.DecodePolicy) (reads : Nat) :
    erase (prefix64 (scan64 input policy) input policy) reads = Generated.decode.decode_u64 input policy := by
  simp only [prefix64, Generated.decode.decode_u64, erase_if, erase_bind_liftR,
    erase_bind_readByte, erase_pure, scan64_erases]

attribute [step] scan64_contract

set_option maxHeartbeats 2000000 in
theorem prefix64_reads (input : Slice U8) (policy : Generated.decode.DecodePolicy) (reads : Nat) :
    (prefix64 (scan64 input policy) input policy).run reads ⦃ result => result.2 ≤ reads + 12 ⦄ := by
  simp only [prefix64, run_if, run_bind_liftR, run_bind_readByte, run_pure]
  cases policy <;> simp only [Generated.decode.DecodePolicy.Insts.CoreCmpPartialEqDecodePolicy.eq]
  all_goals step*

theorem scan32_erases (input : Slice U8) (policy : Generated.decode.DecodePolicy) (reads : Nat) :
    erase (scan32 input policy) reads = Generated.decode.decode_u32 input policy := by
  obtain ⟨result, he, hs⟩ := WP.spec_exists (spec_self (scan32_contract input policy reads))
  simpa [erase, he] using hs.1.symm

theorem prefix64_contract (input : Slice U8) (policy : Generated.decode.DecodePolicy) (reads : Nat) :
    (prefix64 (scan64 input policy) input policy).run reads ⦃ result =>
      Generated.decode.decode_u64 input policy = .ok result.1 ∧
      result.2 ≤ reads + 12 ∧ consumed result.1 ≤ input.length ⦄ := by
  have hout := spec_of_erase (prefix64 (scan64 input policy) input policy) reads _
    (by rw [prefix64_erases]; exact spec_self (decode_u64_total input policy))
  apply WP.spec_mono (WP.spec_and hout (prefix64_reads input policy reads))
  intro result hr
  exact ⟨hr.1.1, hr.2, hr.1.2.2⟩

end Bited.SourceAccess
