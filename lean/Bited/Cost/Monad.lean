import Bited.Generated.Funs

namespace Bited.SourceAccess
open Aeneas Aeneas.Std

/-- Ghost state counts source byte indexing operations. Slice views and scalar
    operations are lifted without charge. This model does not count CPU loads. -/
structure Metered (α : Type) where
  run : Nat → Result (α × Nat)

instance : Monad Metered where
  pure value := ⟨fun reads => .ok (value, reads)⟩
  bind action next := ⟨fun reads => do
    let (value, reads') ← action.run reads
    (next value).run reads'⟩

def liftR (action : Result α) : Metered α := ⟨fun reads => do
  let value ← action
  .ok (value, reads)⟩

def readByte (input : Slice U8) (index : Usize) : Metered U8 := ⟨fun reads => do
  let value ← input.index_usize index
  .ok (value, reads + 1)⟩

def erase (action : Metered α) (reads : Nat) : Result α := do
  let result ← action.run reads
  .ok result.1

@[simp] theorem erase_pure (value : α) (reads : Nat) :
    erase (pure value) reads = .ok value := by simp [erase, Pure.pure]

@[simp] theorem erase_liftR (action : Result α) (reads : Nat) :
    erase (liftR action) reads = action := by simp [erase, liftR]

@[simp] theorem erase_readByte (input : Slice U8) (index : Usize) (reads : Nat) :
    erase (readByte input index) reads = input.index_usize index := by
  simp [erase, readByte]

@[simp] theorem erase_bind_liftR (action : Result α) (next : α → Metered β) (reads : Nat) :
    erase (liftR action >>= next) reads = (do
      let value ← action
      erase (next value) reads) := by
  simp [erase, liftR, Bind.bind]

@[simp] theorem erase_bind_readByte (input : Slice U8) (index : Usize)
    (next : U8 → Metered β) (reads : Nat) :
    erase (readByte input index >>= next) reads = (do
      let value ← input.index_usize index
      erase (next value) (reads + 1)) := by
  simp [erase, readByte, Bind.bind]

@[simp] theorem erase_if (condition : Prop) [Decidable condition]
    (left right : Metered α) (reads : Nat) :
    erase (if condition then left else right) reads =
      if condition then erase left reads else erase right reads := by
  split <;> rfl

@[simp] theorem erase_bind_if (condition : Prop) [Decidable condition]
    (left right : Metered α) (next : α → Metered β) (reads : Nat) :
    erase ((if condition then left else right) >>= next) reads =
      if condition then erase (left >>= next) reads else erase (right >>= next) reads := by
  split <;> rfl

@[simp] theorem erase_bind_pure (value : α) (next : α → Metered β) (reads : Nat) :
    erase (pure value >>= next) reads = erase (next value) reads := by
  simp [erase, Bind.bind, Pure.pure]

@[simp] theorem erase_result_match (result : core.result.Result α ε)
    (success : α → Metered β) (failure : ε → Metered β) (reads : Nat) :
    erase (match result with | .Ok value => success value | .Err error => failure error) reads =
      match result with
      | .Ok value => erase (success value) reads
      | .Err error => erase (failure error) reads := by
  cases result <;> rfl

@[simp] theorem run_pure (value : α) (reads : Nat) :
    (pure value : Metered α).run reads = .ok (value, reads) := by rfl

@[simp] theorem run_bind_liftR (action : Result α) (next : α → Metered β) (reads : Nat) :
    (liftR action >>= next).run reads = (do
      let value ← action
      (next value).run reads) := by
  simp [liftR, Bind.bind]

@[simp] theorem run_bind_readByte (input : Slice U8) (index : Usize)
    (next : U8 → Metered β) (reads : Nat) :
    (readByte input index >>= next).run reads = (do
      let value ← input.index_usize index
      (next value).run (reads + 1)) := by
  simp [readByte, Bind.bind]

@[simp] theorem run_if (condition : Prop) [Decidable condition]
    (left right : Metered α) (reads : Nat) :
    (if condition then left else right).run reads =
      if condition then left.run reads else right.run reads := by
  split <;> rfl

@[simp] theorem run_bind_if (condition : Prop) [Decidable condition]
    (left right : Metered α) (next : α → Metered β) (reads : Nat) :
    ((if condition then left else right) >>= next).run reads =
      if condition then (left >>= next).run reads else (right >>= next).run reads := by
  split <;> rfl

@[simp] theorem run_bind_pure (value : α) (next : α → Metered β) (reads : Nat) :
    (pure value >>= next).run reads = (next value).run reads := by
  simp [Bind.bind, Pure.pure]

theorem spec_of_erase (action : Metered α) (reads : Nat) (post : α → Prop)
    (h : erase action reads ⦃ result => post result ⦄) :
    action.run reads ⦃ result => post result.1 ⦄ := by
  unfold erase at h
  cases he : action.run reads <;> simpa [he] using h

theorem spec_self {action : Result α} {post : α → Prop}
    (h : action ⦃ result => post result ⦄) :
    action ⦃ result => action = .ok result ∧ post result ⦄ := by
  cases he : action <;> simp_all

theorem erase_bind (action : Metered α) (next : α → Metered β)
    (source : α → Result β) (reads : Nat)
    (hnext : ∀ value count, erase (next value) count = source value) :
    erase (action >>= next) reads = (do
      let value ← erase action reads
      source value) := by
  simp only [erase, Bind.bind] at *
  simp only [Aeneas.Std.bind_assoc, bind_ok]
  congr 1
  funext result
  exact hnext result.1 result.2

theorem erase_map (action : Metered α) (function : α → β) (reads : Nat) :
    erase (do let value ← action; pure (function value)) reads = (do
      let value ← erase action reads
      .ok (function value)) := by
  apply erase_bind
  intro value count
  exact erase_pure _ _

end Bited.SourceAccess
