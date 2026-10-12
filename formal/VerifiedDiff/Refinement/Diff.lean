import VerifiedDiff.Generated.VdiffVerify
import VerifiedDiff.Proofs.Diff
import VerifiedDiff.Refinement.Normalization

open Aeneas Aeneas.Std Result WP
open VerifiedDiffRust.vdiff_check VerifiedDiffRust.vdiff_engine VerifiedDiffRust

namespace VerifiedDiff.Refinement

/-! The distance table. -/

/-- Cell `(i, j)` holds the distance from `A[i..]` to `B[j..]`. -/
def CellOk (A B : List U8) (t : List Usize) (i j : Nat) : Prop :=
  ∃ d, t[i * (B.length + 1) + j]? = some d ∧ d.val = Spec.dist (A.drop i) (B.drop j)

/-- Rows `i..` are filled. -/
def RowsDone (A B : List U8) (t : List Usize) (i : Nat) : Prop :=
  ∀ i' j', i ≤ i' → i' ≤ A.length → j' ≤ B.length → CellOk A B t i' j'

/-- Row `i` is filled from column `j` on. -/
def RowDone (A B : List U8) (t : List Usize) (i j : Nat) : Prop :=
  ∀ j', j ≤ j' → j' ≤ B.length → CellOk A B t i j'

theorem RowDone.mono {A B : List U8} {t : List Usize} {i j j' : Nat} (h : RowDone A B t i j)
    (hj : j ≤ j') : RowDone A B t i j' := fun k h1 h2 => h k (by omega) h2

theorem cells_ge (n m : Nat) : n + m + 1 ≤ Spec.cells n m := by
  unfold Spec.cells; nlinarith

theorem idx_lt {n m i j : Nat} (hi : i ≤ n) (hj : j ≤ m) : i * (m + 1) + j < Spec.cells n m := by
  unfold Spec.cells
  have h1 : (i + 1) * (m + 1) ≤ (n + 1) * (m + 1) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at h1
  omega

theorem idx_inj {w i j i' j' : Nat} (hj : j < w) (hj' : j' < w) (h : i * w + j = i' * w + j') :
    i = i' ∧ j = j' := by
  have hw : 0 < w := by omega
  have hdiv : ∀ a b, b < w → (a * w + b) / w = a := fun a b hb => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hb, Nat.zero_add]
  have hmod : ∀ a b, b < w → (a * w + b) % w = b := fun a b hb => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  exact ⟨by rw [← hdiv i j hj, h, hdiv i' j' hj'], by rw [← hmod i j hj, h, hmod i' j' hj']⟩

theorem cellOk_get {A B : List U8} {t : List Usize} {i j : Nat} (h : CellOk A B t i j)
    (hk : i * (B.length + 1) + j < t.length) :
    (t[i * (B.length + 1) + j]'hk).val = Spec.dist (A.drop i) (B.drop j) := by
  obtain ⟨d, hd, hv⟩ := h
  rw [List.getElem?_eq_getElem hk] at hd
  cases hd
  exact hv

theorem cellOk_set {A B : List U8} {t : List Usize} {i j i' j' : Nat} (x : Usize)
    (hj : j < B.length + 1) (hj' : j' < B.length + 1) (hne : ¬(i = i' ∧ j = j'))
    (h : CellOk A B t i' j') : CellOk A B (t.set (i * (B.length + 1) + j) x) i' j' := by
  obtain ⟨d, hd, hv⟩ := h
  refine ⟨d, ?_, hv⟩
  rw [List.getElem?_set_ne]
  · exact hd
  · intro he; exact hne (idx_inj hj hj' he)

theorem cellOk_set_self {A B : List U8} {t : List Usize} {i j : Nat} (x : Usize)
    (hk : i * (B.length + 1) + j < t.length) (hx : x.val = Spec.dist (A.drop i) (B.drop j)) :
    CellOk A B (t.set (i * (B.length + 1) + j) x) i j :=
  ⟨x, by simp [List.getElem?_set_self hk], hx⟩

/-! Suffix-distance equations at cursor positions. -/

theorem drop_cons_getElem {A : List U8} {i : Nat} (h : i < A.length) :
    A.drop i = A[i] :: A.drop (i + 1) := List.drop_eq_getElem_cons h

theorem dist_at {A B : List U8} {i j : Nat} (hi : i < A.length) (hj : j < B.length) :
    Spec.dist (A.drop i) (B.drop j) =
      if A[i] = B[j] then Spec.dist (A.drop (i + 1)) (B.drop (j + 1))
      else min (Spec.dist (A.drop (i + 1)) (B.drop j)) (Spec.dist (A.drop i) (B.drop (j + 1))) + 1 := by
  rw [drop_cons_getElem hi, drop_cons_getElem hj, Spec.dist_cons_cons, ← drop_cons_getElem hi,
    ← drop_cons_getElem hj]

theorem dist_drop_le (A B : List U8) (i j : Nat) :
    Spec.dist (A.drop i) (B.drop j) ≤ A.length + B.length := by
  have := Spec.dist_le_length (A.drop i) (B.drop j)
  simp only [List.length_drop] at this
  omega

theorem cell_val {A B : List U8} {t : List Usize} {i j p : Nat} {x : Usize}
    (h : CellOk A B t i j) (hp : p = i * (B.length + 1) + j) (hk : p < t.length) (hx : x = t[p]) :
    x.val = Spec.dist (A.drop i) (B.drop j) := by
  subst hx hp; exact cellOk_get h hk

theorem cellOk_at {A B : List U8} {t : List Usize} {i j p : Nat} (h : CellOk A B t i j)
    (hp : p = i * (B.length + 1) + j) (hk : p < t.length) :
    (t[p]'hk).val = Spec.dist (A.drop i) (B.drop j) := by
  subst hp; exact cellOk_get h hk

/-- One cell, given the cells below it and to its right. -/
@[step] theorem cell_spec (source target : Slice U8) (table : Slice Usize) (i j row : Usize)
    (hcells : Spec.cells source.length target.length ≤ table.length)
    (hi : i.val ≤ source.length) (hj : j.val ≤ target.length)
    (hrow : row.val = i.val * (target.length + 1))
    (hrows : RowsDone source.val target.val table.val (i.val + 1))
    (hright : RowDone source.val target.val table.val i.val (j.val + 1)) :
    dp.cell source target table i j row ⦃ d =>
      d.val = Spec.dist (source.val.drop i.val) (target.val.drop j.val) ⦄ := by
  have hmax : table.length ≤ Usize.max := by scalar_tac
  have hge := cells_ge source.length target.length
  have hbelow : i.val = source.length ∨
      row.val + (target.length + 1) + target.length < table.length := by
    by_cases h : i.val = source.length
    · exact Or.inl h
    · have := idx_lt (n := source.length) (m := target.length) (i := i.val + 1)
        (j := target.length) (by omega) le_rfl
      rw [Nat.succ_mul, ← hrow] at this
      omega
  have hd1 := dist_drop_le source.val target.val (i.val + 1) j.val
  have hd2 := dist_drop_le source.val target.val i.val (j.val + 1)
  have hsl : (Slice.len source).val = source.length := by simp
  have htl : (Slice.len target).val = target.length := by simp
  have hsv : source.length = source.val.length := rfl
  have htv : target.length = target.val.length := rfl
  unfold dp.cell
  simp only [step_simps]
  let* ⟨ width, width_post ⟩ ← Usize.add_spec
  spec_split
  · rename_i h
    let* ⟨ d, d_post, d_post1 ⟩ ← Usize.sub_spec
    have h' : i.val = source.length := by rw [h, hsl]
    rw [List.drop_eq_nil_of_le (by omega), Spec.dist_nil_left, List.length_drop, d_post, htl]
  · spec_split
    · rename_i h
      let* ⟨ d, d_post, d_post1 ⟩ ← Usize.sub_spec
      have e : target.val.drop (Slice.len target).val = [] := List.drop_eq_nil_of_le (by omega)
      rw [e, Spec.dist_nil_right, List.length_drop, d_post, hsl]
    · rename_i hni hnj
      have hi' : i.val < source.length := by
        have : i.val ≠ (Slice.len source).val := fun h => hni (UScalar.eq_of_val_eq h)
        omega
      have hj' : j.val < target.length := by
        have : j.val ≠ (Slice.len target).val := fun h => hnj (UScalar.eq_of_val_eq h)
        omega
      have hb : row.val + (target.length + 1) + target.length < table.length := by omega
      have hsucc : (i.val + 1) * (target.length + 1) = row.val + (target.length + 1) := by
        rw [Nat.succ_mul, hrow]
      let* ⟨ below, below_post ⟩ ← Usize.add_spec
      let* ⟨ i4, i4_post ⟩ ← Slice.index_usize_spec
      let* ⟨ i5, i5_post ⟩ ← Slice.index_usize_spec
      rw [dist_at hi' hj']
      spec_split
      · rename_i heq
        let* ⟨ i6, i6_post ⟩ ← Usize.add_spec
        let* ⟨ i7, i7_post ⟩ ← Usize.add_spec
        let* ⟨ d, d_post ⟩ ← Slice.index_usize_spec
        rw [if_pos (by rw [← i4_post, ← i5_post]; exact heq)]
        exact cell_val (hrows (i.val + 1) (j.val + 1) (by omega) (by omega) (by omega))
          (by rw [hsucc]; omega) _ d_post
      · rename_i hne
        rw [if_neg (by rw [← i4_post, ← i5_post]; exact hne)]
        -- Shape-agnostic: every leaf is closed from the two cells read.
        step*
        all_goals
          have hdel := cell_val (hrows (i.val + 1) j.val (by omega) (by omega) (by omega))
            (by rw [hsucc]; omega) _ delete_post
          have hins := cell_val (hright (j.val + 1) (by omega) (by omega))
            (by rw [← hrow]; omega) _ insert_post
          scalar_tac

theorem rowsDone_set {A B : List U8} {t : List Usize} {i j k : Nat} (x : Usize)
    (hj : j < B.length + 1) (hk : i < k) (h : RowsDone A B t k) :
    RowsDone A B (t.set (i * (B.length + 1) + j) x) k :=
  fun i' j' h1 h2 h3 => cellOk_set x hj (by omega) (by omega) (h i' j' h1 h2 h3)

theorem rowDone_set {A B : List U8} {t : List Usize} {i j : Nat} (x : Usize)
    (hj : j < B.length + 1) (hk : i * (B.length + 1) + j < t.length)
    (hx : x.val = Spec.dist (A.drop i) (B.drop j)) (h : RowDone A B t i (j + 1)) :
    RowDone A B (t.set (i * (B.length + 1) + j) x) i j := by
  intro j' h1 h2
  by_cases hjj : j' = j
  · subst hjj; exact cellOk_set_self x hk hx
  · exact cellOk_set x hj (by omega) (by omega) (h j' (by omega) h2)

theorem rowsDone_of {A B : List U8} {t : List Usize} {i : Nat} (h1 : RowsDone A B t (i + 1))
    (h2 : RowDone A B t i 0) : RowsDone A B t i := by
  intro i' j' h3 h4 h5
  by_cases hi : i' = i
  · subst hi; exact h2 j' (by omega) h5
  · exact h1 i' j' (by omega) h4 h5

@[step] theorem fill_row_loop_spec (source target : Slice U8) (table : Slice Usize)
    (i row j : Usize) (hcells : Spec.cells source.length target.length ≤ table.length)
    (hi : i.val ≤ source.length) (hj : j.val ≤ target.length + 1)
    (hrow : row.val = i.val * (target.length + 1))
    (hrows : RowsDone source.val target.val table.val (i.val + 1))
    (hright : RowDone source.val target.val table.val i.val j.val) :
    dp.fill_row_loop source target table i row j ⦃ t =>
      t.length = table.length ∧ RowsDone source.val target.val t.val (i.val + 1) ∧
        RowDone source.val target.val t.val i.val 0 ⦄ := by
  unfold dp.fill_row_loop
  split
  · have hj0 : 0 < j.val := by scalar_tac
    have hidx := idx_lt (n := source.length) (m := target.length) (i := i.val) (j := j.val - 1)
      hi (by omega)
    have htab : table.length ≤ Usize.max := by scalar_tac
    let* ⟨ j1, j1_post ⟩ ← Usize.sub_spec
    let* ⟨ d, d_post ⟩ ← cell_spec
    let* ⟨ i1, i1_post ⟩ ← Usize.add_spec
    let* ⟨ s, s_post ⟩ ← Slice.update_spec
    have hi1 : i1.val = i.val * (target.val.length + 1) + j1.val := by
      rw [i1_post, hrow]
    have htv : target.length = target.val.length := rfl
    let* ⟨ t, t_post1, t_post2, t_post3 ⟩ ← fill_row_loop_spec
    case hrows =>
      rw [s_post, Slice.set_val_eq, hi1]; exact rowsDone_set d (by omega) (by omega) hrows
    case hright =>
      rw [s_post, Slice.set_val_eq, hi1]
      exact rowDone_set d (by omega) (by simp [Slice.length] at *; omega) d_post
        (by rw [show j1.val + 1 = j.val by omega]; exact hright)
    refine ⟨?_, t_post2, t_post3⟩
    rw [t_post1, s_post]; simp
  · have hj0 : j.val = 0 := by scalar_tac
    rw [hj0] at hright
    simp [hrows, hright]
termination_by j.val
decreasing_by scalar_decr_tac

@[step] theorem fill_row_spec (source target : Slice U8) (table : Slice Usize) (i row : Usize)
    (hcells : Spec.cells source.length target.length ≤ table.length)
    (hi : i.val ≤ source.length) (hrow : row.val = i.val * (target.length + 1))
    (hrows : RowsDone source.val target.val table.val (i.val + 1)) :
    dp.fill_row source target table i row ⦃ t =>
      t.length = table.length ∧ RowsDone source.val target.val t.val i.val ⦄ := by
  have hge := cells_ge source.length target.length
  have htab : table.length ≤ Usize.max := by scalar_tac
  unfold dp.fill_row
  let* ⟨ j, j_post ⟩ ← Usize.add_spec
  let* ⟨ t, t_post1, t_post2, t_post3 ⟩ ← fill_row_loop_spec
  case hright =>
    intro j' h1 h2
    simp at j_post h1 h2
    omega
  exact ⟨t_post1, rowsDone_of t_post2 t_post3⟩

@[step] theorem fill_loop_spec (source target : Slice U8) (table : Slice Usize)
    (width i row : Usize) (hcells : Spec.cells source.length target.length ≤ table.length)
    (hw : width.val = target.length + 1) (hi : i.val ≤ source.length + 1)
    (hrow : row.val = i.val * (target.length + 1))
    (hrows : RowsDone source.val target.val table.val i.val) :
    dp.fill_loop source target table width i row ⦃ t =>
      t.length = table.length ∧ RowsDone source.val target.val t.val 0 ⦄ := by
  unfold dp.fill_loop
  split
  · have hi0 : 0 < i.val := by scalar_tac
    have hsucc : row.val = (i.val - 1) * (target.length + 1) + (target.length + 1) := by
      rw [hrow, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hi0]
    let* ⟨ i1, i1_post ⟩ ← Usize.sub_spec
    let* ⟨ row1, row1_post ⟩ ← Usize.sub_spec
    have hrow1 : row1.val = i1.val * (target.length + 1) := by
      rw [row1_post, hsucc, i1_post, hw]; omega
    have hrows1 : RowsDone source.val target.val table.val (i1.val + 1) := by
      rw [i1_post, Nat.sub_add_cancel hi0]; exact hrows
    let* ⟨ table1, table1_post1, table1_post2 ⟩ ← fill_row_spec
    let* ⟨ t, t_post1, t_post2 ⟩ ← fill_loop_spec
    exact ⟨by rw [t_post1, table1_post1], t_post2⟩
  · have hi0 : i.val = 0 := by scalar_tac
    rw [hi0] at hrows
    simp [hrows]
termination_by i.val
decreasing_by scalar_decr_tac

/-- After `fill`, every cell holds its suffix distance. -/
@[step] theorem fill_spec (source target : Slice U8) (table : Slice Usize) (size : Usize)
    (hsize : size.val = Spec.cells source.length target.length) (hcells : size.val ≤ table.length) :
    dp.fill source target table size ⦃ t =>
      t.length = table.length ∧ RowsDone source.val target.val t.val 0 ⦄ := by
  have hge := cells_ge source.length target.length
  have htab : table.length ≤ Usize.max := by scalar_tac
  unfold dp.fill
  let* ⟨ width, width_post ⟩ ← Usize.add_spec
  let* ⟨ i2, i2_post ⟩ ← Usize.add_spec
  have hrow : size.val = i2.val * (target.length + 1) := by
    rw [hsize, i2_post]; simp [Spec.cells]
  have hrows : RowsDone source.val target.val table.val i2.val := by
    intro i' j' h1 h2 h3; simp at i2_post; omega
  let* ⟨ t, t_post1, t_post2 ⟩ ← fill_loop_spec
  exact ⟨t_post1, t_post2⟩

/-! The traceback. -/

theorem trace_at {A B : List U8} {i j : Nat} (hi : i < A.length) (hj : j < B.length) :
    Spec.trace (A.drop i) (B.drop j) =
      if A[i] = B[j] then .keep :: Spec.trace (A.drop (i + 1)) (B.drop (j + 1))
      else if Spec.dist (A.drop (i + 1)) (B.drop j) ≤ Spec.dist (A.drop i) (B.drop (j + 1)) then
        .delete :: Spec.trace (A.drop (i + 1)) (B.drop j)
      else .insert :: Spec.trace (A.drop i) (B.drop (j + 1)) := by
  rw [drop_cons_getElem hi, drop_cons_getElem hj, Spec.trace_cons_cons, ← drop_cons_getElem hi,
    ← drop_cons_getElem hj]

/-- The policy's transition at `(i, j)`, which is not the end. -/
@[step] theorem choose_spec (source target : Slice U8) (table : Slice Usize) (i j row : Usize)
    (hcells : Spec.cells source.length target.length ≤ table.length)
    (hdone : RowsDone source.val target.val table.val 0)
    (hi : i.val ≤ source.length) (hj : j.val ≤ target.length)
    (hend : i.val < source.length ∨ j.val < target.length)
    (hrow : row.val = i.val * (target.length + 1)) :
    dp.choose source target table i j row ⦃ k =>
      (Spec.succ (absKind k) (i.val, j.val)).1 ≤ source.length ∧
      (Spec.succ (absKind k) (i.val, j.val)).2 ≤ target.length ∧
      Spec.trace (source.val.drop i.val) (target.val.drop j.val) =
        absKind k :: Spec.trace (source.val.drop (Spec.succ (absKind k) (i.val, j.val)).1)
          (target.val.drop (Spec.succ (absKind k) (i.val, j.val)).2) ⦄ := by
  have hsl : (Slice.len source).val = source.length := by simp
  have htl : (Slice.len target).val = target.length := by simp
  have hsv : source.length = source.val.length := rfl
  have htv : target.length = target.val.length := rfl
  have hmax : table.length ≤ Usize.max := by scalar_tac
  have hge := cells_ge source.length target.length
  unfold dp.choose
  simp only [step_simps]
  let* ⟨ width, width_post ⟩ ← Usize.add_spec
  spec_split
  · rename_i h
    have h' : i.val = source.length := by rw [h, hsl]
    have hj' : j.val < target.length := by omega
    simp only [WP.spec_ok, absKind, Spec.succ]
    refine ⟨by omega, by omega, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega), drop_cons_getElem hj', Spec.trace_nil_left,
      Spec.trace_nil_left]
    simp only [List.length_cons, List.length_drop]
    rfl
  · spec_split
    · rename_i hni h
      have h' : j.val = target.length := by rw [h, htl]
      have hi' : i.val < source.length := by
        have : i.val ≠ (Slice.len source).val := fun h => hni (UScalar.eq_of_val_eq h)
        omega
      simp only [WP.spec_ok, absKind, Spec.succ]
      refine ⟨by omega, by omega, ?_⟩
      have e : ∀ x, x = target.length → target.val.drop x = [] :=
        fun x hx => List.drop_eq_nil_of_le (by omega)
      rw [e _ htl, drop_cons_getElem hi', Spec.trace_nil_right, Spec.trace_nil_right]
      simp only [List.length_cons, List.length_drop]
      rfl
    · rename_i hni hnj
      have hi' : i.val < source.length := by
        have : i.val ≠ (Slice.len source).val := fun h => hni (UScalar.eq_of_val_eq h)
        omega
      have hj' : j.val < target.length := by
        have : j.val ≠ (Slice.len target).val := fun h => hnj (UScalar.eq_of_val_eq h)
        omega
      have hb : row.val + (target.length + 1) + target.length < table.length := by
        have := idx_lt (n := source.length) (m := target.length) (i := i.val + 1)
          (j := target.length) (by omega) le_rfl
        rw [Nat.succ_mul, ← hrow] at this
        omega
      have hsucc : (i.val + 1) * (target.length + 1) = row.val + (target.length + 1) := by
        rw [Nat.succ_mul, hrow]
      let* ⟨ i4, i4_post ⟩ ← Slice.index_usize_spec
      let* ⟨ i5, i5_post ⟩ ← Slice.index_usize_spec
      rw [trace_at hi' hj']
      spec_split
      · rename_i heq
        rw [if_pos (by rw [← i4_post, ← i5_post]; exact heq)]
        simp only [WP.spec_ok, absKind, Spec.succ]
        exact ⟨by omega, by omega, trivial⟩
      · rename_i hne
        rw [if_neg (by rw [← i4_post, ← i5_post]; exact hne)]
        let* ⟨ below, below_post ⟩ ← Usize.add_spec
        let* ⟨ i6, i6_post ⟩ ← Usize.add_spec
        let* ⟨ i7, i7_post ⟩ ← Slice.index_usize_spec
        let* ⟨ i8, i8_post ⟩ ← Usize.add_spec
        let* ⟨ i9, i9_post ⟩ ← Usize.add_spec
        let* ⟨ i10, i10_post ⟩ ← Slice.index_usize_spec
        have hdel := cell_val (hdone (i.val + 1) j.val (by omega) (by omega) (by omega))
          (by rw [hsucc]; omega) _ i7_post
        have hins := cell_val (hdone i.val (j.val + 1) (by omega) (by omega) (by omega))
          (by rw [← hrow]; omega) _ i10_post
        spec_split
        · rename_i hle
          have : i7.val ≤ i10.val := by scalar_tac
          rw [if_pos (by rw [← hdel, ← hins]; exact this)]
          simp only [WP.spec_ok, absKind, Spec.succ]
          exact ⟨by omega, by omega, trivial⟩
        · rename_i hlt
          have : ¬ i7.val ≤ i10.val := by scalar_tac
          rw [if_neg (by rw [← hdel, ← hins]; exact this)]
          simp only [WP.spec_ok, absKind, Spec.succ]
          exact ⟨by omega, by omega, trivial⟩

/-- The cursors and row start after one transition. -/
@[step] theorem advance_spec (i j row width : Usize) (kind : vdiff_contracts.span.Kind)
    (hrow : row.val = i.val * width.val)
    (hi : (Spec.succ (absKind kind) (i.val, j.val)).1 * width.val ≤ Usize.max)
    (hj : (Spec.succ (absKind kind) (i.val, j.val)).2 ≤ Usize.max) (hw : 0 < width.val) :
    dp.advance i j row width kind ⦃ r =>
      (r.1.val, r.2.1.val) = Spec.succ (absKind kind) (i.val, j.val) ∧
      r.2.2.val = r.1.val * width.val ⦄ := by
  unfold dp.advance
  cases kind <;> simp only [absKind, Spec.succ] at hi hj ⊢
  · have : (i.val + 1) ≤ (i.val + 1) * width.val := Nat.le_mul_of_pos_right _ hw
    have hs : (i.val + 1) * width.val = row.val + width.val := by rw [Nat.succ_mul, hrow]
    step*
  · have : (i.val + 1) ≤ (i.val + 1) * width.val := Nat.le_mul_of_pos_right _ hw
    have hs : (i.val + 1) * width.val = row.val + width.val := by rw [Nat.succ_mul, hrow]
    step*
  · step*

theorem take_set_succ {α : Type} (l : List α) (i : Nat) (x : α) (h : i < l.length) :
    (l.set i x).take (i + 1) = l.take i ++ [x] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h)]
  simp [List.take_set]
  exact List.set_eq_of_length_le (by simp)

/-- Appending one transition: `pushBack` on the spans written so far. -/
@[step] theorem push_spec (out : Slice vdiff_contracts.span.Span) (k : Usize)
    (kind : vdiff_contracts.span.Kind) (hk : k.val ≤ out.length)
    (hlen : ∀ s ∈ out.val.take k.val, s.len.val < Usize.max) :
    dp.push out k kind ⦃ r out' =>
      out'.length = out.length ∧
      (∀ k', r = .Ok k' → k'.val ≤ out.length ∧
        (out'.val.take k'.val).map absSpan =
          Spec.pushBack ((out.val.take k.val).map absSpan) (absKind kind) ∧
        out'.val.drop k'.val = out.val.drop k'.val) ∧
      (∀ e, r = .Err e → e = .OutputCapacity ∧
        (Spec.pushBack ((out.val.take k.val).map absSpan) (absKind kind)).length =
          out.length + 1) ⦄ := by
  have hol : (Slice.len out).val = out.length := by simp
  have hov : out.length = out.val.length := rfl
  unfold dp.push
  simp only [step_simps]
  spec_split
  · have hk0 : 0 < k.val := by scalar_tac
    have hsplit : (out.val.take k.val).map absSpan =
        (out.val.take (k.val - 1)).map absSpan ++ [absSpan out.val[k.val - 1]] := by
      rw [← List.map_singleton, ← List.map_append, ← List.take_succ_eq_append_getElem (by omega),
        Nat.sub_add_cancel hk0]
    let* ⟨ i, i_post ⟩ ← Usize.sub_spec
    let* ⟨ s, s_post ⟩ ← Slice.index_usize_spec
    let* ⟨ b, b_post ⟩ ← same_kind_spec
    have hs : s = out.val[k.val - 1] := by rw [s_post]; congr 1
    spec_split
    · rename_i hb
      have hkind : absKind s.kind = absKind kind := by simpa [hb] using b_post.symm
      let* ⟨ s1, s1_post ⟩ ← Slice.index_usize_spec
      have hs1 : s1 = s := by rw [s1_post, s_post]
      have hl : s1.len.val < Usize.max := by
        rw [hs1, hs]
        exact hlen _ (List.mem_iff_getElem.mpr ⟨k.val - 1, by simp; omega, by simp⟩)
      let* ⟨ i1, i1_post ⟩ ← Usize.add_spec
      let* ⟨ out1, out1_post ⟩ ← Slice.update_spec
      try simp only [WP.spec_ok]
      refine ⟨by simp [out1_post], ?_, by simp⟩
      intro k' hk'
      simp only [core.result.Result.Ok.injEq] at hk'
      subst hk'
      refine ⟨hk, ?_, ?_⟩
      · rw [hsplit, Spec.pushBack_snoc, out1_post, Slice.set_val_eq, i_post]
        rw [if_pos (by simp only [absSpan]; rw [← hs, hkind])]
        have ht : ∀ x, (out.val.set (k.val - 1) x).take k.val = out.val.take (k.val - 1) ++ [x] := by
          intro x
          have := take_set_succ out.val (k.val - 1) x (by omega)
          rwa [Nat.sub_add_cancel hk0] at this
        rw [ht]
        simp [absSpan, i1_post, hs1, ← hs]
      · rw [out1_post, Slice.set_val_eq, i_post]
        exact List.drop_set_of_lt (by omega)
    · rename_i hb
      have hkind : absKind s.kind ≠ absKind kind := by simpa [hb] using b_post.symm
      spec_split
      · have e2 : (Slice.len out).val = k.val := by scalar_tac
        try simp only [WP.spec_ok]
        refine ⟨rfl, fun _ h => (by cases h), ?_⟩
        intro e he
        simp only [core.result.Result.Err.injEq] at he
        subst he
        refine ⟨by simp, ?_⟩
        rw [e2, hsplit, Spec.pushBack_snoc, if_neg (by simp only [absSpan]; rw [← hs]; exact hkind)]
        have : k.val = out.length := by rw [← e2, hol]
        simp only [List.length_append, List.length_map, List.length_take, List.length_cons,
          List.length_nil]
        omega
      · rename_i hne
        have hk' : k.val < out.length := by scalar_tac
        let* ⟨ out1, out1_post ⟩ ← Slice.update_spec
        let* ⟨ i2, i2_post ⟩ ← Usize.add_spec
        try simp only [WP.spec_ok]
        refine ⟨by simp [out1_post], ?_, by simp⟩
        intro k' hk''
        simp only [core.result.Result.Ok.injEq] at hk''
        subst hk''
        refine ⟨by omega, ?_, ?_⟩
        · rw [i2_post, out1_post, Slice.set_val_eq, take_set_succ _ _ _ (by omega), List.map_append,
            hsplit, Spec.pushBack_snoc, if_neg (by simp only [absSpan]; rw [← hs]; exact hkind)]
          simp [absSpan]
        · rw [out1_post, Slice.set_val_eq, i2_post]
          exact List.drop_set_of_lt (by omega)
  · have hk0 : k.val = 0 := by scalar_tac
    spec_split
    · have e2 : (Slice.len out).val = k.val := by scalar_tac
      try simp only [WP.spec_ok]
      refine ⟨rfl, fun _ h => (by cases h), ?_⟩
      intro e he
      simp only [core.result.Result.Err.injEq] at he
      subst he
      refine ⟨by simp, ?_⟩
      rw [e2, hk0]
      have : k.val = out.length := by rw [← e2, hol]
      simp only [List.take_zero, List.map_nil, Spec.pushBack, List.length_singleton]
      omega
    · rename_i hne
      have hk' : k.val < out.length := by scalar_tac
      let* ⟨ out1, out1_post ⟩ ← Slice.update_spec
      let* ⟨ i1, i1_post ⟩ ← Usize.add_spec
      try simp only [WP.spec_ok]
      refine ⟨by simp [out1_post], ?_, by simp⟩
      intro k' hk''
      simp only [core.result.Result.Ok.injEq] at hk''
      subst hk''
      refine ⟨by omega, ?_, ?_⟩
      · rw [i1_post, out1_post, Slice.set_val_eq, hk0]
        cases h : out.val with
        | nil => simp [h] at hk'
        | cons x xs => simp [Spec.pushBack, absSpan]
      · rw [out1_post, Slice.set_val_eq, i1_post]
        exact List.drop_set_of_lt (by omega)

theorem drop_eq_of_le {α : Type} {l₁ l₂ : List α} {a b : Nat} (h : l₁.drop a = l₂.drop a)
    (hab : a ≤ b) : l₁.drop b = l₂.drop b := by
  rw [show b = a + (b - a) by omega, ← List.drop_drop, ← List.drop_drop, h]

theorem trace_loop_step (source target : Slice U8) (table : Slice Usize)
    (out : Slice vdiff_contracts.span.Span) (width i j row k : Usize)
    (h : i.val < source.length ∨ j.val < target.length) :
    dp.trace_loop source target table out width i j row k = (do
      let kind ← dp.choose source target table i j row
      let (r, out1) ← dp.push out k kind
      match r with
      | core.result.Result.Ok next =>
        let (next_i, next_j, next_row) ← dp.advance i j row width kind
        dp.trace_loop source target table out1 width next_i next_j next_row next
      | core.result.Result.Err _ => ok (r, out1)) := by
  rw [dp.trace_loop]
  dsimp only
  split
  · rfl
  · split
    · rfl
    · exfalso; scalar_tac

theorem diff_length_ge {p : List Spec.Kind} {kind : Spec.Kind} {rest : List Spec.Kind} {A B : List U8}
    (h : p ++ kind :: rest = Spec.trace A B) :
    (Spec.pushBack (Spec.runs p) kind).length ≤ (Spec.diff A B).length := by
  unfold Spec.diff
  rw [← h, ← Spec.runs_snoc, show p ++ kind :: rest = (p ++ [kind]) ++ rest by simp]
  exact Spec.runs_append_length _ _

/-- The traceback from `(i, j)`, having written the spans of the transitions `p`. -/
theorem trace_loop_spec (source target : Slice U8) (table : Slice Usize)
    (out : Slice vdiff_contracts.span.Span) (width i j row k : Usize) (p : List Spec.Kind)
    (hcells : Spec.cells source.length target.length ≤ table.length)
    (hdone : RowsDone source.val target.val table.val 0)
    (hw : width.val = target.length + 1)
    (hi : i.val ≤ source.length) (hj : j.val ≤ target.length)
    (hrow : row.val = i.val * (target.length + 1))
    (hp : p ++ Spec.trace (source.val.drop i.val) (target.val.drop j.val) =
      Spec.trace source.val target.val)
    (hk : k.val ≤ out.length) (hout : (out.val.take k.val).map absSpan = Spec.runs p) :
    dp.trace_loop source target table out width i j row k ⦃ r out' =>
      out'.length = out.length ∧
      absDiff out' r = (if out.length < (Spec.diff source.val target.val).length then
        .error .outputCapacity else .ok (Spec.diff source.val target.val)) ∧
      ∀ k', r = .Ok k' → k.val ≤ k'.val ∧ k'.val ≤ out.length ∧
        out'.val.drop k'.val = out.val.drop k'.val ⦄ := by
  have hsv : source.length = source.val.length := rfl
  have htv : target.length = target.val.length := rfl
  have hov : out.length = out.val.length := rfl
  by_cases hend : i.val < source.length ∨ j.val < target.length
  · rw [trace_loop_step _ _ _ _ _ _ _ _ _ hend]
    have htl := Spec.trace_length source.val target.val
    have hge := cells_ge source.length target.length
    have hmax : table.length ≤ Usize.max := by scalar_tac
    let* ⟨ kind, h1, h2, h3 ⟩ ← choose_spec
    have hplen : p.length + 1 ≤ (Spec.trace source.val target.val).length := by
      rw [← hp, h3]; simp
    have hlen : ∀ s ∈ out.val.take k.val, s.len.val < Usize.max := by
      intro s hs
      have hm : absSpan s ∈ Spec.runs p := by rw [← hout]; exact List.mem_map_of_mem hs
      have := Spec.runs_count_le hm
      simp only [absSpan] at this
      omega
    let* ⟨ r, out1, o1, o2, o3 ⟩ ← push_spec
    split
    · rename_i _ next
      obtain ⟨hn1, hn2, hn3⟩ := o2 next rfl
      have hrow' : row.val = i.val * width.val := by rw [hw]; exact hrow
      have hsi : (Spec.succ (absKind kind) (i.val, j.val)).1 * width.val ≤ Usize.max := by
        rw [hw]
        have := Nat.mul_le_mul_right (target.length + 1) h1
        unfold Spec.cells at hcells hge
        nlinarith
      have hsj : (Spec.succ (absKind kind) (i.val, j.val)).2 ≤ Usize.max := by
        unfold Spec.cells at hcells hge; nlinarith
      let* ⟨ ni, nj, nrow, a1, a2 ⟩ ← advance_spec
      have hni : ni.val = (Spec.succ (absKind kind) (i.val, j.val)).1 := congrArg Prod.fst a1
      have hnj : nj.val = (Spec.succ (absKind kind) (i.val, j.val)).2 := congrArg Prod.snd a1
      have hp' : (p ++ [absKind kind]) ++ Spec.trace (source.val.drop ni.val) (target.val.drop nj.val) =
          Spec.trace source.val target.val := by
        rw [hni, hnj, List.append_assoc, List.singleton_append, ← h3, hp]
      have hout' : (out1.val.take next.val).map absSpan = Spec.runs (p ++ [absKind kind]) := by
        rw [Spec.runs_snoc, ← hout, hn2]
      have hk' : next.val ≤ out1.length := by rw [o1]; exact hn1
      have hrow2 : nrow.val = ni.val * (target.length + 1) := by rw [a2, hw]
      have hdec : source.length - ni.val + (target.length - nj.val) <
          source.length - i.val + (target.length - j.val) := by
        rw [hni, hnj]
        cases h : absKind kind <;> simp only [h, Spec.succ] at h1 h2 ⊢ <;> omega
      let* ⟨ r2, out2, q1, q2, q3 ⟩ ← trace_loop_spec
      refine ⟨by rw [q1, o1], by rw [q2, o1], ?_⟩
      intro k' hk2
      obtain ⟨h4, h5, h6⟩ := q3 k' hk2
      have hkn : k.val ≤ next.val := by
        have e1 := congrArg List.length hn2
        have e2 := Spec.pushBack_length ((out.val.take k.val).map absSpan) (absKind kind)
        simp only [List.length_map, List.length_take] at e1 e2
        omega
      exact ⟨by omega, by rw [← o1]; exact h5, by rw [h6]; exact drop_eq_of_le hn3 h4⟩
    · obtain ⟨he, hl⟩ := o3 _ rfl
      subst he
      simp only [WP.spec_ok, absDiff, absDiffError]
      have hrest : p ++ absKind kind :: Spec.trace (source.val.drop (Spec.succ (absKind kind) (i.val, j.val)).1)
          (target.val.drop (Spec.succ (absKind kind) (i.val, j.val)).2) =
          Spec.trace source.val target.val := by rw [← h3, hp]
      have := diff_length_ge hrest
      rw [← hout] at this
      refine ⟨o1, ?_, fun _ h => by cases h⟩
      rw [if_pos (by omega)]
  · have hi' : i.val = source.length := by omega
    have hj' : j.val = target.length := by omega
    rw [dp.trace_loop]
    dsimp only
    rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
    simp only [WP.spec_ok]
    have hpe : p = Spec.trace source.val target.val := by
      rw [← hp, List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
      simp
    have hdl : (Spec.diff source.val target.val).length = k.val := by
      unfold Spec.diff
      rw [← hpe, ← hout]
      simp; omega
    refine ⟨rfl, ?_, ?_⟩
    · simp only [absDiff]
      rw [if_neg (by omega), hout, hpe]
      rfl
    · intro k' hk'
      simp only [core.result.Result.Ok.injEq] at hk'
      subst hk'
      exact ⟨le_rfl, hk, rfl⟩
termination_by (source.length - i.val) + (target.length - j.val)
decreasing_by all_goals scalar_decr_tac

@[step] theorem trace_spec (source target : Slice U8) (table : Slice Usize)
    (out : Slice vdiff_contracts.span.Span)
    (hcells : Spec.cells source.length target.length ≤ table.length)
    (hdone : RowsDone source.val target.val table.val 0) :
    dp.trace source target table out ⦃ r out' =>
      out'.length = out.length ∧
      absDiff out' r = (if out.length < (Spec.diff source.val target.val).length then
        .error .outputCapacity else .ok (Spec.diff source.val target.val)) ∧
      ∀ k', r = .Ok k' → k'.val ≤ out.length ∧ out'.val.drop k'.val = out.val.drop k'.val ⦄ := by
  have hge := cells_ge source.length target.length
  have hmax : table.length ≤ Usize.max := by scalar_tac
  unfold dp.trace
  let* ⟨ width, width_post ⟩ ← Usize.add_spec
  have hw : width.val = target.length + 1 := by rw [width_post]; simp
  have hout0 : (out.val.take (0#usize).val).map absSpan = Spec.runs ([] : List Spec.Kind) := by
    simp [Spec.runs]
  have hrow0 : (0#usize).val = (0#usize).val * (target.length + 1) := by simp
  have hp0 : ([] : List Spec.Kind) ++
      Spec.trace (source.val.drop (0#usize).val) (target.val.drop (0#usize).val) =
      Spec.trace source.val target.val := by simp
  have hk0 : (0#usize).val ≤ out.length := by simp
  let* ⟨ r, out', h1, h2, h3 ⟩ ← trace_loop_spec (p := [])
  exact ⟨h1, h2, fun k' hk => (h3 k' hk).2⟩

/-- The cell count, or `Workspace` when it exceeds `usize`. -/
@[step] theorem cells_spec (n m : Usize) :
    dp.cells n m ⦃ r =>
      (∀ c, r = .Ok c → c.val = Spec.cells n.val m.val) ∧
      (∀ e, r = .Err e → e = .Workspace ∧ Usize.max < Spec.cells n.val m.val) ⦄ := by
  unfold dp.cells
  have hmax : core.num.Usize.MAX.val = Usize.max := by simp
  split
  · rename_i h
    have hn : n.val = Usize.max := by rw [h, hmax]
    simp only [WP.spec_ok]
    refine ⟨fun _ h => (by cases h), fun e he => ⟨(by cases he; rfl), ?_⟩⟩
    unfold Spec.cells; rw [hn]; nlinarith
  · split
    · rename_i _ h
      have hm : m.val = Usize.max := by rw [h, hmax]
      simp only [WP.spec_ok]
      refine ⟨fun _ h => (by cases h), fun e he => ⟨(by cases he; rfl), ?_⟩⟩
      unfold Spec.cells; rw [hm]; nlinarith
    · rename_i hn hm
      have hn' : n.val < Usize.max := by
        have : n.val ≠ Usize.max := fun h => hn (UScalar.eq_of_val_eq (by rw [h, hmax]))
        scalar_tac
      have hm' : m.val < Usize.max := by
        have : m.val ≠ Usize.max := fun h => hm (UScalar.eq_of_val_eq (by rw [h, hmax]))
        scalar_tac
      let* ⟨ rows, rows_post ⟩ ← Usize.add_spec
      let* ⟨ width, width_post ⟩ ← Usize.add_spec
      let* ⟨ q, q_post ⟩ ← Usize.div_spec
      split
      · rename_i hgt
        simp only [WP.spec_ok]
        refine ⟨fun _ h => (by cases h), fun e he => ⟨(by cases he; rfl), ?_⟩⟩
        have hlt : q.val < rows.val := by scalar_tac
        rw [q_post, Nat.div_lt_iff_lt_mul (by omega)] at hlt
        unfold Spec.cells; rw [← rows_post, ← width_post]; exact hlt
      · rename_i hle
        have hle' : rows.val ≤ Usize.max / width.val := by
          have : rows.val ≤ q.val := by scalar_tac
          rwa [q_post] at this
        have hmul : rows.val * width.val ≤ Usize.max :=
          (Nat.mul_le_mul_right _ hle').trans (Nat.div_mul_le_self _ _)
        let* ⟨ c, c_post ⟩ ← Usize.mul_spec
        try simp only [WP.spec_ok]
        refine ⟨fun c' hc => ?_, fun _ h => (by cases h)⟩
        cases hc
        rw [c_post, rows_post, width_post]; rfl

/-- Total correspondence: every represented input terminates normally with the
    bounded specification's outcome, including typed errors. Success leaves the
    output after the returned count unchanged. No precondition. -/
@[step] theorem diff_refines (source target : Slice U8) (table : Slice Usize)
    (out : Slice vdiff_contracts.span.Span) :
    dp.diff source target table out ⦃ r table' out' =>
      table'.length = table.length ∧ out'.length = out.length ∧
      absDiff out' r = Spec.diffBounded table.length out.length source.val target.val ∧
      (∀ k, r = .Ok k → k.val ≤ out.length ∧ out'.val.drop k.val = out.val.drop k.val) ∧
      (r = .Err .Workspace → table' = table ∧ out' = out) ⦄ := by
  unfold dp.diff
  let* ⟨ r, c1, c2 ⟩ ← cells_spec
  split
  · rename_i _ size
    have hs := c1 size rfl
    split
    · rename_i hlt
      simp only [WP.spec_ok]
      have : table.length < Spec.cells source.length target.length := by
        have : (Slice.len table).val < size.val := by scalar_tac
        simp at this hs; rw [← hs]; simpa using this
      refine ⟨rfl, rfl, ?_, fun _ h => (by cases h), fun _ => ⟨rfl, rfl⟩⟩
      simp [absDiff, absDiffError, Spec.diffBounded, this]
    · rename_i hge
      have hc : Spec.cells source.length target.length ≤ table.length := by
        have : ¬ (Slice.len table).val < size.val := hge
        simp at this hs; rw [← hs]; simpa using this
      let* ⟨ table1, t1, t2 ⟩ ← fill_spec
      let* ⟨ r1, out1, o1, o2, o3 ⟩ ← trace_spec
      try simp only [WP.spec_ok]
      have hb : absDiff out1 r1 = Spec.diffBounded table.length out.length source.val target.val := by
        rw [o2, Spec.diffBounded, if_neg (show ¬ table.length <
          Spec.cells source.val.length target.val.length from Nat.not_lt.mpr hc)]
      refine ⟨t1, o1, hb, o3, fun hw => ?_⟩
      rw [hw] at o2
      simp only [absDiff, absDiffError] at o2
      split at o2 <;> cases o2
  · rename_i _ e
    obtain ⟨rfl, hmax⟩ := c2 e rfl
    simp only [WP.spec_ok]
    have : table.length < Spec.cells source.length target.length := by
      have h1 : table.length ≤ Usize.max := by scalar_tac
      have h2 : (Slice.len source).val = source.length := by simp
      have h3 : (Slice.len target).val = target.length := by simp
      rw [h2, h3] at hmax
      omega
    refine ⟨rfl, rfl, ?_, fun _ h => (by cases h), fun _ => ⟨rfl, rfl⟩⟩
    simp [absDiff, absDiffError, Spec.diffBounded, this]

end VerifiedDiff.Refinement
