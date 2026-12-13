import MonoidProduct.Tropical.LongProduct.Blocks
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Two consecutive blocks and public boundary vectors

A crossing of the state cut occurs in exactly one of the two time
halves. The other half merely updates a public row or column.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open Finset

variable {p q : ℕ}

/-- A max-plus scalar with arbitrary public boundary weights. -/
def scalar (u : Fin p → Trop) (A : Fin p → Fin q → Trop) (v : Fin q → Trop) : Trop :=
  univ.sup fun i => univ.sup fun j => u i + A i j + v j

/-- Tropical coordinate vector. -/
def point (i : Fin p) (j : Fin p) : Trop := if j = i then 0 else ⊥

/-- A coordinate starting vector selects one row. -/
lemma scalar_point (i : Fin p) (A : Fin p → Fin q → Trop) (v : Fin q → Trop) :
    scalar (point i) A v = univ.sup (fun j => A i j + v j) := by
  unfold scalar
  rw [singleton_sup i _ (by intro j hj; simp [point, hj])]
  simp [point]

/-- A coordinate terminal vector selects one column. -/
lemma point_scalar (u : Fin p → Trop) (A : Fin p → Fin q → Trop) (j : Fin q) :
    scalar u A (point j) = univ.sup (fun i => u i + A i j) := by
  apply congrArg (Finset.sup univ)
  funext i
  rw [singleton_sup j _ (by intro k hk; simp [point, hk])]
  simp [point]

/-- Two coordinate vectors select one matrix entry. -/
lemma point_point (i : Fin p) (A : Fin p → Fin q → Trop) (j : Fin q) :
    scalar (point i) A (point j) = A i j := by
  rw [scalar_point, singleton_sup j _ (by intro k hk; simp [point, hk])]
  simp [point]

/-- Restrict a matrix to the first consecutive block. -/
def leftBlock (p q : ℕ) : UTrop (p + q) →* UTrop p where
  toFun M := UTrop.mk (fun i j => M.val (i.castAdd q) (j.castAdd q))
    ⟨fun i => M.isUtri.diag _, fun i j h => M.isUtri.below _ _ h⟩
  map_one' := by ext i j; simp [tone]
  map_mul' M N := by
    ext i j
    change (M * N).val (i.castAdd q) (j.castAdd q) = _
    rw [UTrop.val_mul, tmul, split_sup]
    have hz (k : Fin q) : N.val (k.natAdd p) (j.castAdd q) = ⊥ :=
      N.isUtri.below _ _ (by simp [Fin.lt_def]; omega)
    simp [hz, tmul]

/-- Restrict a matrix to the last consecutive block. -/
def rightBlock (p q : ℕ) : UTrop (p + q) →* UTrop q where
  toFun M := UTrop.mk (fun i j => M.val (i.natAdd p) (j.natAdd p))
    ⟨fun i => M.isUtri.diag _, fun i j h => M.isUtri.below _ _ (by simpa using h)⟩
  map_one' := by ext i j; simp [tone]
  map_mul' M N := by
    ext i j
    change (M * N).val (i.natAdd p) (j.natAdd p) = _
    rw [UTrop.val_mul, tmul, split_sup]
    have hz (k : Fin p) : M.val (i.natAdd p) (k.castAdd q) = ⊥ :=
      M.isUtri.below _ _ (by simp [Fin.lt_def]; omega)
    simp [hz, tmul]

/-- The crossing block. -/
def across (p q : ℕ) (M : UTrop (p + q)) (i : Fin p) (j : Fin q) : Trop :=
  M.val (i.castAdd q) (j.natAdd p)

/-- Restrict a context to the first and last blocks. -/
def front (p q : ℕ) (u : Fin (p + q) → Trop) (i : Fin p) := u (i.castAdd q)

/-- Restriction of a public context to the trailing block. -/
def back (p q : ℕ) (u : Fin (p + q) → Trop) (i : Fin q) := u (i.natAdd p)

private lemma split_max {α : Type} [Fintype α] (f g : α → Trop) :
    (univ.sup fun i => f i ⊔ g i) = univ.sup f ⊔ univ.sup g :=
  Finset.sup_sup

private lemma add_max_r (u v z : Trop) : (u ⊔ v) + z = (u + z) ⊔ (v + z) := by
  rcases le_total u v with h | h
  · rw [sup_eq_right.mpr h, sup_eq_right.mpr (add_le_add_left h _)]
  · rw [sup_eq_left.mpr h, sup_eq_left.mpr (add_le_add_left h _)]

private lemma add_max_l (u v z : Trop) : z + (u ⊔ v) = (z + u) ⊔ (z + v) := by
  rw [add_comm, add_max_r, add_comm u, add_comm v]

/-- A scalar is the maximum of two internal scores and a crossing score. -/
lemma scalar_split (u v : Fin (p + q) → Trop) (M : UTrop (p + q)) :
    scalar u M.val v =
      (scalar (front p q u) (leftBlock p q M).val (front p q v) ⊔
       scalar (front p q u) (across p q M) (back p q v)) ⊔
       scalar (back p q u) (rightBlock p q M).val (back p q v) := by
  have hz (i : Fin q) (j : Fin p) : M.val (i.natAdd p) (j.castAdd q) = ⊥ :=
    M.isUtri.below _ _ (by simp [Fin.lt_def]; omega)
  unfold scalar
  rw [split_sup]
  simp_rw [split_sup (m := p) (n := q)]
  simp [hz, split_max, front, back, leftBlock, rightBlock, across]

private lemma move_right {α : Type} [Fintype α] (f : α → Trop) (a : Trop) :
    univ.sup f + a = univ.sup (fun i => f i + a) := by
  by_cases h : (univ : Finset α).Nonempty
  · obtain ⟨i, hi, he⟩ := exists_mem_eq_sup _ h f
    refine le_antisymm ?_ (Finset.sup_le fun j hj =>
      add_le_add_left (Finset.le_sup (f := f) hj) _)
    rw [he]
    exact Finset.le_sup (f := fun j => f j + a) hi
  · simp [not_nonempty_iff_eq_empty.mp h]

private lemma move_left {α : Type} [Fintype α] (a : Trop) (f : α → Trop) :
    a + univ.sup f = univ.sup (fun i => a + f i) := by
  rw [add_comm, move_right]
  simp [add_comm]

/-- Update a starting row by the left block of the earlier interval. -/
def advance (u : Fin p → Trop) (A : UTrop p) (i : Fin p) :=
  scalar u A.val (point i)

/-- Update a terminal column by the right block of the later interval. -/
def retreat (v : Fin q → Trop) (B : UTrop q) (j : Fin q) :=
  scalar (point j) B.val v

/-- Split a crossing at a time cut. -/
theorem crossing_split (u : Fin p → Trop) (v : Fin q → Trop)
    (M N : UTrop (p + q)) :
    scalar u (across p q (M * N)) v =
      scalar u (across p q M) (retreat v (rightBlock p q N)) ⊔
      scalar (advance u (leftBlock p q M)) (across p q N) v := by
  unfold scalar across
  simp only [advance, retreat, point_scalar, scalar_point]
  simp only [UTrop.val_mul, tmul, split_sup (m := p) (n := q), add_max_r,
    add_max_l, split_max]
  rw [_root_.sup_comm]
  congr 1
  · apply congrArg (Finset.sup univ)
    funext i
    simp only [move_left, move_right, rightBlock, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Finset.sup_comm]
    simp [add_assoc]
  · simp only [move_left, move_right, leftBlock, MonoidHom.coe_mk, OneHom.coe_mk]
    conv_lhs => rw [Finset.sup_comm]
    conv_rhs => rw [Finset.sup_comm]
    refine congrArg (fun f : Fin q → Trop => univ.sup f) ?_
    funext j
    rw [Finset.sup_comm]
    simp [add_assoc]

end MonoidProduct.Tropical.LongProduct
