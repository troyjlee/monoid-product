import MonoidProduct.Tropical.LongProduct.Rows
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# Leaf scores factor through a common prefix row

Every crossing at a specified time has a prefix row independent of
the output column. After the crossing letter the remaining answer is
one scalar on a masked right-block word.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {X I σ : Type} {k p q h : ℕ}

/-- Adding a tropical weight commutes with a finite maximum on the left. -/
lemma sup_plus {α : Type} (M : Finset α) (f : α → Trop) (b : Trop) :
    M.sup f + b = M.sup (fun i => f i + b) := by
  by_cases hm : M.Nonempty
  · obtain ⟨i, hi, he⟩ := exists_mem_eq_sup _ hm f
    refine le_antisymm ?_ (Finset.sup_le fun j hj =>
      add_le_add_left (Finset.le_sup (f := f) hj) _)
    rw [he]
    exact Finset.le_sup (f := fun j => f j + b) hi
  · simp [not_nonempty_iff_eq_empty.mp hm]

/-- Adding a tropical weight commutes with a finite maximum on the right. -/
lemma plus_sup {α : Type} [Fintype α] (b : Trop) (f : α → Trop) :
    b + univ.sup f = univ.sup (fun i => b + f i) := by
  rw [add_comm, sup_plus]
  simp [add_comm]

private lemma scalar_mul (u v : Fin k → Trop) (M N : UTrop k) :
    scalar u (M * N).val v = scalar u M.val (retreat v N) := by
  unfold scalar
  simp only [UTrop.val_mul, tmul, retreat, scalar_point, plus_sup, sup_plus]
  apply congrArg (fun f : Fin k → Trop => univ.sup f)
  funext i
  rw [Finset.sup_comm]
  simp [add_assoc]

/-- Decompose a scalar by the final coordinate of the walk. -/
lemma scalar_row (u : Fin p → Trop) (A : Fin p → Fin q → Trop) (v : Fin q → Trop) :
    scalar u A v = univ.sup fun j => scalar u A (point j) + v j := by
  simp only [point_scalar, sup_plus]
  unfold scalar
  rw [Finset.sup_comm]

/-- Context just before the crossing slot. -/
def beforeRow : (h : ℕ) → (Fin p → Trop) → (Slot h → UTrop (p + q)) → Slot h → Fin p → Trop
  | 0, u, _, _ => u
  | h + 1, u, w, i => Sum.elim
    (beforeRow h u (fun j => w (Sum.inl j)))
    (beforeRow h (advance u (leftBlock p q (node h (fun j => w (Sum.inl j)))))
      (fun j => w (Sum.inr j))) i

/-- Keep the right-block suffix strictly after the crossing slot. -/
def suffix : (h : ℕ) → (Slot h → UTrop (p + q)) → Slot h → Slot h → UTrop q
  | 0, _, _, _ => 1
  | h + 1, w, i, j =>
    Sum.elim (fun a => Sum.elim (suffix h (fun i => w (Sum.inl i)) a)
        (fun b => rightBlock p q (w (Sum.inr b))) j)
      (fun a => Sum.elim (fun _ => 1) (suffix h (fun i => w (Sum.inr i)) a) j) i

private lemma node_idle (k h : ℕ) : node h (fun _ => (1 : UTrop k)) = 1 := by
  induction h <;> simp [node, *]

/-- The row immediately after the strict transition. -/
def afterRow (u : Fin p → Trop) (w : Slot h → UTrop (p + q)) (i : Slot h) (j : Fin q) :=
  scalar (beforeRow h u w i) (across p q (w i)) (point j)

/-- Exact numerical value for any terminal vector, including bottom entries. -/
theorem candidate_factor (h : ℕ) (u : Fin p → Trop) (v : Fin q → Trop)
    (w : Slot h → UTrop (p + q)) (i : Slot h) :
    candidate h u v w i = scalar (afterRow u w i) (node h (suffix h w i)).val v := by
  induction h generalizing u v with
  | zero =>
    change Unit at i
    cases i
    have ht (z : Fin q → Trop) : scalar z (1 : UTrop q).val v = univ.sup fun j => z j + v j := by
      apply congrArg (fun f : Fin q → Trop => univ.sup f)
      funext j
      rw [singleton_sup j _ (by intro a ha; simp [tone, Ne.symm ha])]
      simp [tone]
    simp only [candidate, suffix, node, ht]
    exact scalar_row _ _ _
  | succ h ih =>
    change Slot h ⊕ Slot h at i
    cases i with
    | inl i =>
      simp only [candidate, Sum.elim_inl, ih]
      simp only [suffix, Sum.elim_inl, node, Sum.elim_inr, node_map, scalar_mul, boundary]
      rfl
    | inr i =>
      simp only [candidate, Sum.elim_inr, ih]
      simp only [suffix, Sum.elim_inr, node, Sum.elim_inl, node_idle, one_mul, boundary]
      rfl

/-- A masked suffix retains one-address access to its letters. -/
lemma suffix_local [Nonempty I] {read : X → I → σ}
    {W : X → Slot h → UTrop (p + q)} (hw : LocalTree read W) (i : Slot h) :
    LocalTree read (h := h) (fun x => suffix (p := p) (q := q) h (W x) i) := by
  induction h with
  | zero =>
    obtain ⟨l⟩ := ‹Nonempty I›
    exact fun _ => ⟨l, fun _ _ _ => rfl⟩
  | succ h ih =>
    change Slot h ⊕ Slot h at i
    intro j
    change Slot h ⊕ Slot h at j
    cases i <;> cases j
    · exact ih (W := fun x k => W x (Sum.inl k)) (fun k => hw (.inl k)) _ _
    · rename_i a b
      obtain ⟨l, he⟩ := hw (.inr b)
      exact ⟨l, fun x y e => congrArg (rightBlock p q) (he x y e)⟩
    · obtain ⟨l⟩ := ‹Nonempty I›
      exact ⟨l, fun _ _ _ => rfl⟩
    · exact ih (W := fun x k => W x (Sum.inr k)) (fun k => hw (.inr k)) _ _

/-- One item row per crossing time, simultaneously for all terminal states. -/
def columns (W : X → Slot h → UTrop (p + q)) (u : Fin p → Trop) (x : X)
    (i : Slot h) (j : Fin q) := candidate h u (point j) (W x) i

/-- Terminal weights can be applied after taking columnwise maxima. -/
lemma columns_score (W : X → Slot h → UTrop (p + q)) (u : Fin p → Trop)
    (x : X) (M : Finset (Slot h)) (v : Fin q → Trop) :
    score (masked (columns W u) M x) v = M.sup (candidate h u v (W x)) := by
  unfold score masked columns
  simp only [sup_plus]
  rw [Finset.sup_comm]
  apply Finset.sup_congr rfl
  intro i _
  simp only [candidate_factor]
  exact (scalar_row _ _ _).symm

end MonoidProduct.Tropical.LongProduct
