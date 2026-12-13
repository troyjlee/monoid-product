import MonoidProduct.Tropical.LongProduct.Threshold
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# From rows to columns and time-cut information

Reversing the state order and transposing is an antihomomorphism.
Reversing the two branches at every time cut restores the product order.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {X I σ : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype σ] [DecidableEq σ] {read : X → I → σ}
  {k h H p q : ℕ} {C : ℝ}

/-- Budget for a public starting row times the product. -/
def RowBudget (I σ : Type) [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ]
    (H k : ℕ) (C : ℝ) : Prop :=
  ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {r : Y → I → σ} {h : ℕ},
    Function.Injective r → h ≤ H → ∀ W : Y → Slot h → UTrop k,
    LocalTree r W → ∀ u, HasDualOn r (fun y => advance u (node h (W y))) (duration h * C)

private def turn (M : UTrop k) : UTrop k :=
  UTrop.mk (fun i j => M.val j.rev i.rev)
    ⟨fun _ => M.isUtri.diag _, fun _ _ h => M.isUtri.below _ _ (Fin.rev_lt_rev.mpr h)⟩

private lemma sup_rev (f : Fin k → Trop) : (univ.sup fun i : Fin k => f i.rev) = univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun _ _ => Finset.le_sup (mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    simpa using (Finset.le_sup (f := fun j : Fin k => f j.rev) (mem_univ i.rev))

private lemma turn_mul (M N : UTrop k) : turn (M * N) = turn N * turn M := by
  ext i j
  change (M * N).val j.rev i.rev = _
  rw [UTrop.val_mul, UTrop.val_mul, tmul, ← sup_rev]
  simp [turn, tmul, add_comm]

private def mirror : (h : ℕ) → (Slot h → UTrop k) → Slot h → UTrop k
  | 0, w, _ => turn (w ())
  | h + 1, w, j => Sum.elim (mirror h (fun i => w (Sum.inr i)))
    (mirror h (fun i => w (Sum.inl i))) j

private lemma mirror_node (h : ℕ) (w : Slot h → UTrop k) :
    node h (mirror h w) = turn (node h w) := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [node, mirror, Sum.elim_inl, Sum.elim_inr, ih, turn_mul]

private lemma mirror_local {W : X → Slot h → UTrop k} (hw : LocalTree read W) :
    LocalTree read (fun x => mirror h (W x)) := by
  induction h with
  | zero =>
    obtain ⟨i, hi⟩ := hw ()
    exact fun _ => ⟨i, fun x y he => congrArg turn (hi x y he)⟩
  | succ h ih =>
    rintro (i | i)
    · exact ih (W := fun x j => W x (Sum.inr j)) (fun j => hw (.inr j)) i
    · exact ih (W := fun x j => W x (Sum.inl j)) (fun j => hw (.inl j)) i

/-- A terminal column has the same cost as a starting row. -/
theorem column_budget (hb : RowBudget I σ H k C) (hi : Function.Injective read)
    (hh : h ≤ H) {W : X → Slot h → UTrop k} (hw : LocalTree read W)
    (v : Fin k → Trop) :
    HasDualOn read (fun x => retreat v (node h (W x))) (duration h * C) := by
  have he (x : X) (i : Fin k) :
      advance (fun j => v j.rev) (node h (mirror h (W x))) i =
        retreat v (node h (W x)) i.rev := by
    rw [mirror_node, advance, retreat, point_scalar, scalar_point]
    rw [← sup_rev (fun j => (node h (W x)).val i.rev j + v j)]
    simp [turn, add_comm]
  apply (hb hi hh _ (mirror_local hw) (fun j => v j.rev)).ofKer
  intro x y
  constructor
  · intro hx
    exact funext fun j => by simpa only [he, Fin.rev_rev] using congrFun hx j.rev
  · intro hx
    exact funext fun j => by rw [he, he, hx]

/-- A principal subproduct can use the original query addresses. -/
lemma row_block (hb : RowBudget I σ H p C) (hi : Function.Injective read)
    (hh : h ≤ H) {W : X → Slot h → UTrop k} (hw : LocalTree read W)
    (f : UTrop k →* UTrop p) (u : Fin p → Trop) :
    HasDualOn read (fun x => advance u (f (node h (W x)))) (duration h * C) := by
  have hs : LocalTree read (h := h) (fun x i => f (W x i)) := by
    intro j
    obtain ⟨i, he⟩ := hw j
    exact ⟨i, fun x y h => congrArg f (he x y h)⟩
  exact (hb hi hh _ hs u).ofEq fun x => by rw [node_map]

/-- Two vector calls suffice at a cut, independently of the sizes of
the vectors. -/
theorem cut_of_rows (hl : RowBudget I σ H p C) (hr : RowBudget I σ H q C) :
    CutBudget I σ H p q (2 * C) := by
  intro Y inst dec r t hi hh W hw u v
  have hw₁ : LocalTree r (h := t) (fun x i => W x (Sum.inl i)) := fun j => hw (.inl j)
  have hw₂ : LocalTree r (h := t) (fun x i => rightBlock p q (W x (Sum.inr i))) := by
    intro j
    obtain ⟨i, he⟩ := hw (.inr j)
    exact ⟨i, fun x y h => congrArg (rightBlock p q) (he x y h)⟩
  have h₁ := row_block hl hi (by omega) hw₁ (leftBlock p q) u
  have h₂ := column_budget hr hi (by omega) hw₂ v
  refine ((joint_dual h₁ h₂).mono (le_of_eq (by ring))).ofEq ?_
  intro x
  simp [boundary, node_map]

end MonoidProduct.Tropical.LongProduct
