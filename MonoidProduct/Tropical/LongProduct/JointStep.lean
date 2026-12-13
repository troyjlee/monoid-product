import MonoidProduct.Tropical.LongProduct.RowCrossing
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# Simultaneous induction for rows and scalars

Both children supply one scalar for C and one vector for R C, per
square root of length. The parent scalar costs R C times a polynomial
in the time height and its row costs at most R times as much.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {I σ : Type} [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ]
  {k H p q : ℕ} {R C : ℝ}

/-- Normalized bounds with a common parameter R for the row overhead. -/
structure Both (I σ : Type) [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ]
    (H k : ℕ) (R C : ℝ) : Prop where
  /-- All pairs of public boundary vectors. -/
  single : ScalarBudget I σ H k C
  /-- All public starting rows. -/
  row : RowBudget I σ H k (R * C)

private lemma advance_front (u : Fin (p + q) → Trop) (M : UTrop (p + q)) (j : Fin p) :
    advance u M (j.castAdd q) = advance (front p q u) (leftBlock p q M) j := by
  have he (i : Fin q) : M.val (i.natAdd p) (j.castAdd q) = ⊥ :=
    M.isUtri.below _ _ (by simp [Fin.lt_def]; omega)
  rw [advance, point_scalar, split_sup, advance, point_scalar]
  simp [he, front, leftBlock]

private lemma advance_back (u : Fin (p + q) → Trop) (M : UTrop (p + q)) (j : Fin q) :
    advance u M (j.natAdd p) =
      scalar (front p q u) (across p q M) (point j) ⊔
      advance (back p q u) (rightBlock p q M) j := by
  rw [advance, point_scalar, split_sup, point_scalar, advance, point_scalar]
  rfl

private lemma combine_cost (h : ℕ) (hr : 1 ≤ R) (hc : 1 ≤ C) {t : ℝ} (ht : t ≤ R) :
    3 * (duration h * (R * C) + duration h * (R * C) +
      duration h * t * (R * C) * rowFactor H) ≤
      duration h * (R * (rowOverhead H * R * C)) := by
  have hr' : 0 < R := by linarith
  have hc' : 0 < C := by linarith
  have hd := duration_pos h
  have hf := rowFactor_nonneg H
  have h₁ := mul_le_mul_of_nonneg_left hr (show 0 ≤ duration h * R * C by positivity)
  have h₂ := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ duration h * R * C * rowFactor H by positivity)
  unfold rowOverhead
  linarith

/-- The scalar and the entire row satisfy one common recurrence. -/
theorem Both.split (left : Both I σ H p R C) (right : Both I σ H q R C)
    (hr : 1 ≤ R) (hc : 1 ≤ C) (hq : 0 < q) (hq' : q ≤ 2 ^ H) (hR : √(q : ℝ) ≤ R) :
    Both I σ H (p + q) R (rowOverhead H * R * C) := by
  have hr' : 0 < R := by linarith
  have hc' : 0 < C := by linarith
  have hf := rowFactor_nonneg H
  constructor
  · intro X inst dec read hi h hh W hw u v
    have hd := duration_pos h
    have h₁ := block_budget left.single hi hh hw (leftBlock p q) (front p q u) (front p q v)
    have h₂ := block_budget right.single hi hh hw (rightBlock p q) (back p q u) (back p q v)
    have h₃ := vector_crossing left.row right.row right.single hr hc
      (by simpa using (Nat.one_le_pow H 2 (by decide)) : Fintype.card Unit ≤ 2 ^ H)
      (by simpa using hr) hi hh hw
      (front p q u) (fun _ : Unit => back p q v)
    have hx := joint_dual (joint_dual h₁ h₂) h₃
    have hu := output_dual hi (by positivity) hx
      (f := fun x => scalar u (node h (W x)).val v) (by
        intro x y he
        rw [scalar_split (p := p) (q := q), scalar_split (p := p) (q := q) u v (node h (W y))]
        exact congrArg (fun z : (Trop × Trop) × (Unit → Trop) =>
          (z.1.1 ⊔ z.2 ()) ⊔ z.1.2) he)
    apply hu.mono
    simp only [Fintype.card_unit, Nat.cast_one, sqrt_one, mul_one]
    unfold rowOverhead
    linarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ duration h * C by positivity)]
  · intro X inst dec read h hi hh W hw u
    have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    have hd := duration_pos h
    have h₁ := row_block left.row hi hh hw (leftBlock p q) (front p q u)
    have h₂ := row_block right.row hi hh hw (rightBlock p q) (back p q u)
    have h₃ := vector_crossing left.row right.row right.single hr hc
      (by simpa using hq' : Fintype.card (Fin q) ≤ 2 ^ H)
      (by simpa using hR) hi hh hw (front p q u) point
    have hx := joint_dual (joint_dual h₁ h₂) h₃
    have hu := output_dual hi (by positivity) hx
      (f := fun x => advance u (node h (W x))) (by
        intro x y he
        simp only [Prod.mk.injEq] at he
        funext j
        refine Fin.addCases ?_ ?_ j
        · intro i
          rw [advance_front, advance_front, he.1.1]
        · intro i
          rw [advance_back, advance_back, he.1.2, congrFun he.2 i])
    apply hu.mono
    rw [Fintype.card_fin]
    exact combine_cost h hr hc hR

end MonoidProduct.Tropical.LongProduct
