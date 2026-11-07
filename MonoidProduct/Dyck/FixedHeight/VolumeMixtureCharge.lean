import MonoidProduct.Dyck.FixedHeight.VolumeMixture

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Shared final validity charges and the dense-base branch

The final verifier is the same in every branch. In particular a dense base
does not change the EMPTY predicate or its original-carrier validity dual.
-/
namespace MonoidProduct.FixedHeight
open scoped BigOperators
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.M2

variable {ι σ O J : Type} [Fintype ι] [DecidableEq ι]
  [Fintype σ] [DecidableEq σ] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]

/-- The raw Gram charge before purification: twice expected active-query work
plus the actual probability-weighted final Boolean validity loads. -/
noncomputable def preparationCharge (P : Preparation ι σ O) (x : ι → σ)
    (S : O → ℝ) : ℝ := 2 * P.cost x + ∑ o, P.prob x o * S o

/-- With one shared final verifier, raw charges mix linearly on every input,
including failures of volume promises and all erroneous output labels. -/
theorem mixture_charge (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (P : J → Preparation ι σ O) (x : ι → σ) (S : O → ℝ) :
    preparationCharge (Preparation.mixture w hw hs P) x S =
      ∑ j, w j * preparationCharge (P j) x S := by
  simp only [preparationCharge, Preparation.mixture_cost, Preparation.mixture_prob,
    Finset.sum_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun o j => w j * (P j).prob x o * S o)]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    ring
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro o _
    ring

/-- Final output events also mix linearly, without conditioning on good masks. -/
theorem mixture_event (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (P : J → Preparation ι σ O) (x : ι → σ) (E : O → Prop) :
    prepEventMass (Preparation.mixture w hw hs P) x E =
      ∑ j, w j * prepEventMass (P j) x E := by
  classical
  unfold prepEventMass
  simp only [Preparation.mixture_prob, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  by_cases ho : E o <;> simp [ho]

/-- Any particular adequate volume guess contributes its full unconditional
weighted good-output mass. -/
theorem mixture_event_ge (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (P : J → Preparation ι σ O) (x : ι → σ) (E : O → Prop) (j : J) :
    w j * prepEventMass (P j) x E ≤
      prepEventMass (Preparation.mixture w hw hs P) x E := by
  rw [mixture_event]
  exact Finset.single_le_sum
    (fun i _ => mul_nonneg (hw i) (prepEventMass_bounds (P i) x E).1) (Finset.mem_univ j)

/-- A public sparse-probability dense branch, retaining both branches' histories. -/
noncomputable def denseAugmented (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (sparse dense : Preparation ι σ O) : Preparation ι σ O :=
  Preparation.mixture (![1 - p, p] : Fin 2 → ℝ)
    (by intro j; fin_cases j <;> simp <;> linarith)
    (by simp [Fin.sum_univ_two]) (![sparse, dense])

/-- The dense augmentation uses the same output validity loads on both branches. -/
theorem denseAugmented_charge (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (sparse dense : Preparation ι σ O) (x : ι → σ) (S : O → ℝ) :
    preparationCharge (denseAugmented p hp hp1 sparse dense) x S =
      (1 - p) * preparationCharge sparse x S + p * preparationCharge dense x S := by
  simp only [denseAugmented, mixture_charge, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Sparse and dense good masses belong to one preparation, not two separately
chosen duals. -/
theorem denseAugmented_event (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (sparse dense : Preparation ι σ O) (x : ι → σ) (E : O → Prop) :
    prepEventMass (denseAugmented p hp hp1 sparse dense) x E =
      (1 - p) * prepEventMass sparse x E + p * prepEventMass dense x E := by
  simp only [denseAugmented, mixture_event, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The dense branch supplies its advertised progress even if every sparse
branch is outside its volume promise. -/
theorem denseAugmented_dense_good (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (sparse dense : Preparation ι σ O) (x : ι → σ) (E : O → Prop) :
    p * prepEventMass dense x E ≤ prepEventMass (denseAugmented p hp hp1 sparse dense) x E := by
  rw [denseAugmented_event]
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hp1)
    (prepEventMass_bounds sparse x E).1)

end MonoidProduct.FixedHeight
