import MonoidProduct.Dyck.FixedHeight.VolumeFunding

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! # Raw charges and useful mass of the same public volume mixture

All branches are actual finite preparations. Bounds are unconditional in the
selected volume branch, and the adequate branch is chosen only in the proof.
-/
namespace MonoidProduct.FixedHeight
open scoped BigOperators
open MonoidProduct.Infix.CappedQueryStopped MonoidProduct.M2

variable {ι σ O : Type} [Fintype ι] [DecidableEq ι]
  [Fintype σ] [DecidableEq σ] [Fintype O] [DecidableEq O]

/-- Reciprocal geometric branch charge bounds give at most one common charge
per public budget scale, with one shared final verifier. -/
theorem volumeMixture_charge_le {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (N : ℕ)
    (P : Fin (N + 1) → Preparation ι σ O) (x : ι → σ) (S : O → ℝ)
    (hc : ∀ j, preparationCharge (P j) x S ≤ C / r ^ j.val) :
    preparationCharge (volumeMixture r hr.le N P) x S ≤ (N + 1 : ℕ) * C := by
  rw [volumeMixture, mixture_charge]
  exact budget_average_cost hr hC N _ hc

/-- An adequate public budget contributes its unconditioned good mass, with
no postselection on a successful mask or a correct previous search. -/
theorem volumeMixture_good_at {r c : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (N : ℕ) (P : Fin (N + 1) → Preparation ι σ O) (x : ι → σ) (E : O → Prop)
    (j : Fin (N + 1)) (hc : 0 ≤ c) (hg : c ≤ prepEventMass (P j) x E) :
    (1 - r) * r ^ j.val * c ≤ prepEventMass (volumeMixture r hr N P) x E := by
  apply le_trans _ (mixture_event_ge (budgetWeight r N) (budgetWeight_nonneg hr N)
    (budgetWeight_sum hr N) P x E j)
  exact mul_le_mul (budgetWeight_lower hr hr1 N j) hg hc (budgetWeight_nonneg hr N j)

/-- Giving the dense fallback at most half the total probability preserves at
least half the sparse branch's useful-output mass. -/
theorem denseAugmented_sparse_good (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hhalf : p ≤ 1 / 2) (sparse dense : Preparation ι σ O)
    (x : ι → σ) (E : O → Prop) :
    (1 / 2) * prepEventMass sparse x E ≤
      prepEventMass (denseAugmented p hp hp1 sparse dense) x E := by
  rw [denseAugmented_event]
  have hs := (prepEventMass_bounds sparse x E).1
  have hd := mul_nonneg hp (prepEventMass_bounds dense x E).1
  nlinarith

/-- Sparse work plus the weighted dense work bounds the charge of their actual
combined preparation, using exactly the same final-label verifier. -/
theorem denseAugmented_charge_le (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (sparse dense : Preparation ι σ O) (x : ι → σ) (S : O → ℝ)
    {A B : ℝ} (hA : 0 ≤ A) (hs : preparationCharge sparse x S ≤ A)
    (hd : p * preparationCharge dense x S ≤ B) :
    preparationCharge (denseAugmented p hp hp1 sparse dense) x S ≤ A + B := by
  rw [denseAugmented_charge]
  have hh := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hp1)
  nlinarith [mul_nonneg hp hA]

/-- The sparse and dense useful-event lower bounds hold for one and the same
finite preparation; no separately optimized output-side witnesses are combined. -/
theorem denseAugmented_two_good_bounds {α b c d : ℝ} (hα : 0 ≤ α) (hb : 1 ≤ b)
    (sparse dense : Preparation ι σ O) (x : ι → σ) (E : O → Prop)
    (hs : c ≤ prepEventMass sparse x E) (hd : d ≤ prepEventMass dense x E) :
    let hp := denseProbability_bounds hα hb
    let P := denseAugmented (denseProbability α b) hp.1.le (by linarith [hp.2]) sparse dense
    (c / 2 ≤ prepEventMass P x E) ∧
      (d / 2 * b ^ (-α) ≤ prepEventMass P x E) := by
  dsimp only
  have h := denseProbability_bounds hα hb
  constructor
  · have hh := denseAugmented_sparse_good (denseProbability α b) h.1.le
      (by linarith [h.2]) h.2 sparse dense x E
    linarith
  · have hh := denseAugmented_dense_good (denseProbability α b) h.1.le
      (by linarith [h.2]) sparse dense x E
    have hm := mul_le_mul_of_nonneg_left hd h.1.le
    have heq : denseProbability α b * d = d / 2 * b ^ (-α) := by
      unfold denseProbability
      ring
    rw [heq] at hm
    exact hm.trans hh

end MonoidProduct.FixedHeight
