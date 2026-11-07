import MonoidProduct.Dyck.M2.RootResetPreparation
import MonoidProduct.Dyck.M2.ResetOutputValidity

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact purification of the concrete stratified M₂ reset preparation

Every validity and progress estimate below belongs to the actual finite
physical preparation. This module isolates only its quantitative budget as
a parameter, so the unconditional budget theorem can instantiate it directly.
-/
namespace MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix Purification
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open scoped Matrix Classical

/-- The genuine preparation and exact total validity Grams produce all local
separator data, once its actual inputwise expected-work budget is inserted. -/
theorem exists_rootSeparatorGramData_of_budget (F : StratifiedDetectorFamily)
    {n : ℕ} (hn : 0 < n) (C : ℝ)
    (hbudget : ∀ x : M2Word n,
      2 * (rootResetPreparation F hn).cost x +
        (∑ p, (rootResetPreparation F hn).prob x p * resetOutputValidityCost 512 p) ≤
      C * Real.sqrt (n : ℝ) * rootEnvelope (resetCount x)) :
    Nonempty (M2SeparatorGramData n 512 (8000000 * C) (1 / 8000000)) := by
  let P := rootResetPreparation F hn
  let v : ResetOutput n → M2Word n → Bool := fun p x => decide (resetOutputValid 512 x p)
  choose V hV hVR hVS using fun p : ResetOutput n => exists_resetOutputValidityGram 512 p
  have hdata := P.gram_data
  have hnorm := hdata.2.2.1
  have hvdiag (x : M2Word n) : labelGram P.labelKernel v true x x =
      prepEventMass P x (resetOutputValid 512 x) := by
    simp only [labelGram, Matrix.sum_apply, restrictKernel, Matrix.of_apply,
      and_self, v, decide_eq_true_eq, Preparation.labelKernel_diag, prepEventMass]
  have hsuccess (x : M2Word n) :
      (1 / 8000000 : ℝ) ≤ labelGram P.labelKernel v true x x := by
    rw [hvdiag]
    exact rootResetPreparation_valid F hn x
  have hbad (x : M2Word n) : labelGram P.labelKernel v false x x < 1 := by
    have hh := labelGram_diag_add P.labelKernel v x
    rw [hnorm x] at hh
    linarith [hsuccess x]
  obtain ⟨_, hunit, H, hH, hHR, hHS⟩ := purify_labels id v
    hdata.1 hdata.2.1 hV (by norm_num : (0 : ℝ) < 1 / 8000000) hnorm hsuccess
    hdata.2.2.2.1 hdata.2.2.2.2 hVR (fun p b x => hVS p b x)
  refine ⟨{
    mass := purifiedLabel P.labelKernel v
    prep := H
    mass_psd := purifiedLabel_posSemidef hdata.2.1 v hbad
    prep_psd := hH
    normalized := ?_
    supported := ?_
    prep_factor := ?_
    prep_load := ?_
    progress := ?_
  }⟩
  · intro x
    have hh := congrFun₂ (sum_purifiedLabel P.labelKernel v) x x
    simpa only [Matrix.sum_apply, hunit x] using hh
  · intro p x y hne
    constructor
    · by_contra hx
      apply hne
      exact purifiedLabel_invalid P.labelKernel v p x y (by simp [v, hx])
    · by_contra hy
      apply hne
      simp [purifiedLabel, restrictKernel, Matrix.hadamard_apply, v, hy]
  · intro x y
    rw [hHR]
    have hh := congrFun₂ (sum_purifiedLabel P.labelKernel v) x y
    simpa only [Matrix.sum_apply] using congrArg (fun z : ℝ => 1 - z) hh.symm
  · intro side x
    apply (hHS side x).trans
    simp only [P.labelKernel_diag]
    have hb := hbudget x
    change (2 * P.cost x + ∑ p, P.prob x p * resetOutputValidityCost 512 p) /
      (1 / 8000000) ≤ _
    change 2 * P.cost x + ∑ p, P.prob x p * resetOutputValidityCost 512 p ≤ _ at hb
    linarith
  · intro x _
    apply (rootResetPreparation_good F hn x).trans
    apply Finset.sum_le_sum
    intro p _
    rw [purifiedLabel_diag P.labelKernel v hnorm, hvdiag]
    simp only [P.labelKernel_diag]
    by_cases hv : resetOutputValid 512 x p <;> by_cases hp : ResetProgress 512 x p
    · simp only [hv, hp, true_and, ite_true, v, decide_true]
      have hden : 0 < prepEventMass P x (resetOutputValid 512 x) := by
        have h := rootResetPreparation_valid F hn x
        change (1 / 8000000 : ℝ) ≤ prepEventMass P x _ at h
        linarith
      have hle := (prepEventMass_bounds P x (resetOutputValid 512 x)).2
      apply (le_div_iff₀ hden).mpr
      exact (mul_le_mul_of_nonneg_left hle (P.prob_nonneg x p)).trans_eq (mul_one _)
    · simp [hp]
    · simp [hv, hp, v]
    · simp [hp]

end MonoidProduct.M2
