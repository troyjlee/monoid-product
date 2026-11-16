/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.ScaleEstimation
import MonoidProduct.Jones.SamplerBudget

/-!
# Regression checks for the source-sampler ledger

* The cascade tests thresholds in descending order (`stage_order`).
* Two independent fair-coin detectors: the cascade says NO with probability `1/4` and YES with
  probability `3/4`, the exact product law (`two_coins_no`, `two_coins_yes`).
* A YES at the top threshold makes the cascade say YES even if every lower detector would say
  NO (`top_yes`).
* At block size one every source is selected (`all_selected`).
* The exponents at `θ = 0`, `δ = 1`, and the single-guess weight (`exponents_zero`,
  `single_guess`, `two_guesses`).
-/

namespace MonoidProduct.Jones.SamplerChecks

open MonoidProduct.Infix.CappedQueryStopped MonoidProduct.Jones.ThresholdCascade
open MonoidProduct.Jones.ScaleEstimation MonoidProduct.Jones.SamplerBudget
open MonoidProduct.Jones.SourceIsolation MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.M2

/-- A query-free fair-coin detector on a one-letter alphabet. -/
noncomputable def coin : Preparation (Fin 1) Bool (Option Unit) :=
  Preparation.classicalSeed (fun _ => 1 / 2) (fun _ => by norm_num) (by simp)

/-- A query-free detector with a fixed answer. -/
def fixed (o : Option Unit) : Preparation (Fin 1) Bool (Option Unit) := Preparation.pure o

theorem stage_order : stageExponent 3 0 = 2 ∧ stageExponent 3 1 = 1 ∧ stageExponent 3 2 = 0 := by
  exact ⟨rfl, rfl, rfl⟩

theorem two_coins_no (x : Fin 1 → Bool) :
    (cascade 2 (fun _ => coin)).prob x none = 1 / 4 := by
  rw [cascade_prob_none]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, coin,
    Preparation.classicalSeed_prob]
  norm_num

theorem two_coins_yes (x : Fin 1 → Bool) :
    (cascade 2 (fun _ => coin)).prob x (some ()) = 3 / 4 := by
  have h := (cascade 2 (fun _ => coin)).sum_prob x
  rw [Fintype.sum_option, two_coins_no] at h
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  linarith

theorem top_yes (x : Fin 1 → Bool) :
    (cascade 3 (fun h => if h = 2 then fixed (some ()) else fixed none)).prob x (some ()) = 1 := by
  have hn : (cascade 3 (fun h => if h = 2 then fixed (some ()) else fixed none)).prob x none =
      0 := by
    rw [cascade_prob_none]
    simp [Finset.prod_range_succ, fixed, Preparation.pure_prob]
  have h := (cascade 3 (fun h => if h = 2 then fixed (some ()) else fixed none)).sum_prob x
  rw [Fintype.sum_option, hn] at h
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  linarith

theorem all_selected (σ : Mask {0, 3, 5} 1) :
    selectedSources {⟨0, 2⟩, ⟨3, 7⟩} Nat.one_pos σ = {⟨0, 2⟩, ⟨3, 7⟩} := by
  exact selectedSources_one _ _ (by simp) σ

theorem exponents_zero : alpha 0 = 1 / 4 ∧ beta 0 = 1 / 4 ∧ gamma 0 1 = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [alpha, beta, gamma] <;> norm_num

theorem single_guess : guessWeight 1 0 = 1 := by
  simp [guessWeight]

theorem two_guesses : guessWeight 2 0 = 1 / (1 + (2 : ℝ) ^ (-(1 / 4 : ℝ))) := by
  simp [guessWeight, Finset.sum_range_succ, neg_div]

end MonoidProduct.Jones.SamplerChecks
