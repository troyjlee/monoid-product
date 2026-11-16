/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.SourceIsolation

/-!
# A Chernoff lower tail for public block masks

A public mask chooses one slot uniformly and independently in each block of `B` slots
(`Mask P B`). A block holding several eligible source starts contributes at most one selected
source, so the selected source count is a sum of independent block Bernoulli variables with
mean `μ = s / B` (`lem:sampler`, paragraph "One volume allowance"). The exponential moment
factors over the blocks, and Markov's inequality gives `P[count < μ / 2] ≤ exp (-μ / 8)`.

Combined with a threshold cascade's false-NO bound `2 ^ a η / (u + 1) ^ a` at selected count
`u ≥ 1`, this proves the premature-stop bound `eq:premature`:
`P[NO] ≤ exp (-μ / 8) + 4 ^ a η / μ ^ a` (`premature_no_le`). The bound holds for every
physical input, with no volume promise.
-/

namespace MonoidProduct.Jones.MaskChernoff

open Finset MonoidProduct.M2 MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.Jones.SourceIsolation
open scoped BigOperators

private theorem resetCount_eq_sum_blocks {k b : ℕ} (R : Finset (StratifiedSite k b))
    (σ : StratifiedMask k b) :
    (stratifiedResetCount R σ : ℝ) = ∑ i, if (i, σ i) ∈ R then (1 : ℝ) else 0 := by
  classical
  rw [stratifiedResetCount_eq_sum, ← Finset.univ_inter R, ← Finset.sum_ite_mem,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have h (j : Fin b) : (if (i, j) ∈ R then (if σ.Selects (i, j) then (1 : ℝ) else 0) else 0) =
      if σ i = j then (if (i, j) ∈ R then 1 else 0) else 0 := by
    unfold StratifiedMask.Selects
    split_ifs <;> simp_all
  simp_rw [h, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.univ_inter]

/-- The uniform average of a product of per-block factors is the product of the per-block
averages. -/
private theorem stratifiedAverage_prod {k b : ℕ} (g : Fin k → Fin b → ℝ) :
    stratifiedAverage (fun σ => ∏ i, g i (σ i)) = ∏ i, (∑ j, g i j) / b := by
  classical
  unfold stratifiedAverage
  rw [Fintype.expect_eq_sum_div_card, ← Fintype.prod_sum, Finset.prod_div_distrib]
  simp

/-- The exponential moment of the selected count factors over the independent blocks:
`E exp (-l X) ≤ exp (-(1 - exp (-l)) |R| / b)` for every real `l`. -/
theorem stratified_exp_moment {k b : ℕ} (hb : 0 < b) (R : Finset (StratifiedSite k b))
    (l : ℝ) :
    stratifiedAverage (fun σ => Real.exp (-l * (stratifiedResetCount R σ : ℝ))) ≤
      Real.exp (-(1 - Real.exp (-l)) * ((R.card : ℝ) / b)) := by
  classical
  set q := 1 - Real.exp (-l)
  let c : Fin k → Fin b → ℝ := fun i j => if (i, j) ∈ R then 1 else 0
  have hfac (σ : StratifiedMask k b) : Real.exp (-l * (stratifiedResetCount R σ : ℝ)) =
      ∏ i, (1 - q * c i (σ i)) := by
    rw [resetCount_eq_sum_blocks, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    simp only [c]
    split_ifs <;> simp [q]
  simp_rw [hfac]
  rw [stratifiedAverage_prod (fun i j => 1 - q * c i j)]
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hq1 : q ≤ 1 := by have := Real.exp_pos (-l); linarith
  have hc (i : Fin k) (j : Fin b) : 0 ≤ 1 - q * c i j := by
    simp only [c]; split_ifs <;> linarith
  have hfactor (i : Fin k) : (∑ j, (1 - q * c i j)) / b = 1 - q * ((∑ j, c i j) / b) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
    simp
  have hsum : (∑ i, ∑ j, c i j) = (R.card : ℝ) := by
    rw [← Fintype.sum_prod_type (f := fun e : Fin k × Fin b => if e ∈ R then (1 : ℝ) else 0)]
    simp
  calc
    _ ≤ ∏ i, Real.exp (-q * ((∑ j, c i j) / b)) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact div_nonneg (Finset.sum_nonneg fun j _ => hc i j) hbR.le
      · intro i _
        rw [hfactor]
        linarith [Real.add_one_le_exp (-q * ((∑ j, c i j) / b))]
    _ = _ := by
      rw [← Real.exp_sum, ← Finset.mul_sum, ← Finset.sum_div, hsum]

private theorem eight_thirds_le_exp_one : (8 : ℝ) / 3 ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := 1) zero_le_one 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private theorem exp_neg_one_le : Real.exp (-1) ≤ 3 / 8 := by
  have h1 := eight_thirds_le_exp_one
  have h2 : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-1)
  nlinarith

/-- Chernoff lower tail: fewer than half the mean `μ = |R| / b` is selected with probability
at most `exp (-μ / 8)`. -/
theorem stratified_chernoff {k b : ℕ} (hb : 0 < b) (R : Finset (StratifiedSite k b)) :
    stratifiedAverage (fun σ => if (stratifiedResetCount R σ : ℝ) < ((R.card : ℝ) / b) / 2
      then 1 else 0) ≤ Real.exp (-(((R.card : ℝ) / b) / 8)) := by
  set μ := (R.card : ℝ) / b
  have hμ : 0 ≤ μ := by positivity
  have hpt (σ : StratifiedMask k b) :
      (if (stratifiedResetCount R σ : ℝ) < μ / 2 then (1 : ℝ) else 0) ≤
        Real.exp (μ / 2) * Real.exp (-1 * (stratifiedResetCount R σ : ℝ)) := by
    rw [← Real.exp_add]
    split_ifs with h
    · exact Real.one_le_exp (by linarith)
    · exact (Real.exp_pos _).le
  calc
    _ ≤ stratifiedAverage (fun σ =>
          Real.exp (μ / 2) * Real.exp (-1 * (stratifiedResetCount R σ : ℝ))) :=
      stratifiedAverage_mono hpt
    _ ≤ Real.exp (μ / 2) * Real.exp (-(1 - Real.exp (-1)) * μ) := by
      rw [stratifiedAverage_mul]
      exact mul_le_mul_of_nonneg_left (stratified_exp_moment hb R 1)
        (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [exp_neg_one_le]

/-- With distinct starts, the selected sources correspond exactly to the selected starts. -/
private theorem selectedSources_card_eq {P : Finset ℕ} {B : ℕ} (R : Finset Hull) (hB : 0 < B)
    (hinj : ∀ e ∈ R, ∀ f ∈ R, e.start = f.start → e = f) (σ : Mask P B) :
    (selectedSources R hB σ).card = (starts R ∩ selectedCarrier P hB σ).card := by
  classical
  have himg : (selectedSources R hB σ).image Hull.start =
      starts R ∩ selectedCarrier P hB σ := by
    ext i
    simp only [selectedSources, starts, mem_image, mem_filter, mem_inter]
    constructor
    · rintro ⟨e, ⟨he, hσ⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, hσ⟩
    · rintro ⟨⟨e, he, rfl⟩, hσ⟩
      exact ⟨e, ⟨he, hσ⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injOn]
  intro e he f hf h
  exact hinj e (mem_filter.mp he).1 f (mem_filter.mp hf).1 h

/-- The Chernoff tail for physical source hulls with distinct public starts selected by a
fresh mask. -/
theorem selectedSources_chernoff {P : Finset ℕ} {B : ℕ} (R : Finset Hull) (hB : 0 < B)
    (hRP : ∀ e ∈ R, e.start ∈ P)
    (hinj : ∀ e ∈ R, ∀ f ∈ R, e.start = f.start → e = f) :
    stratifiedAverage (fun σ : Mask P B =>
      if ((selectedSources R hB σ).card : ℝ) < ((R.card : ℝ) / B) / 2 then 1 else 0) ≤
        Real.exp (-(((R.card : ℝ) / B) / 8)) := by
  classical
  have hsub : starts R ⊆ P := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    exact hRP e he
  have h := stratified_chernoff hB (markedSites P hB (starts R))
  rw [markedSites_card hB hsub, starts_card hinj] at h
  simp_rw [selectedSources_card_eq R hB hinj, selected_card_eq_resetCount hB hsub]
  exact h

/-- A fresh mask selects some source with probability at most `s / B`. -/
theorem selectedSources_positive_probability {P : Finset ℕ} {B : ℕ} (R : Finset Hull)
    (hB : 0 < B) (hRP : ∀ e ∈ R, e.start ∈ P) :
    stratifiedAverage (fun σ : Mask P B =>
      if 0 < (selectedSources R hB σ).card then 1 else 0) ≤ (R.card : ℝ) / B := by
  have hpt (σ : Mask P B) : (if 0 < (selectedSources R hB σ).card then (1 : ℝ) else 0) ≤
      sourceWeight (selectedSources R hB σ) (fun _ => 1) := by
    simp only [sourceWeight, sum_const, nsmul_eq_mul, mul_one]
    split_ifs with h
    · exact_mod_cast h
    · positivity
  calc
    _ ≤ _ := stratifiedAverage_mono hpt
    _ = _ := by
      rw [selected_sourceWeight_average R hB _ hRP]
      simp [sourceWeight]

/-- Split a mask average at the concentration event: masks with fewer than half the mean are
charged the cap `M`, the others the bound `G`. -/
theorem average_le_of_concentrated {P : Finset ℕ} {B : ℕ} (R : Finset Hull) (hB : 0 < B)
    (hRP : ∀ e ∈ R, e.start ∈ P)
    (hinj : ∀ e ∈ R, ∀ f ∈ R, e.start = f.start → e = f)
    (f : Mask P B → ℝ) {M G : ℝ} (hM0 : 0 ≤ M) (hG0 : 0 ≤ G)
    (hM : ∀ σ, f σ ≤ M)
    (hG : ∀ σ, ((R.card : ℝ) / B) / 2 ≤ ((selectedSources R hB σ).card : ℝ) → f σ ≤ G) :
    stratifiedAverage f ≤ M * Real.exp (-(((R.card : ℝ) / B) / 8)) + G := by
  have hpt (σ : Mask P B) : f σ ≤ M * (if ((selectedSources R hB σ).card : ℝ) <
      ((R.card : ℝ) / B) / 2 then 1 else 0) + G := by
    split_ifs with h
    · linarith [hM σ]
    · rw [mul_zero, zero_add]
      exact hG σ (not_lt.mp h)
  calc
    _ ≤ _ := stratifiedAverage_mono hpt
    _ = M * stratifiedAverage (fun σ : Mask P B => if ((selectedSources R hB σ).card : ℝ) <
          ((R.card : ℝ) / B) / 2 then 1 else 0) + G := by
      rw [stratifiedAverage_add, stratifiedAverage_mul, stratifiedAverage_const hB]
    _ ≤ _ := by
      gcongr
      exact selectedSources_chernoff R hB hRP hinj

/-- `eq:premature`: if the NO probability after mask `σ` is at most one, and at most
`2 ^ a η / (u + 1) ^ a` whenever the selected count `u` is positive, then the NO probability
of the fresh-mask stage is at most `exp (-μ / 8) + 4 ^ a η / μ ^ a`, `μ = s / B`. -/
theorem premature_no_le {P : Finset ℕ} {B : ℕ} (R : Finset Hull) (hB : 0 < B)
    (hRP : ∀ e ∈ R, e.start ∈ P)
    (hinj : ∀ e ∈ R, ∀ f ∈ R, e.start = f.start → e = f) (hR : 0 < R.card)
    (no : Mask P B → ℝ) {η : ℝ} (hη : 0 ≤ η) (a : ℕ) (hno : ∀ σ, no σ ≤ 1)
    (hpos : ∀ σ, 1 ≤ (selectedSources R hB σ).card →
      no σ ≤ 2 ^ a * η / (((selectedSources R hB σ).card : ℝ) + 1) ^ a) :
    stratifiedAverage no ≤
      Real.exp (-(((R.card : ℝ) / B) / 8)) + 4 ^ a * η / ((R.card : ℝ) / B) ^ a := by
  have hμ : 0 < (R.card : ℝ) / B := by
    have : (0 : ℝ) < R.card := by exact_mod_cast hR
    have : (0 : ℝ) < B := by exact_mod_cast hB
    positivity
  have hG : ∀ σ, ((R.card : ℝ) / B) / 2 ≤ ((selectedSources R hB σ).card : ℝ) →
      no σ ≤ 4 ^ a * η / ((R.card : ℝ) / B) ^ a := by
    intro σ hσ
    set μ := (R.card : ℝ) / B
    set u := (selectedSources R hB σ).card
    have hu : 1 ≤ u := by
      have : (0 : ℝ) < u := by linarith
      exact_mod_cast this
    refine (hpos σ hu).trans ?_
    have h1 : μ / 2 ≤ (u : ℝ) + 1 := by linarith
    have h2 : (μ / 2) ^ a ≤ ((u : ℝ) + 1) ^ a := pow_le_pow_left₀ (by positivity) h1 a
    calc
      2 ^ a * η / ((u : ℝ) + 1) ^ a ≤ 2 ^ a * η / (μ / 2) ^ a :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h2
      _ = 4 ^ a * η / μ ^ a := by
        rw [div_pow, div_div_eq_mul_div, show (4 : ℝ) ^ a = 2 ^ a * 2 ^ a by
          rw [← mul_pow]; norm_num]
        ring
  simpa only [one_mul] using
    average_le_of_concentrated R hB hRP hinj no zero_le_one (by positivity) hno hG

end MonoidProduct.Jones.MaskChernoff
