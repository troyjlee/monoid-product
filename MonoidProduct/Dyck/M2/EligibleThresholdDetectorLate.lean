import MonoidProduct.Dyck.M2.EligibleThresholdDetectorPhysicalCost

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Late-stage stopping without conditioning on a successful mask -/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- On any fixed physical input, a fresh mask's YES probability is at most
its expected reset count plus the volume-tail and negative-detector errors.
This is the conditional bound used after any earlier estimation history. -/
theorem stratifiedPhysicalDetector_yes {k b : ℕ} {K : ℝ} {W e a : ℕ}
    (hb : 0 < b) (hW : 0 < W) (ha : 0 < a)
    (D : ∀ σ : StratifiedMask k b,
      EligibleDyadicSystem (k * b) b (hostWindow (k * b))
        (stratifiedPhysicalMask σ) K W e a)
    (x : M2Word (k * b)) :
    (stratifiedPreparationMixture hb (fun σ => (D σ).preparation)).prob x (some ()) ≤
      (resetCount x : ℝ) / b + (k : ℝ) / W + 2 * (1 / 2 : ℝ) ^ e := by
  rw [stratifiedPreparationMixture_prob]
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hp := stratifiedAverage_mono (fun σ : StratifiedMask k b => show
      (D σ).preparation.prob x (some ()) ≤
        (localResetCount x (hostWindow (k * b)) (stratifiedPhysicalMask σ) : ℝ) +
        (1 / (W : ℝ)) *
          (localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) : ℝ) +
        2 * (1 / 2 : ℝ) ^ e from by
    have hvn : 0 ≤ (1 / (W : ℝ)) *
        (localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) : ℝ) := by positivity
    have hen : 0 ≤ 2 * (1 / 2 : ℝ) ^ e := by positivity
    by_cases hr : localResetCount x (hostWindow (k * b)) (stratifiedPhysicalMask σ) = 0
    · by_cases hv : localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) ≤ W
      · have h := (D σ).negative_error ha x hr hv
        simp only [hr, Nat.cast_zero, zero_add]
        linarith
      · have hc : (W : ℝ) ≤
            localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) := by
          exact_mod_cast (le_of_lt (Nat.lt_of_not_ge hv))
        have hd : (1 : ℝ) ≤ (1 / (W : ℝ)) *
            (localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) : ℝ) := by
          simpa only [one_div_mul_eq_div] using (one_le_div hWr).mpr hc
        have hn : (0 : ℝ) ≤
            localResetCount x (hostWindow (k * b)) (stratifiedPhysicalMask σ) := by positivity
        linarith [(D σ).preparation.prob_le_one x (some ())]
    · have hc : (1 : ℝ) ≤
          localResetCount x (hostWindow (k * b)) (stratifiedPhysicalMask σ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hr)
      linarith [(D σ).preparation.prob_le_one x (some ())])
  rw [stratifiedAverage_add, stratifiedAverage_add, stratifiedAverage_mul,
    stratifiedAverage_const hb] at hp
  have hv := mul_le_mul_of_nonneg_left (stratifiedPhysicalVolume_average hb x)
    (show 0 ≤ 1 / (W : ℝ) by positivity)
  have hr := stratifiedPhysicalResetCount_average hb x
  change stratifiedAverage (fun σ : StratifiedMask k b =>
    (localResetCount x (hostWindow (k * b)) (stratifiedPhysicalMask σ) : ℝ)) = _ at hr
  rw [hr] at hp
  change (1 / (W : ℝ)) * stratifiedAverage (fun σ : StratifiedMask k b =>
    (localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) : ℝ)) ≤ _ at hv
  calc
    _ ≤ (resetCount x : ℝ) / b + (1 / (W : ℝ)) *
        stratifiedAverage (fun σ : StratifiedMask k b =>
          (localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) : ℝ)) +
        2 * (1 / 2 : ℝ) ^ e := hp
    _ ≤ (resetCount x : ℝ) / b + (1 / (W : ℝ)) * k +
        2 * (1 / 2 : ℝ) ^ e := by linarith
    _ = _ := by ring

/-- The fresh-mask preparation has the same public cap as its constituent circuits. -/
theorem stratifiedPhysicalDetector_cost_cap {k b : ℕ} {K : ℝ} {W e a : ℕ}
    (hk : 0 < k) (hb : 0 < b) (hK : 1 ≤ K)
    (D : ∀ σ : StratifiedMask k b,
      EligibleDyadicSystem (k * b) b (hostWindow (k * b))
        (stratifiedPhysicalMask σ) K W e a) (x : M2Word (k * b)) :
    (stratifiedPreparationMixture hb (fun σ => (D σ).preparation)).cost x ≤
      eligibleScheduleConstant K b k W e a / (1 - thresholdRatio) ^ 2 := by
  rw [stratifiedPreparationMixture_cost]
  calc
    _ ≤ stratifiedAverage (fun _ : StratifiedMask k b =>
        eligibleScheduleConstant K b k W e a / (1 - thresholdRatio) ^ 2) := by
      apply stratifiedAverage_mono
      intro σ
      simpa only [stratifiedPhysicalMask_size] using
        (D σ).preparation_cost_cap hK hb
          (by simpa only [stratifiedPhysicalMask_size] using hk) x
    _ = _ := stratifiedAverage_const hb _

end MonoidProduct.M2
