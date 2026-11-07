import MonoidProduct.Dyck.M2.EligibleThresholdDetectorMixture
import MonoidProduct.Dyck.M2.EligibleThresholdDetectorConcrete
import MonoidProduct.Dyck.M2.StratifiedPhysicalResets
import MonoidProduct.Dyck.M2.StratifiedDensity

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual stratified physical detector systems and unconditional probability tails -/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- One absolute coefficient gives genuine finite detector circuits for every
stratified mask of every padded physical word. -/
theorem exists_stratifiedEligibleSystems :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ k b : ℕ, 0 < k → 0 < b → ∀ W e a : ℕ,
      Nonempty (∀ σ : StratifiedMask k b,
        EligibleDyadicSystem (k * b) b (hostWindow (k * b)) (stratifiedPhysicalMask σ) K W e a) := by
  obtain ⟨K, hK, hsys⟩ := exists_concreteEligibleDyadicSystems
  refine ⟨K, hK, ?_⟩
  intro k b hk hb W e a
  classical
  have h (σ : StratifiedMask k b) := hsys (k * b) b (hostWindow (k * b))
    (stratifiedPhysicalMask σ) le_rfl (stratifiedPhysicalMask_density hb σ)
    (by simpa only [stratifiedPhysicalMask_size] using hk) W e a
  exact ⟨fun σ => (h σ).some⟩

/-- The actual fresh-mask procedure's NO probability is bounded by the
physical Chebyshev tail plus one useful dyadic circuit's error. -/
theorem stratifiedPhysicalDetector_no {k b : ℕ} {K : ℝ} {W e a : ℕ}
    (hb : 0 < b)
    (D : ∀ σ : StratifiedMask k b,
      EligibleDyadicSystem (k * b) b (hostWindow (k * b)) (stratifiedPhysicalMask σ) K W e a)
    (x : M2Word (k * b)) (hm : 0 < resetCount x)
    (j : ℕ) (hj : j < eligibleThresholdDepth k)
    (ht : ((2 ^ j : ℕ) : ℝ) ≤ ((resetCount x : ℝ) / b) / 2) :
    (stratifiedPreparationMixture hb (fun σ => (D σ).preparation)).prob x none ≤
      4 / ((resetCount x : ℝ) / b) + eligibleTargetError e a (2 ^ j) := by
  rw [stratifiedPreparationMixture_prob]
  have h := stratifiedDyadicSystems_average_no hb stratifiedPhysicalMask D x
    (physicalResetSites x) (by simpa only [physicalResetSites_card] using hm)
    (fun σ => stratifiedResetCount_physical x σ) j
    (fun σ => by simpa only [stratifiedPhysicalMask_size] using hj)
    (by simpa only [physicalResetSites_card] using ht)
  simpa only [physicalResetSites_card] using h

/-- If the full word has no reset, every physical mask also has no eligible reset. -/
theorem stratifiedPhysicalReset_zero {k b : ℕ} (x : M2Word (k * b))
    (hm : resetCount x = 0) (σ : StratifiedMask k b) :
    localResetCount x (hostWindow (k * b)) (stratifiedPhysicalMask σ) = 0 := by
  unfold localResetCount
  rw [← stratifiedResetCount_physical]
  have he : physicalResetSites x = ∅ := Finset.card_eq_zero.mp
    ((physicalResetSites_card x).trans hm)
  simp [stratifiedResetCount, he]

/-- An unconditional negative bound uses the proved outgoing-volume mean,
not a conditional expectation after learning which masks contain resets. -/
theorem stratifiedPhysicalDetector_negative {k b : ℕ} {K : ℝ} {W e a : ℕ}
    (hb : 0 < b) (hW : 0 < W) (ha : 0 < a)
    (D : ∀ σ : StratifiedMask k b,
      EligibleDyadicSystem (k * b) b (hostWindow (k * b)) (stratifiedPhysicalMask σ) K W e a)
    (x : M2Word (k * b)) (hm : resetCount x = 0) :
    (stratifiedPreparationMixture hb (fun σ => (D σ).preparation)).prob x (some ()) ≤
      (k : ℝ) / W + 2 * (1 / 2 : ℝ) ^ e := by
  rw [stratifiedPreparationMixture_prob]
  have hWreal : (0 : ℝ) < W := by exact_mod_cast hW
  have hp := stratifiedAverage_mono (fun σ : StratifiedMask k b => show
      (D σ).preparation.prob x (some ()) ≤
        (1 / (W : ℝ)) * (localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) : ℝ) +
          2 * (1 / 2 : ℝ) ^ e from by
    by_cases hv : localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) ≤ W
    · have h := (D σ).negative_error ha x (stratifiedPhysicalReset_zero x hm σ) hv
      have hn : 0 ≤ (1 / (W : ℝ)) *
          (localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) : ℝ) := by positivity
      linarith
    · have hc : (W : ℝ) ≤ localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) := by
        exact_mod_cast (le_of_lt (Nat.lt_of_not_ge hv))
      have hd : (1 : ℝ) ≤ (1 / (W : ℝ)) *
          (localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) : ℝ) := by
        have := (one_le_div hWreal).mpr hc
        simpa only [one_div_mul_eq_div] using this
      have he : 0 ≤ 2 * (1 / 2 : ℝ) ^ e := by positivity
      linarith [(D σ).preparation.prob_le_one x (some ())])
  rw [stratifiedAverage_add, stratifiedAverage_mul, stratifiedAverage_const hb] at hp
  have hv := mul_le_mul_of_nonneg_left (stratifiedPhysicalVolume_average hb x)
    (show 0 ≤ 1 / (W : ℝ) by positivity)
  change (1 / (W : ℝ)) * stratifiedAverage
    (fun σ : StratifiedMask k b =>
      (localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) : ℝ)) ≤ _ at hv
  calc
    _ ≤ (1 / (W : ℝ)) * stratifiedAverage
        (fun σ : StratifiedMask k b =>
          (localVolume x (hostWindow (k * b)) (stratifiedPhysicalMask σ) : ℝ)) +
            2 * (1 / 2 : ℝ) ^ e := hp
    _ ≤ (1 / (W : ℝ)) * k + 2 * (1 / 2 : ℝ) ^ e := add_le_add hv le_rfl
    _ = _ := by ring

end MonoidProduct.M2
