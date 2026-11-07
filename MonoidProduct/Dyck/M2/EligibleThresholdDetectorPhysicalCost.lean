import MonoidProduct.Dyck.M2.EligibleThresholdDetectorPhysical

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Unconditional expected physical-query cost of fresh-mask eligible detection -/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- The stopped preparation pays at most the actual native public cap on every input. -/
theorem EligibleDyadicSystem.preparation_cost_cap {n b : ℕ} {J : Window} {S : Finset ℕ}
    {K : ℝ} {W e a : ℕ} (D : EligibleDyadicSystem n b J S K W e a)
    (hK : 1 ≤ K) (hb : 1 ≤ b) (hk : 0 < eligibleSize J S) (x : M2Word n) :
    D.preparation.cost x ≤ eligibleScheduleConstant K b (eligibleSize J S) W e a /
      (1 - thresholdRatio) ^ 2 := by
  have hc := eligibleThresholdPreparation_cost_cap D.circuit
    (eligibleThresholdDepth (eligibleSize J S)) x
  have hn := D.native_cap hK hb hk
  rw [EligibleDyadicSystem.native, eligibleThresholdCircuit_cap, Nat.cast_sum] at hn
  exact hc.trans hn

/-- Actual expected query cost over the fresh mask law. Bad lower-tail masks
pay the full finite cap; all other masks pay the useful threshold's smaller
bound. No volume promise is needed on this positive physical word. -/
theorem stratifiedPhysicalDetector_cost {k b : ℕ} {K : ℝ} {W e a : ℕ}
    (hk : 0 < k) (hb : 0 < b) (hK : 1 ≤ K)
    (D : ∀ σ : StratifiedMask k b,
      EligibleDyadicSystem (k * b) b (hostWindow (k * b)) (stratifiedPhysicalMask σ) K W e a)
    (x : M2Word (k * b)) (hm : 0 < resetCount x)
    (j : ℕ) (hj : j < eligibleThresholdDepth k)
    (ht : ((2 ^ j : ℕ) : ℝ) ≤ ((resetCount x : ℝ) / b) / 2) :
    (stratifiedPreparationMixture hb (fun σ => (D σ).preparation)).cost x ≤
      eligibleScheduleConstant K b k W e a *
        (4 / ((resetCount x : ℝ) / b) + ((j : ℝ) + 1) * thresholdRatio ^ j +
          eligibleTargetError e a (2 ^ j)) / (1 - thresholdRatio) ^ 2 := by
  rw [stratifiedPreparationMixture_cost]
  let C : ℝ := eligibleScheduleConstant K b k W e a / (1 - thresholdRatio) ^ 2
  let G : ℝ := eligibleScheduleConstant K b k W e a *
    (((j : ℝ) + 1) * thresholdRatio ^ j + eligibleTargetError e a (2 ^ j)) /
      (1 - thresholdRatio) ^ 2
  have hC : 0 ≤ C := by
    unfold C eligibleScheduleConstant eligibleDetectorScale
    positivity
  have hG : 0 ≤ G := by
    unfold G eligibleScheduleConstant eligibleDetectorScale eligibleTargetError
    have := thresholdRatio_mem.1
    positivity
  have hcap (σ : StratifiedMask k b) : (D σ).preparation.cost x ≤ C := by
    have h := (D σ).preparation_cost_cap hK hb
      (by simpa only [stratifiedPhysicalMask_size] using hk) x
    simpa only [stratifiedPhysicalMask_size] using h
  have hgood (σ : StratifiedMask k b)
      (hr : 2 ^ j ≤ stratifiedResetCount (physicalResetSites x) σ) :
      (D σ).preparation.cost x ≤ G := by
    have h := (D σ).positive_cost hK hb
      (by simpa only [stratifiedPhysicalMask_size] using hk) j
      (by simpa only [stratifiedPhysicalMask_size] using hj) x
      (by simpa only [stratifiedResetCount_physical] using hr)
    simpa only [stratifiedPhysicalMask_size] using h
  have h := stratifiedPreparation_average_cost hb (physicalResetSites x)
    (by simpa only [physicalResetSites_card] using hm) (fun σ => (D σ).preparation)
    x (2 ^ j) C G hC hG (by simpa only [physicalResetSites_card] using ht) hcap hgood
  rw [physicalResetSites_card] at h
  convert h using 1
  unfold C G
  ring

end MonoidProduct.M2
