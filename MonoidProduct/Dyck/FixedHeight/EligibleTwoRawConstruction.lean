import MonoidProduct.Dyck.FixedHeight.EligibleTwoRawParameters
import MonoidProduct.Dyck.FixedHeight.EligibleLiftEmptyCarrier
import MonoidProduct.Dyck.FixedHeight.EligibleOneAugmentedZeroFunding

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Unconditional actual raw physical data for the eligible-level-two recursion

Every nonempty carrier uses one actual public sparse/dense preparation and the
same total original-input validity factors. Empty carriers are resolved before
scaling. No local algorithm, cost, success, or dual premise remains.
-/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2 CarrierDetectorStage EligibleOneIsolation
open Matrix QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- The actual augmented sampler has positive valid mass on every input.
This uses the same dense branch for both zero and positive source counts. -/
theorem augmentedSampler_valid_pos {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) (ha : 0 < p.a) (he : 8 ≤ p.e) (x : M2Word n) :
    0 < prepEventMass (augmentedSampler p hJ D) x (fun o => o.Valid 1 p.J p.S x) := by
  let E := fun o : EligibleLiftOutput n =>
    o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 4 p.J p.S x o
  have hp := denseProbability_bounds (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (show (1 : ℝ) ≤ p.b by exact_mod_cast p.density.1)
  have hd := EligibleOneDenseFallback.sampler_progress_probability_all p.J p.S p.hi_le hJ
    p.e p.a 4 he ha (by norm_num) x
  have hh := denseAugmented_dense_good (denseProbability (1 / 4) p.b) hp.1.le
    (by linarith [hp.2]) (volumeSampler p hJ D)
    (EligibleOneDenseFallback.sampler p.J p.S p.hi_le hJ p.e p.a) x E
  have hmul := mul_le_mul_of_nonneg_left hd hp.1.le
  have hpos : 0 < prepEventMass (augmentedSampler p hJ D) x E :=
    lt_of_lt_of_le (mul_pos hp.1 (by norm_num : (0 : ℝ) < 1 / 10000000))
      (hmul.trans hh)
  exact hpos.trans_le (prepEventMass_mono _ _ (fun _ h => h.1))

/-- One uniform numerical budget admits actual raw data on every finite
physical host and arbitrary eligible subset of a regular public carrier. -/
theorem exists_eligibleTwoRawData : ∃ C : ℝ, ∃ hC : 0 ≤ C,
    ∀ (n b : ℕ) (J : Window) (S : PublicMask), J.hi ≤ n → CarrierDensity b J S →
      Nonempty (EligibleLiftRawData n 1 J S (eligibleTwoBudget b C hC)) := by
  obtain ⟨K, hK, hvalid⟩ := exists_finalValidityGrams
  have hK0 : 0 ≤ K := by linarith
  let CP := levelTwoFundingConstant (augmentedChargeConstant 20 2 K)
  let CZ := augmentedZeroFundingConstant 20 2 K
  let C := max CP CZ
  have hCP : 0 ≤ CP := levelTwoFundingConstant_nonneg (augmentedChargeConstant_nonneg _ _ hK0)
  have hCZ : 0 ≤ CZ := augmentedZeroFundingConstant_nonneg _ _ hK0
  have hC : 0 ≤ C := hCP.trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro n b J S hhi hD
  let Q := eligibleTwoBudget b C hC
  by_cases hk : carrierSize J S = 0
  · exact ⟨EligibleLiftRawData.emptyCarrier Q hk⟩
  have hk' : 0 < carrierSize J S := Nat.pos_of_ne_zero hk
  have hJ := window_ordered_of_carrier_pos hk'
  let p := eligibleTwoRawParameters b J S hhi hD
  let P := augmentedSampler p hJ 1024
  obtain ⟨V, hV, hVR, hVC⟩ := hvalid n b J S hhi hD.lower
  refine ⟨EligibleLiftRawData.ofPreparation Q P V hV hVR
    (fun o x => finalValidityCost K b J S x o) hVC ?_ ?_⟩
  · intro x
    exact augmentedSampler_valid_pos p hJ 1024 (by norm_num [p, eligibleTwoRawParameters])
      (by dsimp [p, eligibleTwoRawParameters]; omega) x
  · intro x
    let g := prepEventMass P x
      (fun o => o.Valid 1 J S x ∧ EligibleLiftProgress 1 Q.M J S x o)
    let H := countEnvelope Q.ε (liftCount 1 J S x)
    have hg : 0 ≤ g := (prepEventMass_bounds _ _ _).1
    have hH : 0 ≤ H := (countEnvelope_pos _ _).le
    have hscale := Q.scale_nonneg 1 J S x
    have hscaleEq : Q.scale 1 J S x = levelTwoScale b J S x := rfl
    have hbudget (c : ℝ) (hc : c ≤ C) :
        g * c * levelTwoScale b J S x * H ≤ g * C * Q.scale 1 J S x * H := by
      rw [← hscaleEq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hg) hscale) hH
    change preparationCharge P x (fun o => finalValidityCost K b J S x o) ≤
      g * C * Q.scale 1 J S x * H
    by_cases hs : CarrierBase.localResetCount x J S = 0
    · have hf := augmentedSampler_funded_zero p hJ hD rfl 20 (by norm_num)
        (by norm_num [p, eligibleTwoRawParameters]) rfl hk' hK0 4 x hs
      apply hf.trans
      exact hbudget CZ (le_max_right _ _)
    · have hf := augmentedSampler_funded_positive p hJ hD rfl 20 (by norm_num)
        (by norm_num [p, eligibleTwoRawParameters]) rfl hK0 4 (by norm_num) x
        (Nat.pos_of_ne_zero hs)
      apply hf.trans
      exact hbudget CP (le_max_left _ _)

end MonoidProduct.FixedHeight
