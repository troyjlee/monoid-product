import MonoidProduct.Dyck.FixedHeight.EligibleOneAugmentedFunding
import MonoidProduct.Dyck.FixedHeight.EligibleOneVolumeMixtureCharge
import MonoidProduct.Dyck.FixedHeight.EligibleOneDenseFallbackWeighted

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Full all-input charge of the single sparse-dense physical sampler -/
namespace MonoidProduct.FixedHeight.EligibleOneIsolation
open CarrierBase MonoidProduct.M2 CarrierDetectorStage
open MonoidProduct.Infix.CappedQueryStopped

/-- Explicit input-independent coefficient for the full raw preparation. -/
noncomputable def augmentedChargeConstant (z a : ℕ) (K : ℝ) : ℝ :=
  30 * samplerLogCoefficient 64 1024 z a K

/-- The full raw coefficient is nonnegative. -/
theorem augmentedChargeConstant_nonneg (z a : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ augmentedChargeConstant z a K :=
  mul_nonneg (by norm_num) (samplerLogCoefficient_nonneg _ _ _ _ hK)

/-- The actual combined preparation, including all invalid outputs and the
original EMPTY verifier, has the claimed all-input raw charge. -/
theorem augmentedSampler_charge_positive {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (hden : CarrierDensity p.b p.J p.S)
    (hC : p.C = 64) (z : ℕ) (ha : 0 < p.a)
    (he : p.e = Nat.log 2 p.b + z) {K : ℝ} (hK : 0 ≤ K) (x : M2Word n)
    (hs : 0 < CarrierBase.localResetCount x p.J p.S) :
    preparationCharge (augmentedSampler p hJ 1024) x (finalValidityCost K p.b p.J p.S x) ≤
      augmentedChargeConstant z p.a K * levelTwoLog p.b *
        (p.b : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt p.k *
          countEnvelope (1 / 8) (liftCount 1 p.J p.S x) := by
  let A := samplerLogCoefficient 64 1024 z p.a K
  let H := countEnvelope (1 / 8) (CarrierBase.localResetCount x p.J p.S)
  let R := (p.b : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt p.k * H
  let L := (Nat.log 2 p.b : ℝ) + 1
  have hA : 0 ≤ A := samplerLogCoefficient_nonneg _ _ _ _ hK
  have hL : 1 ≤ L := by dsimp [L]; have := Nat.cast_nonneg (α := ℝ) (Nat.log 2 p.b); linarith
  have hH : 0 ≤ H := (countEnvelope_pos _ _).le
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hp := denseProbability_bounds (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (show (1 : ℝ) ≤ p.b by exact_mod_cast p.density.1)
  have hsp := volumeSampler_charge_positive p hJ hden 1024 z (by norm_num) ha he hK x hs
  rw [hC] at hsp
  have hd := EligibleOneDenseFallback.sampler_weighted_charge_positive p hJ z ha he hK x hs
  have hd' : denseProbability (1 / 4) p.b *
      preparationCharge (EligibleOneDenseFallback.sampler p.J p.S p.hi_le hJ p.e p.a) x
        (finalValidityCost K p.b p.J p.S x) ≤ 12 * A * L ^ 2 * R := by
    apply hd.trans
    have hh := mul_le_mul_of_nonneg_right (show L ≤ L ^ 2 by nlinarith)
      (show 0 ≤ 12 * A * R by positivity)
    convert hh using 1 <;> dsimp [L, A, R, H] <;> ring
  have hsp' : preparationCharge (volumeSampler p hJ 1024) x
      (finalValidityCost K p.b p.J p.S x) ≤ 18 * A * L ^ 2 * R := by
    convert hsp using 1 <;> dsimp [L, A, R, H] <;> ring
  have h := denseAugmented_charge_le (denseProbability (1 / 4) p.b) hp.1.le
    (by linarith [hp.2]) (volumeSampler p hJ 1024)
    (EligibleOneDenseFallback.sampler p.J p.S p.hi_le hJ p.e p.a) x
    (finalValidityCost K p.b p.J p.S x) (by positivity : 0 ≤ 18 * A * L ^ 2 * R) hsp' hd'
  change preparationCharge (augmentedSampler p hJ 1024) x _ ≤ _ at h
  convert h using 1 <;>
    simp only [augmentedChargeConstant, levelTwoLog, L, A, R, H, liftCount, eventCount_one] <;> ring

/-- The positive-source funding inequality now has no raw-cost hypothesis:
all probability, physical query, and total verification estimates are proved. -/
theorem augmentedSampler_funded_positive {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (hden : CarrierDensity p.b p.J p.S)
    (hC : p.C = 64) (z : ℕ) (hz : 8 ≤ z) (ha : 0 < p.a)
    (he : p.e = Nat.log 2 p.b + z) {K : ℝ} (hK : 0 ≤ K)
    (M : ℕ) (hM : 4 ≤ M) (x : M2Word n)
    (hs : 0 < CarrierBase.localResetCount x p.J p.S) :
    preparationCharge (augmentedSampler p hJ 1024) x (finalValidityCost K p.b p.J p.S x) ≤
      prepEventMass (augmentedSampler p hJ 1024) x
        (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o) *
      levelTwoFundingConstant (augmentedChargeConstant z p.a K) *
        levelTwoScale p.b p.J p.S x * countEnvelope (1 / 8) (liftCount 1 p.J p.S x) := by
  apply augmentedSampler_funding_positive p hJ hden (by norm_num) ha (by omega)
    (by omega) M hM x hs _ (augmentedChargeConstant_nonneg z p.a hK)
  exact augmentedSampler_charge_positive p hJ hden hC z ha he hK x hs

end MonoidProduct.FixedHeight.EligibleOneIsolation
