import MonoidProduct.Dyck.FixedHeight.EligibleOneVolumeMixture
import MonoidProduct.Dyck.FixedHeight.DyadicVolumeCharge
import MonoidProduct.Dyck.FixedHeight.EligibleOneSamplerChargeProfiles

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Unconditional raw charge of the actual public-volume sampler

The bound applies on every positive-source input. Its only density dependence
is the explicit public fourth power and two public logarithmic factors.
-/
namespace MonoidProduct.FixedHeight.EligibleOneIsolation
open CarrierBase MonoidProduct.M2 CarrierDetectorStage
open MonoidProduct.Infix.CappedQueryStopped

/-- Every off-promise volume branch still satisfies the same all-input cost bound. -/
theorem volumeSampler_charge_positive {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (hden : CarrierDensity p.b p.J p.S)
    (D z : ℕ) (hD : 0 < D) (ha : 0 < p.a)
    (he : p.e = Nat.log 2 p.b + z) {K : ℝ} (hK : 0 ≤ K) (x : M2Word n)
    (hs : 0 < CarrierBase.localResetCount x p.J p.S) :
    preparationCharge (volumeSampler p hJ D) x (finalValidityCost K p.b p.J p.S x) ≤
      18 * samplerLogCoefficient p.C D z p.a K * ((Nat.log 2 p.b : ℝ) + 1) ^ 2 *
        (p.b : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt p.k *
          countEnvelope (1 / 8) (CarrierBase.localResetCount x p.J p.S) := by
  let A := samplerLogCoefficient p.C D z p.a K * ((Nat.log 2 p.b : ℝ) + 1)
  let H := countEnvelope (1 / 8) (CarrierBase.localResetCount x p.J p.S)
  have hA : 0 ≤ A := mul_nonneg (samplerLogCoefficient_nonneg _ _ _ _ hK) (by positivity)
  have hH : 0 ≤ H := (countEnvelope_pos _ _).le
  have hbase : 0 ≤ 2 * A * (p.b : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt p.k * H := by positivity
  have hc (j : Fin (volumeBudgetDepth p.b + 1)) :
      preparationCharge (sampler (volumeParameters p j.val) hJ D) x
        (finalValidityCost K p.b p.J p.S x) ≤
        (2 * A * (p.b : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt p.k * H) /
          volumeBudgetRatio ^ j.val := by
    have h := sampler_charge_positive_log (volumeParameters p j.val) hJ hden
      D z hD ha he hK x hs
    have hv := volumeScale_dyadic_le p.b p.k j.val
    change _ ≤ A * volumeScale p.b p.k (2 ^ j.val * p.k) * H at h
    apply h.trans
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hA) hH
    convert hh using 1 <;> ring
  have hmix := volumeMixture_charge_le volumeBudgetRatio_mem.1 hbase
    (volumeBudgetDepth p.b) (fun j => sampler (volumeParameters p j.val) hJ D) x
    (finalValidityCost K p.b p.J p.S x) hc
  have hN : ((volumeBudgetDepth p.b + 1 : ℕ) : ℝ) ≤
      9 * ((Nat.log 2 p.b : ℝ) + 1) := by
    exact_mod_cast volumeBudgetDepth_log (show 0 < p.b by have := p.density.1; omega)
  apply hmix.trans
  have hh := mul_le_mul_of_nonneg_right hN hbase
  convert hh using 1 <;> dsimp [A, H] <;> ring

end MonoidProduct.FixedHeight.EligibleOneIsolation
