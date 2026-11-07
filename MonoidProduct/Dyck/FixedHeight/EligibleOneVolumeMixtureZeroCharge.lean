import MonoidProduct.Dyck.FixedHeight.EligibleOneVolumeMixtureZero

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # All-path nonempty work and same-mass EMPTY load of the zero-source volume sampler -/
namespace MonoidProduct.FixedHeight.EligibleOneIsolation
open CarrierBase MonoidProduct.M2 CarrierDetectorStage
open MonoidProduct.Infix.CappedQueryStopped

/-- Every branch's query and nonempty-verification work has its unconditional
root-volume cap on source-zero inputs, before adding the exact EMPTY load. -/
theorem sampler_zero_work_log {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (hden : CarrierDensity p.b p.J p.S) (D z : ℕ) (hD : 0 < D) (ha : 0 < p.a)
    (he : p.e = Nat.log 2 p.b + z) (hk : 0 < p.k) (x : M2Word n)
    (hs : CarrierBase.localResetCount x p.J p.S = 0) :
    preparationCharge (sampler p hJ D) x (finalValidityCost 0 p.b p.J p.S x) ≤
      samplerLogCoefficient p.C D z p.a 0 * ((Nat.log 2 p.b : ℝ)+1) *
        volumeScale p.b p.k p.W := by
  have h := sampler_charge_separated p hJ hden D hD hk ha 0 x
  simp only [hs,rootEnvelope,Nat.cast_zero,zero_add,Real.one_rpow,mul_one,
    emptyOneValidityCost_zero,mul_zero,add_zero] at h
  have hc := samplerCoefficient_log p.C D p.b z p.a (K := 0) (by norm_num)
  simp only [emptyErrorCoefficient,mul_zero,add_zero] at hc
  rw [← he] at hc
  exact h.trans (mul_le_mul_of_nonneg_right hc (volumeScale_nonneg _ _ _))

/-- The entire public volume mixture has no extra density power in its nonempty
work; every erroneous off-promise branch is charged before averaging. -/
theorem volumeSampler_zero_work {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (hden : CarrierDensity p.b p.J p.S) (D z : ℕ) (hD : 0 < D) (ha : 0 < p.a)
    (he : p.e = Nat.log 2 p.b + z) (hk : 0 < p.k) (x : M2Word n)
    (hs : CarrierBase.localResetCount x p.J p.S = 0) :
    preparationCharge (volumeSampler p hJ D) x (finalValidityCost 0 p.b p.J p.S x) ≤
      18 * samplerLogCoefficient p.C D z p.a 0 * ((Nat.log 2 p.b : ℝ)+1)^2 *
        (p.b : ℝ)^(1/4 : ℝ) * Real.sqrt p.k := by
  let A := samplerLogCoefficient p.C D z p.a 0 * ((Nat.log 2 p.b : ℝ)+1)
  have hA : 0 ≤ A := mul_nonneg (samplerLogCoefficient_nonneg _ _ _ _ (by norm_num))
    (by positivity)
  have hbase : 0 ≤ 2 * A * (p.b : ℝ)^(1/4 : ℝ) * Real.sqrt p.k := by positivity
  have hc (j : Fin (volumeBudgetDepth p.b+1)) :
      preparationCharge (sampler (volumeParameters p j.val) hJ D) x
        (finalValidityCost 0 p.b p.J p.S x) ≤
      (2 * A * (p.b : ℝ)^(1/4 : ℝ) * Real.sqrt p.k) / volumeBudgetRatio^j.val := by
    have h := sampler_zero_work_log (volumeParameters p j.val) hJ hden D z hD ha he hk x hs
    change _ ≤ A * volumeScale p.b p.k (2^j.val*p.k) at h
    apply h.trans
    have hh := mul_le_mul_of_nonneg_left (volumeScale_dyadic_le p.b p.k j.val) hA
    convert hh using 1 <;> ring
  have hmix := volumeMixture_charge_le volumeBudgetRatio_mem.1 hbase
    (volumeBudgetDepth p.b) (fun j => sampler (volumeParameters p j.val) hJ D) x
    (finalValidityCost 0 p.b p.J p.S x) hc
  have hN : ((volumeBudgetDepth p.b+1 : ℕ) : ℝ) ≤
      9 * ((Nat.log 2 p.b : ℝ)+1) := by
    exact_mod_cast volumeBudgetDepth_log (show 0 < p.b by have := p.density.1; omega)
  apply hmix.trans
  have hh := mul_le_mul_of_nonneg_right hN hbase
  convert hh using 1 <;> dsimp [A] <;> ring

/-- Raw zero-source volume charge retains the exact original useful mass on
its EMPTY load; only query/nonempty work is bounded independently of that mass. -/
theorem volumeSampler_charge_zero {n M : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (hden : CarrierDensity p.b p.J p.S) (D z : ℕ) (hD : 0 < D) (ha : 0 < p.a)
    (he : p.e = Nat.log 2 p.b + z) (hk : 0 < p.k) (K : ℝ) (x : M2Word n)
    (hs : CarrierBase.localResetCount x p.J p.S = 0) :
    preparationCharge (volumeSampler p hJ D) x (finalValidityCost K p.b p.J p.S x) ≤
      18 * samplerLogCoefficient p.C D z p.a 0 * ((Nat.log 2 p.b : ℝ)+1)^2 *
        (p.b : ℝ)^(1/4 : ℝ) * Real.sqrt p.k +
      prepEventMass (volumeSampler p hJ D) x
        (fun o => o.Valid 1 p.J p.S x ∧ EligibleLiftProgress 1 M p.J p.S x o) *
          emptyOneValidityCost K p.b p.J p.S x := by
  rw [volumeSampler_charge_zero_decomposition p hJ D K x hs]
  exact add_le_add (volumeSampler_zero_work p hJ hden D z hD ha he hk x hs) le_rfl

end MonoidProduct.FixedHeight.EligibleOneIsolation
