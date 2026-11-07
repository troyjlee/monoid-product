import MonoidProduct.Dyck.FixedHeight.M3FinalHullCost

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Normalized oversampled hull charges at the actual measured scale -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase CarrierThinning EligibleOneIsolation EligibleTwoPhysicalStage
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- A fixed oversampling multiplier changes the public squared logarithm by
only a fixed factor, independent of scale and physical input length. -/
theorem m3FinalHull_log_le (i : ℕ) : levelTwoLog (1024*2^i) ≤ 121*levelTwoLog (2^i) := by
  have he : 1024*2^i = 2^(i+10) := by rw [pow_add]; norm_num; omega
  unfold levelTwoLog
  rw [he,Nat.log_pow (by decide : 1<2),Nat.log_pow (by decide : 1<2)]
  push_cast
  have hi := Nat.cast_nonneg (α:=ℝ) i
  nlinarith

/-- Oversampling only decreases the inverse physical-scale power. -/
theorem m3FinalHull_power_le (i : ℕ) :
    ((1024*2^i : ℕ):ℝ)^(-1/8:ℝ) ≤ ((2^i:ℕ):ℝ)^(-1/8:ℝ) := by
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
  exact_mod_cast (by nlinarith [Nat.two_pow_pos i] : 2^i ≤ 1024*2^i)

/-- The actual finite schedule keeps every oversampled hull factor below a
fixed public multiple of the physical host length. -/
theorem m3FinalHull_block_cap {n : ℕ} (p : Parameters n) (D : ℕ)
    (hD : 0 < D) (hk : 0 < p.k) (i : Fin (p.scaleDepth D)) :
    (m3FinalHullParameters p i.val).B ≤ (2048*D)*(m3FinalHullParameters p i.val).k := by
  have hi : i.val ≤ p.scaleDepth D - 1 := by have := i.isLt; omega
  have h := (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hi).trans (p.lastScale_le D hD hk)
  change 1024*2^i.val ≤ (2048*D)*p.k
  nlinarith

/-- Every actual fresh continuation has a uniform root-volume charge at its
measured dyadic scale, including false hulls and failed isolation masks. -/
theorem m3FinalHulls_scale_charge {n : ℕ} (M : ℕ) (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (t D : ℕ) (hD : 0 < D) (hk : 0 < p.k)
    (i : Fin (p.scaleDepth D)) (x : Word n) :
    preparationCharge (m3FinalHulls
      (m3FinalSampledHulls (m3FinalHullParameters p i.val) hJ t)) x (m3FinalValidityCost M) ≤
      (121*m3HullChargeCoefficient (2^30) (2048*D) t)*
        ((p.k:ℝ)*(p.k+p.W))^(1/4:ℝ)*
          (levelTwoLog (2^i.val)*((2^i.val:ℕ):ℝ)^(-1/8:ℝ)) := by
  have h := m3FinalSampledHulls_scale_charge M (m3FinalHullParameters p i.val) hJ t (2048*D)
    (m3FinalHull_block_cap p D hD hk i) x
  have hp := m3FinalHull_power_le i.val
  have hl := m3FinalHull_log_le i.val
  have hcoef := m3HullChargeCoefficient_nonneg (2^30) (2048*D) t
  have hl0 := (levelTwoLog_pos (1024*2^i.val)).le
  have hprod := mul_le_mul hl hp (by positivity) (by have := (levelTwoLog_pos (2^i.val)).le; positivity)
  have hmul := mul_le_mul_of_nonneg_left hprod
    (show 0 ≤ m3HullChargeCoefficient (2^30) (2048*D) t*
      ((p.k:ℝ)*(p.k+p.W))^(1/4:ℝ) by positivity)
  apply h.trans
  convert hmul using 1 <;> dsimp [m3FinalHullParameters,Parameters.k] <;> ring

/-- On a dense host with the proved global volume allowance, all fresh hull
queries and validity loads have the literal root-length scale profile. -/
theorem m3FinalHulls_dense_charge {n : ℕ} (M : ℕ) (J : Window) (hhi : J.hi ≤ n)
    (C e a : ℕ) (hJ : J.lo ≤ J.hi) (t D : ℕ) (hD : 0 < D) (hL : 0 < J.length)
    (i : Fin ((denseParameters J hhi C e a).scaleDepth D)) (x : Word n) :
    preparationCharge (m3FinalHulls (m3FinalSampledHulls
      (m3FinalHullParameters (denseParameters J hhi C e a) i.val) hJ t)) x (m3FinalValidityCost M) ≤
      (726*m3HullChargeCoefficient (2^30) (2048*D) t)*Real.sqrt J.length*
        (levelTwoLog (2^i.val)*((2^i.val:ℕ):ℝ)^(-1/8:ℝ)) := by
  have h := m3FinalHulls_scale_charge M (denseParameters J hhi C e a) hJ t D hD hL i x
  have hs := dense_volumeScale_le J.length
  have hc := m3HullChargeCoefficient_nonneg (2^30) (2048*D) t
  have hl := (levelTwoLog_pos (2^i.val)).le
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (show 0 ≤ 121*m3HullChargeCoefficient (2^30) (2048*D) t by positivity))
    (show 0 ≤ levelTwoLog (2^i.val)*((2^i.val:ℕ):ℝ)^(-1/8:ℝ) by positivity)
  simp only [denseParameters,Parameters.k,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h.trans (by convert hh using 1 <;> ring)

end MonoidProduct.FixedHeight
