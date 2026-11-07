import MonoidProduct.Dyck.FixedHeight.DyadicVolumeBudget
import MonoidProduct.Dyck.FixedHeight.CarrierDetectorStageCost
import MonoidProduct.Dyck.FixedHeight.EligibleOneIsolationCost

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Public geometric normalization of fourth-root volume branch charges -/
namespace MonoidProduct.FixedHeight
open CarrierDetectorStage EligibleOneIsolation MonoidProduct.M2

/-- Every dyadic branch's fourth-root scale is dominated by a common carrier
scale divided by its public geometric weight. This also covers zero carriers. -/
theorem volumeScale_dyadic_le (b k j : ℕ) :
    volumeScale b k (2 ^ j * k) ≤
      (2 * (b : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt k) / volumeBudgetRatio ^ j := by
  have hr := volumeBudgetRatio_mem
  have hw : 0 < volumeBudgetRatio ^ j := pow_pos hr.1 _
  have hA : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hK : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hv : (0 : ℝ) ≤ (k : ℝ) + (2 : ℝ) ^ j * k := by positivity
  have hinner : Real.sqrt ((k : ℝ) * (k + (2 : ℝ) ^ j * k)) ≤
      (k : ℝ) + (2 : ℝ) ^ j * k := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · exact hv
    · nlinarith
  have houter := Real.sqrt_le_sqrt hinner
  have hquarter := finderRoot_quarter hK hv
  unfold finderRoot at hquarter
  rw [hquarter] at houter
  have hs := Real.sq_sqrt hv
  have hk := Real.sq_sqrt hK
  have hwq := volumeBudgetRatio_pow_square j
  have hroot : Real.sqrt ((k : ℝ) + (2 : ℝ) ^ j * k) * volumeBudgetRatio ^ j ≤
      2 * Real.sqrt k := by
    have he : (Real.sqrt ((k : ℝ) + (2 : ℝ) ^ j * k) * volumeBudgetRatio ^ j) ^ 2 =
        (volumeBudgetRatio ^ j) ^ 2 * k + k := by
      calc
        _ = (volumeBudgetRatio ^ j) ^ 2 *
            (Real.sqrt ((k : ℝ) + (2 : ℝ) ^ j * k)) ^ 2 := by ring
        _ = (volumeBudgetRatio ^ j) ^ 2 * k +
            ((volumeBudgetRatio ^ j) ^ 2 * (2 : ℝ) ^ j) * k := by rw [hs]; ring
        _ = _ := by rw [hwq]; ring
    have hw1 : volumeBudgetRatio ^ j ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
    have hmul : (volumeBudgetRatio ^ j) ^ 2 * k ≤ k := by
      nlinarith [mul_nonneg hK (show 0 ≤ 1 - (volumeBudgetRatio ^ j) ^ 2 by nlinarith)]
    nlinarith [Real.sqrt_nonneg (k : ℝ),
      mul_nonneg (Real.sqrt_nonneg ((k : ℝ) + (2 : ℝ) ^ j * k)) hw.le]
  apply (le_div_iff₀ hw).mpr
  unfold volumeScale
  push_cast
  have hh := mul_le_mul_of_nonneg_right houter hw.le
  have hm := mul_le_mul_of_nonneg_left (hh.trans hroot)
    (Real.rpow_nonneg (Nat.cast_nonneg b) (1 / 4 : ℝ))
  nlinarith

end MonoidProduct.FixedHeight
