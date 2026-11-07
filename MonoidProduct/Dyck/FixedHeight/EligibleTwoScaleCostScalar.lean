import MonoidProduct.Dyck.FixedHeight.EligibleTwoPhysicalStageCost

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Scalar separation of physical block and event-count savings -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2

/-- A factor-`c` comparison of positive scales controls their reciprocal thirty-second powers. -/
theorem reciprocal_thirtySecond_compare {u v c : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hc : 1 ≤ c) (h : v ≤ c * u) : u ^ (-1 / 32 : ℝ) ≤ c * v ^ (-1 / 32 : ℝ) := by
  have hc0 : 0 < c := by linarith
  have hd : v / c ≤ u := (div_le_iff₀ hc0).mpr (by nlinarith)
  have hr := Real.rpow_le_rpow_of_nonpos (show 0 < v / c by positivity) hd
    (by norm_num : (-1 / 32 : ℝ) ≤ 0)
  have hpow : c ^ (-1 / 32 : ℝ) = (c ^ (1 / 32 : ℝ))⁻¹ := by
    rw [show (-1 / 32 : ℝ) = -(1 / 32) by ring, Real.rpow_neg hc0.le]
  rw [Real.div_rpow hv.le hc0.le, hpow, div_inv_eq_mul] at hr
  have hp : c ^ (1 / 32 : ℝ) ≤ c := by
    calc
      _ ≤ c ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
      _ = _ := Real.rpow_one _
  exact hr.trans (by nlinarith [Real.rpow_nonneg hv.le (-1 / 32 : ℝ)])

/-- The block-size and density powers separate into the count and residual physical powers. -/
theorem twoStage_density_power_factor {m b : ℝ} (hm : 0 < m) (hb : 0 < b) :
    b ^ (-1 / 8 : ℝ) * (m / b) ^ (-1 / 32 : ℝ) =
      m ^ (-1 / 32 : ℝ) * b ^ (-3 / 32 : ℝ) := by
  rw [Real.div_rpow hm.le hb.le]
  have he : b ^ (-1 / 8 : ℝ) / b ^ (-1 / 32 : ℝ) = b ^ (-3 / 32 : ℝ) := by
    rw [← Real.rpow_sub hb]
    norm_num
  calc
    _ = m ^ (-1 / 32 : ℝ) * (b ^ (-1 / 8 : ℝ) / b ^ (-1 / 32 : ℝ)) := by ring
    _ = _ := by rw [he]


end MonoidProduct.FixedHeight
