import MonoidProduct.Dyck.FixedHeight.VolumeMixtureCharge
import MonoidProduct.Dyck.FixedHeight.PointwisePurification
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Simultaneous funding by one volume mixture and dense fallback

The two good-mass estimates below concern the same raw preparation. Combined
with pointwise purification, they fund the negative and positive profiles
without a second reciprocal validity or success factor.
-/
namespace MonoidProduct.FixedHeight

/-- A square-root adequate-volume probability suffices for the negative load.
A fourth-root adequate-volume estimate is stronger than is needed here. -/
theorem volume_good_funds {D C B H c g k U : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hH : 0 ≤ H) (hc : 0 < c)
    (hk : 0 < k) (hU : 0 ≤ U)
    (hD : D ≤ C * B * Real.sqrt k * H)
    (hg : c * Real.sqrt k / Real.sqrt (k + U) ≤ g) :
    D ≤ g * ((C / c) * B * Real.sqrt (k + U) * H) := by
  have hv : 0 < Real.sqrt (k + U) := Real.sqrt_pos.2 (by linarith)
  have hs := (div_le_iff₀ hv).mp hg
  have hh := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ (C / c) * B * H by positivity)
  apply hD.trans
  convert hh using 1 <;> field_simp <;> ring

/-- The actual dense-branch probability is public and at most one half. -/
noncomputable def denseProbability (α b : ℝ) : ℝ := (1 / 2) * b ^ (-α)

/-- The public dense probability is valid on every scale at least one. -/
theorem denseProbability_bounds {α b : ℝ} (hα : 0 ≤ α) (hb : 1 ≤ b) :
    0 < denseProbability α b ∧ denseProbability α b ≤ 1 / 2 := by
  have hp := Real.rpow_pos_of_pos (show 0 < b by linarith) (-α)
  have hle := Real.rpow_le_one_of_one_le_of_nonpos hb (show -α ≤ 0 by linarith)
  unfold denseProbability
  constructor <;> nlinarith

/-- The sparse probability precisely trades the dense root physical scale for
the target public-carrier power. -/
theorem dense_probability_sqrt {α b k : ℝ} (hb : 0 < b) (hk : 0 ≤ k) :
    b ^ (-α) * Real.sqrt (b * k) = b ^ (1 / 2 - α) * Real.sqrt k := by
  rw [Real.sqrt_mul hb.le, Real.sqrt_eq_rpow b, ← mul_assoc,
    ← Real.rpow_add hb]
  congr 2
  ring

/-- A dense good-mass lower bound funds the positive physical scale with no
volume parameter. The exponent sum is public and fixed at the given level. -/
theorem dense_good_funds {D C H c g b k α β : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hc : 0 < c)
    (hb : 0 < b) (hk : 0 ≤ k)
    (hD : D ≤ C * b ^ β * Real.sqrt k * H)
    (hg : c * b ^ (-α) ≤ g) :
    D ≤ g * ((C / c) * b ^ (α + β) * Real.sqrt k * H) := by
  have hfactor : 0 ≤ (C / c) * b ^ (α + β) * Real.sqrt k * H := by positivity
  have hh := mul_le_mul_of_nonneg_right hg hfactor
  have he : (c * b ^ (-α)) * ((C / c) * b ^ (α + β) * Real.sqrt k * H) =
      C * b ^ β * Real.sqrt k * H := by
    have hp : b ^ (-α) * b ^ (α + β) = b ^ β := by
      rw [← Real.rpow_add hb]
      congr 1
      ring
    calc
      _ = (c * (C / c)) * (b ^ (-α) * b ^ (α + β)) * Real.sqrt k * H := by ring
      _ = _ := by rw [hp, mul_div_cancel₀ C (ne_of_gt hc)]
  rw [he] at hh
  exact hD.trans hh

/-- The balanced exponent relation gives exactly the positive root-carrier scale. -/
theorem dense_good_funds_root {D C H c g b k α β : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hc : 0 < c)
    (hb : 0 < b) (hk : 0 ≤ k) (hexp : α + β = 1 / 2)
    (hD : D ≤ C * b ^ β * Real.sqrt k * H)
    (hg : c * b ^ (-α) ≤ g) :
    D ≤ g * ((C / c) * Real.sqrt (b * k) * H) := by
  have h := dense_good_funds hC hH hc hb hk hD hg
  simpa only [hexp, ← Real.sqrt_eq_rpow, Real.sqrt_mul hb.le, mul_assoc] using h

end MonoidProduct.FixedHeight
