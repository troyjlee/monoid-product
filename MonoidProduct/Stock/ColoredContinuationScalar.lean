import MonoidProduct.Stock.ContinuationBudget

set_option linter.style.header false

/-!
# Physical-unit continuation savings

These rescale the normalized continuation inequalities by `B sqrt L`, so
that they apply directly to child costs and the interval potential `Φ`.
-/

namespace MonoidProduct.ColoredInversion.ContinuationBudget
open StochasticWeights

/-- Erasing `d` positions factors the remaining square-root length into its
original scale and the relative retained length. -/
theorem sqrt_sub_scale {L d : ℝ} (hL : 0 < L) :
    Real.sqrt (L - d) = Real.sqrt L * Real.sqrt (1 - d / L) := by
  have he : L - d = L * (1 - d / L) := by field_simp
  rw [he, Real.sqrt_mul hL.le]

/-- The small-erasure continuation estimate saves one tenth of the physical
potential budget `B Φ/L`. Its proof needs only nonnegativity of `Φ`. -/
theorem small_erasure_saving_physical {L d Φ B v : ℝ}
    (hL : 0 < L) (hd : 0 ≤ d) (hdL : d ≤ L) (hΦ : 0 ≤ Φ) (hB : 0 ≤ B)
    (hv : v ≤ B * (10000 * Real.sqrt (L - d) -
      (198 / 175) * (Φ - 2 * d * Real.sqrt L) / L)) :
    v ≤ B * (10000 * Real.sqrt L - Φ / L) - B * Φ / L / 10 := by
  have hLne : L ≠ 0 := ne_of_gt hL
  have hsne : Real.sqrt L ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hL)
  have hr : 0 ≤ d / L := div_nonneg hd hL.le
  have hr1 : d / L ≤ 1 := (div_le_one hL).mpr hdL
  have hp : 0 ≤ Φ / (L * Real.sqrt L) := by positivity
  have hs := small_erasure_saving hr hr1 hp (v :=
    10000 * Real.sqrt (1 - d / L) - (198 / 175) *
      (Φ / (L * Real.sqrt L) - 2 * (d / L))) le_rfl
  have hm := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ B * Real.sqrt L by positivity)
  calc
    v ≤ B * (10000 * Real.sqrt (L - d) -
        (198 / 175) * (Φ - 2 * d * Real.sqrt L) / L) := hv
    _ = (B * Real.sqrt L) * (10000 * Real.sqrt (1 - d / L) -
        (198 / 175) * (Φ / (L * Real.sqrt L) - 2 * (d / L))) := by
      rw [sqrt_sub_scale hL]
      field_simp
    _ ≤ (B * Real.sqrt L) * ((10000 - Φ / (L * Real.sqrt L)) -
        Φ / (L * Real.sqrt L) / 10) := hm
    _ = B * (10000 * Real.sqrt L - Φ / L) - B * Φ / L / 10 := by
      field_simp

/-- If at least one eighth of the original interval is erased, the crude
continuation estimate still saves one tenth of the physical potential budget. -/
theorem large_erasure_saving_physical {L d Φ B v : ℝ}
    (hL : 0 < L) (hd : L / 8 ≤ d) (hΦ : Φ ≤ L * Real.sqrt L) (hB : 0 ≤ B)
    (hv : v ≤ 10000 * B * Real.sqrt (L - d) / (1 - beta)) :
    v ≤ B * (10000 * Real.sqrt L - Φ / L) - B * Φ / L / 10 := by
  have hLne : L ≠ 0 := ne_of_gt hL
  have hsne : Real.sqrt L ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hL)
  have hp : Φ / (L * Real.sqrt L) ≤ 1 :=
    (div_le_one (by positivity : 0 < L * Real.sqrt L)).mpr hΦ
  have hr : 1 - d / L ≤ (7 / 8 : ℝ) := by
    have h : (1 / 8 : ℝ) ≤ d / L := (le_div_iff₀ hL).mpr (by linarith)
    linarith
  have hroot := Real.sqrt_le_sqrt hr
  have hden : 0 < 1 - beta := by norm_num [beta]
  have hvn : 10000 * Real.sqrt (1 - d / L) / (1 - beta) ≤
      10000 * Real.sqrt (7 / 8 : ℝ) / (1 - beta) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hroot (by norm_num)) hden.le
  have hs := large_erasure_saving hp hvn
  have hm := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ B * Real.sqrt L by positivity)
  calc
    v ≤ 10000 * B * Real.sqrt (L - d) / (1 - beta) := hv
    _ = (B * Real.sqrt L) *
        (10000 * Real.sqrt (1 - d / L) / (1 - beta)) := by
      rw [sqrt_sub_scale hL]
      ring
    _ ≤ (B * Real.sqrt L) * ((10000 - Φ / (L * Real.sqrt L)) -
        Φ / (L * Real.sqrt L) / 10) := hm
    _ = B * (10000 * Real.sqrt L - Φ / L) - B * Φ / L / 10 := by
      field_simp

/-- A terminal label has zero continuation cost and meets the same physical
potential-saving target. -/
theorem terminal_saving_physical {L Φ B : ℝ}
    (hL : 0 < L) (hΦ : Φ ≤ L * Real.sqrt L) (hB : 0 ≤ B) :
    (0 : ℝ) ≤ B * (10000 * Real.sqrt L - Φ / L) - B * Φ / L / 10 := by
  have hLne : L ≠ 0 := ne_of_gt hL
  have hsne : Real.sqrt L ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hL)
  have hp : Φ / (L * Real.sqrt L) ≤ 1 :=
    (div_le_one (by positivity : 0 < L * Real.sqrt L)).mpr hΦ
  have hm := mul_nonneg (show 0 ≤ B * Real.sqrt L by positivity) (terminal_saving hp)
  convert hm using 1
  field_simp

end MonoidProduct.ColoredInversion.ContinuationBudget
