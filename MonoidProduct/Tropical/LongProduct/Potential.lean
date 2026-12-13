import MonoidProduct.Tropical.LongProduct.Entropy
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Summing the cost at successive state widths

The potential keeps its leading entropy coefficient. All losses from
polynomial factors in the logarithm of the width are explicit.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open Real

/-- Leading exponent above the square root of the length. -/
def mainTerm (t J x : ℝ) : ℝ :=
  (x ^ 2 + 2 * (1 + t) * J * x) / (4 * entropy t)

/-- The lower order term pays for amplification, rounding, and leaf costs. -/
def exponent (B t J x : ℝ) : ℝ :=
  B + 8 + mainTerm t J x + (4 * (B + 12)) * x * lg (2 + x)

variable {B t J x y u D : ℝ}

/-- The symmetric entropy parameter gives the quarter coefficient. -/
lemma mainTerm_half (J x : ℝ) :
    mainTerm (1 / 2) J x = x ^ 2 / 4 + 3 / 4 * x * J := by
  rw [mainTerm, entropy_half]
  ring

/-- The cost exponent increases with the logarithm of the width. -/
lemma exponent_mono (hB : 0 ≤ B) (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2)
    (hJ : 0 ≤ J) (hy : 0 ≤ y) (hxy : y ≤ x) :
    exponent B t J y ≤ exponent B t J x := by
  have he : 0 ≤ entropy t := by linarith [(entropy_bounds ht ht').1]
  have ht0 : 0 ≤ t := by linarith
  have hl : 0 ≤ lg (2 + y) := by linarith [lg_ge_one (x := 2 + y) (by linarith)]
  have hl' : lg (2 + y) ≤ lg (2 + x) := lg_mono (by linarith) (by linarith)
  have hx := hy.trans hxy
  unfold exponent mainTerm
  gcongr

private lemma quadratic_drop (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2)
    (J x : ℝ) (hD : 1 / 4 ≤ D) (hD' : D ≤ 2) :
    slope t J x * D - 4 ≤ mainTerm t J x - mainTerm t J (x - D) := by
  have he : 1 / 4 ≤ entropy t := (entropy_bounds ht ht').1
  have hp : 0 < entropy t := by linarith
  unfold slope mainTerm
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ 2-D by linarith) (show 0 ≤ 2+D by linarith)]

/-- Dropping by a fraction between a quarter and three quarters pays
a width factor, a time factor, and a fixed polynomial in the log width. -/
theorem exponent_drop (hB : 0 ≤ B) (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2)
    (hJ : 0 ≤ J) (hy : 0 ≤ y) (hD : 1 / 4 ≤ D) (hD' : D ≤ 2) (hxy : y ≤ x - D) :
    exponent B t J y + slope t J x * D + B * lg (2 + x) + 8 ≤ exponent B t J x := by
  have hx : 0 ≤ x := by linarith
  have hsmall := exponent_mono hB ht ht' hJ hy hxy
  have hq := quadratic_drop ht ht' J x hD hD'
  have hlog : 1 ≤ lg (2 + x) := lg_ge_one (by linarith)
  have hlog' : lg (2 + (x - D)) ≤ lg (2 + x) := lg_mono (by linarith) (by linarith)
  have hl := mul_le_mul_of_nonneg_left hlog'
    (show 0 ≤ 4 * (B + 12) * (x - D) from mul_nonneg (by positivity) (hy.trans hxy))
  have hh := mul_le_mul_of_nonneg_right hD
    (show 0 ≤ 4 * (B + 12) * lg (2 + x) from
      mul_nonneg (by positivity) (by linarith))
  unfold exponent at hsmall ⊢
  linarith

/-- The potential also covers polynomial startup costs. -/
theorem exponent_start (hB : 0 ≤ B) (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2)
    (hJ : 0 ≤ J) (hx : 0 ≤ x) :
    B * (1 + x) + 8 ≤ exponent B t J x := by
  have he : 0 ≤ entropy t := by linarith [(entropy_bounds ht ht').1]
  have ht0 : 0 ≤ t := by linarith
  have hm : 0 ≤ mainTerm t J x := by unfold mainTerm; positivity
  have hh := mul_le_mul_of_nonneg_left (lg_ge_one (x := 2 + x) (by linarith))
    (show 0 ≤ 4 * (B + 12) * x by positivity)
  unfold exponent
  nlinarith

private lemma sqrt_width_le {w : ℕ} (hw : 3 ≤ w) :
    √(w : ℝ) ≤ (2 : ℝ) ^ (1 + logWidth w / 2) := by
  have hw' : (3 : ℝ) ≤ w := by exact_mod_cast hw
  rw [rpow_add (by norm_num), rpow_one, div_eq_mul_one_div, rpow_mul (by norm_num),
    logWidth, lg, rpow_logb (by norm_num) (by norm_num) (by linarith), ← sqrt_eq_rpow]
  apply Real.sqrt_le_iff.mpr
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  exact ⟨by positivity, by linarith⟩

/-- Normalized cost of one of the two recursive calls. The real parameter
y is J for the outer states and J / 2 for their complement. -/
lemma child_cost {w v : ℕ} (hw : 3 ≤ w) (hv : 2 ≤ v) (hB : 0 ≤ B)
    (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2) (hJ : 0 ≤ J)
    (hu : 1 / 4 ≤ u) (hu' : u ≤ 3 / 4)
    (hv' : (v : ℝ) - 1 ≤ u * ((w : ℝ) - 1))
    (hpay : logWidth w / 2 + y ≤ slope t J (logWidth w) * (-lg u)) :
    (2 + logWidth w) ^ B * (√(w : ℝ) * (2 : ℝ) ^ y *
      (2 : ℝ) ^ exponent B t J (logWidth v)) ≤
      (2 : ℝ) ^ exponent B t J (logWidth w) / 8 := by
  have hh := logWidth_pos hw
  have hfrac := log_fraction hu hu'
  have h := exponent_drop hB ht ht' hJ (logWidth_nonneg hv) hfrac.1 hfrac.2
    (width_drop hw hv (by linarith : 0 < u) hv')
  have hlg : (2 + logWidth w) ^ B = (2 : ℝ) ^ (lg (2 + logWidth w) * B) := by
    rw [rpow_mul (by norm_num), lg, rpow_logb (by norm_num) (by norm_num) (by positivity)]
  rw [hlg, le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
  refine le_trans (b := (2 : ℝ) ^ (lg (2 + logWidth w) * B) *
    ((2 : ℝ) ^ (1 + logWidth w / 2) * 2 ^ y * 2 ^ exponent B t J (logWidth v)) *
    (2 : ℝ) ^ (3 : ℝ)) ?_ ?_
  · rw [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
    have := sqrt_width_le hw
    gcongr
  · simp only [← rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end MonoidProduct.Tropical.LongProduct
