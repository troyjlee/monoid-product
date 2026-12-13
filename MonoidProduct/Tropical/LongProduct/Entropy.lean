import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Entropy and the state split for the batched recurrence

Working with the width minus one makes both rounded children satisfy the
required real inequalities, even when the time parameter is very large.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open Real

/-- Binary logarithm. -/
abbrev lg := Real.logb 2

/-- Binary entropy in bits. -/
def entropy (t : ℝ) := -(t * lg t + (1-t) * lg (1-t))

/-- Entropy slope of the width potential at x, with J = log₂ H. -/
def slope (t J x : ℝ) := (x + (1+t)*J) / (2 * entropy t)

/-- Binary logarithm of two. -/
lemma lg_two : lg 2 = 1 :=
  (Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) (by norm_num)).mpr
    (Real.rpow_one _)

/-- Binary logarithm of one half. -/
lemma lg_half : lg (1 / 2) = -1 := by
  rw [lg, Real.logb_div (by norm_num) (by norm_num), Real.logb_one, zero_sub]
  exact congrArg Neg.neg lg_two

/-- Monotonicity of the binary logarithm on positive inputs. -/
lemma lg_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  logb_le_logb_of_le (by norm_num) hx h

/-- A number at least two has binary logarithm at least one. -/
lemma lg_ge_one {x : ℝ} (hx : 2 ≤ x) : 1 ≤ lg x := by
  rw [← lg_two]
  exact lg_mono (by norm_num) hx

/-- A fair binary split has entropy one. -/
lemma entropy_half : entropy (1 / 2) = 1 := by
  unfold entropy
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num, lg_half]
  norm_num

private lemma weighted_log {t a b : ℝ} (ht : 0 < t) (ht' : t < 1)
    (ha : 0 < a) (hb : 0 < b) :
    entropy t + t * lg a + (1-t) * lg b ≤ lg (a+b) := by
  have hu := sub_pos.mpr ht'
  have h := geom_mean_le_arith_mean2_weighted ht.le hu.le
    (div_pos ha ht).le (div_pos hb hu).le (by ring : t + (1-t) = 1)
  rw [mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ hu.ne'] at h
  have H := lg_mono (by positivity) h
  unfold lg at H
  rw [logb_mul (by positivity) (by positivity),
    logb_rpow_eq_mul_logb_of_pos (by positivity),
    logb_rpow_eq_mul_logb_of_pos (by positivity),
    logb_div ha.ne' ht.ne', logb_div hb.ne' hu.ne'] at H
  unfold entropy lg
  linarith

/-- Uniform lower and upper bounds on entropy in the chosen range. -/
lemma entropy_bounds {t : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2) :
    1 / 4 ≤ entropy t ∧ entropy t ≤ 1 := by
  have h0 : 0 < t := by linarith
  have h1 : t < 1 := by linarith
  constructor
  · have ha := lg_mono h0 ht'
    rw [lg_half] at ha
    have hb : lg (1-t) ≤ 0 := logb_nonpos (by norm_num) (by linarith) (by linarith)
    unfold entropy
    nlinarith
  · have h := weighted_log h0 h1 (a := 1) (b := 1) (by norm_num) (by norm_num)
    have e : lg 1 = 0 := Real.logb_one
    rw [e, show (1:ℝ)+1 = 2 by norm_num, lg_two] at h
    linarith

/-- A split with the two desired costs simultaneously affordable. -/
theorem balanced_split {t J x : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2)
    (hJ : 0 ≤ J) (hx : 0 < x) :
    ∃ a : ℝ, 1/4 < a ∧ a ≤ 1/2 ∧
      x/2 + J ≤ slope t J x * (-lg a) ∧
      x/2 + J/2 ≤ slope t J x * (-lg (1-a)) := by
  obtain ⟨hl,hu⟩ := entropy_bounds ht ht'
  have he : 0 < entropy t := by linarith
  have ht0 : 0 < t := by linarith
  have ht1 : t < 1 := by linarith
  let q := slope t J x
  let X := x/2 + J
  let Y := x/2 + J/2
  have hq : 0 < q := by unfold q slope; positivity
  have hbalance : t*X + (1-t)*Y = entropy t*q := by
    dsimp [X,Y,q,slope]
    field_simp
    ring
  let u := (2 : ℝ) ^ (-X/q)
  let v := (2 : ℝ) ^ (-Y/q)
  have hU : 0 < u := by unfold u; positivity
  have hV : 0 < v := by unfold v; positivity
  have lu : lg u = -X/q := logb_rpow (by norm_num) (by norm_num)
  have lv : lg v = -Y/q := logb_rpow (by norm_num) (by norm_num)
  have hsum : 1 ≤ u+v := by
    have h := weighted_log ht0 ht1 hU hV
    rw [lu,lv] at h
    have eq : entropy t + t * (-X/q) + (1-t) * (-Y/q) = 0 := by
      field_simp
      linarith
    rw [eq] at h
    simpa using (le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) (add_pos hU hV)).mp h
  have hq' : x + J ≤ 2*q := by
    have hz : 2 * entropy t * q = x + (1+t)*J := by
      unfold q slope
      field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) hq.le, mul_nonneg ht0.le hJ]
  have hlow : 1 / 4 < u := by
    have h : (-2:ℝ) < -X/q := (lt_div_iff₀ hq).mpr (by unfold X; linarith)
    have h2 : (2:ℝ)^(-2:ℝ) = 1/4 := by
      rw [rpow_neg (by norm_num), rpow_two]; norm_num
    rw [← h2]
    exact rpow_lt_rpow_of_exponent_lt (by norm_num) h
  let a := min (1/2 : ℝ) u
  have ha : 1/4 < a := lt_min (by norm_num) hlow
  have ha' : a ≤ 1/2 := min_le_left _ _
  have huv : u ≤ v := rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (by dsimp [X,Y]; linarith) hq.le)
  have hv : 1-a ≤ v := by
    unfold a
    rcases le_total (1/2 : ℝ) u with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  refine ⟨a, ha, ha', ?_, ?_⟩
  · have h := lg_mono (by linarith : 0 < a) (min_le_right (1 / 2) u)
    rw [lu, le_div_iff₀ hq] at h
    change X ≤ q * _
    linarith
  · have h := lg_mono (by linarith : 0 < 1-a) hv
    rw [lv, le_div_iff₀ hq] at h
    change Y ≤ q * _
    linarith

/-- Logarithmic width after reserving one state to absorb integer rounding. -/
def logWidth (w : ℕ) : ℝ := lg ((w:ℝ)-1)

/-- The shifted logarithm is nonnegative for widths at least two. -/
lemma logWidth_nonneg {w : ℕ} (hw : 2 ≤ w) : 0 ≤ logWidth w := by
  apply logb_nonneg (by norm_num)
  have : (2:ℝ) ≤ w := by exact_mod_cast hw
  linarith

/-- The shifted logarithm is positive above width two. -/
lemma logWidth_pos {w : ℕ} (hw : 3 ≤ w) : 0 < logWidth w := by
  apply logb_pos (by norm_num)
  have : (3:ℝ) ≤ w := by exact_mod_cast hw
  linarith

/-- An ordinary logarithm bounds the shifted logarithm. -/
lemma logWidth_le {w : ℕ} (hw : 2 ≤ w) : logWidth w ≤ lg w := by
  have : (2:ℝ) ≤ w := by exact_mod_cast hw
  exact lg_mono (by linarith) (by linarith)

/-- A child of fraction u loses at least minus log₂ u in log width. -/
lemma width_drop {w v : ℕ} (hw : 3 ≤ w) (hv : 2 ≤ v) {u : ℝ} (hu : 0 < u)
    (h : (v : ℝ) - 1 ≤ u * ((w : ℝ) - 1)) :
    logWidth v ≤ logWidth w - (-lg u) := by
  have hv' : (2:ℝ) ≤ v := by exact_mod_cast hv
  have hw' : (3:ℝ) ≤ w := by exact_mod_cast hw
  have hh := lg_mono (by linarith : (0:ℝ) < v-1) h
  unfold logWidth lg
  unfold lg at hh
  rw [logb_mul hu.ne' (by linarith)] at hh
  linarith

/-- The rounded left and right widths satisfy the real bounds simultaneously. -/
theorem round_split {w : ℕ} (hw : 3 ≤ w) {u : ℝ} (hu : 1 / 4 < u) (hu' : u ≤ 1 / 2) :
    ∃ a : ℕ, 1 ≤ a ∧ w ≤ 4*a ∧ 2*a ≤ w ∧
      (a:ℝ)-1 ≤ u*((w:ℝ)-1) ∧ ((w-a : ℕ):ℝ)-1 ≤ (1-u)*((w:ℝ)-1) := by
  have hw' : (3:ℝ) ≤ w := by exact_mod_cast hw
  let a := ⌈u*((w:ℝ)-1)⌉₊
  have ha : u*((w:ℝ)-1) ≤ a := Nat.le_ceil _
  have ha' : (a:ℝ) < u*((w:ℝ)-1)+1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by linarith) (by linarith))
  have he : (w:ℝ) < 4*(a:ℝ)+1 := by nlinarith
  have he' : 2*(a:ℝ) < (w:ℝ)+1 := by nlinarith
  have hh : w < 4*a+1 := by exact_mod_cast he
  have hh' : 2*a < w+1 := by exact_mod_cast he'
  refine ⟨a, by omega, by omega, by omega, by linarith, ?_⟩
  rw [Nat.cast_sub (by omega)]
  linarith

/-- A split between a quarter and three quarters has bounded log loss. -/
lemma log_fraction {u : ℝ} (hu : 1 / 4 ≤ u) (hu' : u ≤ 3 / 4) :
    1 / 4 ≤ -lg u ∧ -lg u ≤ 2 := by
  have hf := lg_mono (by linarith : 0 < u) hu'
  have h₁ := lg_mono (by norm_num : (0:ℝ) < (3/4 : ℝ)^4)
    (by norm_num : (3/4 : ℝ)^4 ≤ 1 / 2)
  rw [lg_half, lg, logb_pow] at h₁
  have h₂ := lg_mono (by norm_num : (0:ℝ) < (1/2 : ℝ)^2)
    (by linarith : (1/2 : ℝ)^2 ≤ u)
  unfold lg at h₂
  rw [logb_pow] at h₂
  have hh := lg_half
  unfold lg at *
  norm_num at h₁ h₂
  constructor <;> linarith

end MonoidProduct.Tropical.LongProduct
