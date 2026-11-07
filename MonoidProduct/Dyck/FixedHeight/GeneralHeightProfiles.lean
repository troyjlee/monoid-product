import MonoidProduct.Dyck.FixedHeight.GeneralEligibleTransport
import MonoidProduct.Dyck.FixedHeight.HeightExponents

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Explicit public-scale profiles for the height induction

The harmless scale-one extension at b=0 makes coefficient functions positive
on their whole type. Every operational carrier has b>0 and uses literally b.
-/
namespace MonoidProduct.FixedHeight

/-- Total positive extension of the public scale. -/
def heightScale (b : ℕ) : ℝ := (max 1 b : ℕ)

/-- The stated logarithm at positive scales, extended to one at b=0. -/
noncomputable def heightLog (b : ℕ) : ℝ := 1 + Real.log (heightScale b)

/-- Negative same-dual prefactor, with explicit volume and logarithm exponents. -/
noncomputable def heightNegative (H : ℝ) (t b : ℕ) : ℝ :=
  H * heightScale b ^ heightTheta t * heightLog b ^ heightLogDegree t

/-- Positive same-dual prefactor retains no extra volume-scale power. -/
noncomputable def heightPositive (H : ℝ) (t b : ℕ) : ℝ :=
  H * heightLog b ^ heightLogDegree t

theorem heightScale_one_le (b : ℕ) : 1 ≤ heightScale b := by
  change (1 : ℝ) ≤ ((max 1 b : ℕ) : ℝ)
  exact_mod_cast (show 1 ≤ max 1 b from le_max_left _ _)

theorem heightScale_pos (b : ℕ) : 0 < heightScale b :=
  lt_of_lt_of_le (by norm_num) (heightScale_one_le b)

theorem heightScale_eq {b : ℕ} (hb : 0 < b) : heightScale b = b := by
  unfold heightScale
  rw [max_eq_right hb]

theorem heightLog_one_le (b : ℕ) : 1 ≤ heightLog b := by
  unfold heightLog
  linarith [Real.log_nonneg (heightScale_one_le b)]

theorem heightNegative_pos {H : ℝ} (hH : 0 < H) (t b : ℕ) :
    0 < heightNegative H t b := by
  unfold heightNegative
  exact mul_pos (mul_pos hH (Real.rpow_pos_of_pos (heightScale_pos b) _))
    (pow_pos (lt_of_lt_of_le (by norm_num) (heightLog_one_le b)) _)

theorem heightPositive_pos {H : ℝ} (hH : 0 < H) (t b : ℕ) :
    0 < heightPositive H t b := by
  unfold heightPositive
  exact mul_pos hH (pow_pos (lt_of_lt_of_le (by norm_num) (heightLog_one_le b)) _)

/-- The negative profile is at least its leading coefficient at positive height. -/
theorem heightNegative_ge {H : ℝ} (hH : 0 ≤ H) {t : ℕ} (ht : 1 ≤ t) (b : ℕ) :
    H ≤ heightNegative H t b := by
  have hp := Real.one_le_rpow (heightScale_one_le b) (heightTheta_nonneg ht)
  have hl := one_le_pow₀ (heightLog_one_le b) (n := heightLogDegree t)
  unfold heightNegative
  calc
    H = H * 1 * 1 := by ring
    _ ≤ H * heightScale b ^ heightTheta t * heightLog b ^ heightLogDegree t :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp hH) hl (by norm_num)
        (mul_nonneg hH (by linarith))

/-- The positive profile is at least its leading coefficient. -/
theorem heightPositive_ge {H : ℝ} (hH : 0 ≤ H) (t b : ℕ) :
    H ≤ heightPositive H t b := by
  have hl := one_le_pow₀ (heightLog_one_le b) (n := heightLogDegree t)
  unfold heightPositive
  nlinarith

/-- Public-scale bounds use the exact manuscript expression when b>0. -/
theorem heightProfiles_eq {b : ℕ} (hb : 0 < b) (H : ℝ) (t : ℕ) :
    heightNegative H t b = H * (b : ℝ) ^ heightTheta t *
      (1 + Real.log (b : ℝ)) ^ heightLogDegree t ∧
    heightPositive H t b = H * (1 + Real.log (b : ℝ)) ^ heightLogDegree t := by
  simp only [heightNegative, heightPositive, heightLog, heightScale_eq hb, and_self]

/-- Volume exponents increase with event level. -/
theorem heightTheta_mono : Monotone heightTheta := by
  apply monotone_nat_of_le_succ
  intro t
  rw [heightTheta_succ]
  linarith [heightTheta_lt_half t]

/-- Logarithm degrees increase with event level. -/
theorem heightLogDegree_mono : Monotone heightLogDegree := by
  intro s t hst
  unfold heightLogDegree
  omega

/-- Lower finder calls fit the highest retained public-scale profile. -/
theorem heightProfiles_mono {H : ℝ} (hH : 0 ≤ H) {s t : ℕ} (hst : s ≤ t) (b : ℕ) :
    heightNegative H s b ≤ heightNegative H t b ∧
    heightPositive H s b ≤ heightPositive H t b := by
  have hp := Real.rpow_le_rpow_of_exponent_le (heightScale_one_le b)
    (heightTheta_mono hst)
  have hl := pow_le_pow_right₀ (heightLog_one_le b) (heightLogDegree_mono hst)
  constructor
  · unfold heightNegative
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp hH) hl
      (by positivity [heightLog_one_le b]) (by positivity [heightScale_pos b])
  · exact mul_le_mul_of_nonneg_left hl hH

/-- A common coefficient can be enlarged without altering exponent schedules. -/
theorem heightProfiles_coefficient_mono {H K : ℝ} (h : H ≤ K) (t b : ℕ) :
    heightNegative H t b ≤ heightNegative K t b ∧
    heightPositive H t b ≤ heightPositive K t b := by
  constructor
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (heightScale_pos b).le _))
      (pow_nonneg (lt_of_lt_of_le (by norm_num) (heightLog_one_le b)).le _)
  · exact mul_le_mul_of_nonneg_right h
      (pow_nonneg (lt_of_lt_of_le (by norm_num) (heightLog_one_le b)).le _)

end MonoidProduct.FixedHeight
