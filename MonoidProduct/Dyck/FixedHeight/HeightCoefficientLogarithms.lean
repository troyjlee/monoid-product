import MonoidProduct.Dyck.FixedHeight.HeightExponents

set_option linter.style.header false

/-! # Explicit cost of absorbing a polynomial logarithm -/
namespace MonoidProduct.FixedHeight

/-- Absorbing a degree-`p` logarithm into a positive power costs at most
`(1+p/ε)^p`; the exponent and degree remain explicit. -/
theorem logarithm_power_absorption {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε)
    (p : ℕ) (hp : 0 < p) :
    (1 + Real.log x) ^ p * x ^ (-ε) ≤ (1 + (p : ℝ) / ε) ^ p := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  let a : ℝ := ε / p
  have ha : 0 < a := div_pos hε hp0
  have hlog := Real.log_le_rpow_div hx0.le ha
  have hpow : 1 ≤ x ^ a := Real.one_le_rpow hx ha.le
  have hlin : 1 + Real.log x ≤ (1 + (p : ℝ) / ε) * x ^ a := by
    have hdiv : x ^ a / a = (p : ℝ) / ε * x ^ a := by
      dsimp [a]
      field_simp
    rw [hdiv] at hlog
    nlinarith
  have hlog0 : 0 ≤ 1 + Real.log x := by
    have := Real.log_nonneg hx
    linarith
  have hh := pow_le_pow_left₀ hlog0 hlin p
  have hm := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hx0.le (-ε))
  have hcancel : (x ^ a) ^ p * x ^ (-ε) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    have he : a * (p : ℝ) + -ε = 0 := by
      dsimp [a]
      field_simp
      ring
    rw [he, Real.rpow_zero]
  simpa only [mul_pow, mul_assoc, hcancel, mul_one] using hm

/-- With the height decay schedule and any degree at most `2(t+1)`,
the explicit logarithm-absorption constant is at most `2^(6(t+1)^2)`. -/
theorem height_logarithm_constant_le (t p : ℕ) (hp : p ≤ 2 * (t + 1)) :
    (1 + (p : ℝ) / heightDelta t) ^ p ≤ (2 : ℝ) ^ (6 * (t + 1) ^ 2) := by
  have ht : (t + 1 : ℝ) ≤ (2 : ℝ) ^ (t + 1) := by
    have hh (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        simp only [Nat.cast_add, Nat.cast_one, pow_succ]
        linarith
    exact_mod_cast hh (t + 1)
  have hp' : (p : ℝ) ≤ 2 * (t + 1 : ℝ) := by exact_mod_cast hp
  have hratio : (p : ℝ) / heightDelta t ≤ (2 : ℝ) ^ (3 * t + 1) := by
    rw [div_eq_mul_inv, heightDelta_inv]
    calc
      (p : ℝ) * (4 ^ t / 2) ≤ (2 * (t + 1 : ℝ)) * (4 ^ t / 2) :=
        mul_le_mul_of_nonneg_right hp' (by positivity)
      _ = (t + 1 : ℝ) * 4 ^ t := by ring
      _ ≤ 2 ^ (t + 1) * 4 ^ t := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = 2 ^ (3 * t + 1) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
        congr 1
        omega
  have hbase : 1 + (p : ℝ) / heightDelta t ≤ (2 : ℝ) ^ (3 * (t + 1)) := by
    have hh : (1 : ℝ) ≤ 2 ^ (3 * t + 1) := one_le_pow₀ (by norm_num)
    calc
      1 + (p : ℝ) / heightDelta t ≤ (2 : ℝ) ^ (3 * t + 1) * 2 := by linarith
      _ = 2 ^ (3 * t + 2) := by
        simpa only [show 3 * t + 2 = (3 * t + 1) + 1 by omega] using
          (pow_succ (2 : ℝ) (3 * t + 1)).symm
      _ ≤ 2 ^ (3 * (t + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ (2 ^ (3 * (t + 1))) ^ p := pow_le_pow_left₀ (by have := heightDelta_pos t; positivity) hbase p
    _ = 2 ^ (3 * (t + 1) * p) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (6 * (t + 1) ^ 2) := by
      apply pow_le_pow_right₀ (by norm_num)
      nlinarith

/-- Actual logarithmic absorption at the height schedule has a quadratic
binary exponent, uniformly in the input size. -/
theorem height_logarithm_absorption {x : ℝ} (hx : 1 ≤ x) (t p : ℕ)
    (hp : 0 < p) (hpbound : p ≤ 2 * (t + 1)) :
    (1 + Real.log x) ^ p * x ^ (-heightDelta t) ≤
      (2 : ℝ) ^ (6 * (t + 1) ^ 2) :=
  (logarithm_power_absorption hx (heightDelta_pos t) p hp).trans
    (height_logarithm_constant_le t p hpbound)

end MonoidProduct.FixedHeight
