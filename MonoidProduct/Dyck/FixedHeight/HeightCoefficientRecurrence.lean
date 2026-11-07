import MonoidProduct.Dyck.FixedHeight.HeightExponents

set_option linter.style.header false

/-! # From quadratic per-height losses to a cubic coefficient exponent

The recurrence is an explicit hypothesis. This file supplies no physical query
primitive and does not identify a scalar sequence with an algorithm's cost.
-/
namespace MonoidProduct.FixedHeight

/-- A quadratic dyadic coefficient multiplier at each height gives a cubic
exponent. The initial coefficient is retained explicitly. -/
theorem heightCoefficient_cubic_bound (K : ℕ → ℝ) (c : ℕ)
    (hstep : ∀ t, K (t + 1) ≤ (2 : ℝ) ^ (c * (t + 1) ^ 2) * max 1 (K t))
    (h : ℕ) :
    max 1 (K h) ≤ (2 : ℝ) ^ (c * h ^ 3) * max 1 (K 0) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hbase : 1 ≤ max 1 (K 0) := le_max_left _ _
    have hp : (1 : ℝ) ≤ 2 ^ (c * (h + 1) ^ 3) := one_le_pow₀ (by norm_num)
    apply max_le
    · exact (le_mul_of_one_le_right (by positivity) hbase).trans' hp
    · calc
        K (h + 1) ≤ 2 ^ (c * (h + 1) ^ 2) * max 1 (K h) := hstep h
        _ ≤ 2 ^ (c * (h + 1) ^ 2) * (2 ^ (c * h ^ 3) * max 1 (K 0)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = 2 ^ (c * (h + 1) ^ 2 + c * h ^ 3) * max 1 (K 0) := by
          rw [pow_add]; ring
        _ ≤ 2 ^ (c * (h + 1) ^ 3) * max 1 (K 0) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply pow_le_pow_right₀ (by norm_num)
          have hs : (h + 1) ^ 2 + h ^ 3 ≤ (h + 1) ^ 3 := by
            have he : (h + 1) ^ 3 = ((h + 1) ^ 2 + h ^ 3) + (2 * h ^ 2 + h) := by ring
            omega
          nlinarith

/-- A dyadic initial bound can be absorbed into a single cubic dyadic bound. -/
theorem heightCoefficient_cubic_bound_of_initial (K : ℕ → ℝ) (c d : ℕ)
    (hzero : K 0 ≤ (2 : ℝ) ^ d)
    (hstep : ∀ t, K (t + 1) ≤ (2 : ℝ) ^ (c * (t + 1) ^ 2) * max 1 (K t))
    (h : ℕ) : K h ≤ (2 : ℝ) ^ ((c + d) * (h + 1) ^ 3) := by
  have hz : max 1 (K 0) ≤ (2 : ℝ) ^ d :=
    max_le (one_le_pow₀ (by norm_num)) hzero
  calc
    K h ≤ max 1 (K h) := le_max_right _ _
    _ ≤ 2 ^ (c * h ^ 3) * max 1 (K 0) := heightCoefficient_cubic_bound K c hstep h
    _ ≤ 2 ^ (c * h ^ 3) * 2 ^ d := mul_le_mul_of_nonneg_left hz (by positivity)
    _ = 2 ^ (c * h ^ 3 + d) := (pow_add _ _ _).symm
    _ ≤ 2 ^ ((c + d) * (h + 1) ^ 3) := by
      apply pow_le_pow_right₀ (by norm_num)
      have hcube : h ^ 3 ≤ (h + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hcube1 : 1 ≤ (h + 1) ^ 3 := Nat.one_le_pow 3 (h + 1) (by omega)
      nlinarith

/-- Horizon-dependent spacing contributes an additional linear-in-horizon
loss per lift; its accumulated exponent is still cubic. -/
theorem heightCoefficient_horizon_cubic_bound (K : ℕ → ℝ) (c d h : ℕ)
    (hzero : K 0 ≤ (2 : ℝ) ^ d)
    (hstep : ∀ t, t < h →
      K (t + 1) ≤ (2 : ℝ) ^ (c * (h + (t + 1) ^ 2)) * max 1 (K t)) :
    K h ≤ (2 : ℝ) ^ ((2 * c + d) * (h + 1) ^ 3) := by
  have haux : ∀ n, n ≤ h → max 1 (K n) ≤ (2 : ℝ) ^ (c * (n * h + n ^ 3) + d) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [Nat.zero_mul, Nat.zero_pow (by decide : 0 < 3), Nat.add_zero,
        Nat.mul_zero, Nat.zero_add]
      exact max_le (one_le_pow₀ (by norm_num)) hzero
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      apply max_le (one_le_pow₀ (by norm_num))
      calc
        K (n + 1) ≤ 2 ^ (c * (h + (n + 1) ^ 2)) * max 1 (K n) := hstep n (by omega)
        _ ≤ 2 ^ (c * (h + (n + 1) ^ 2)) * 2 ^ (c * (n * h + n ^ 3) + d) :=
          mul_le_mul_of_nonneg_left ih' (by positivity)
        _ = 2 ^ (c * (h + (n + 1) ^ 2) + (c * (n * h + n ^ 3) + d)) :=
          (pow_add _ _ _).symm
        _ ≤ 2 ^ (c * ((n + 1) * h + (n + 1) ^ 3) + d) := by
          apply pow_le_pow_right₀ (by norm_num)
          have he : (n + 1) ^ 3 = ((n + 1) ^ 2 + n ^ 3) + (2 * n ^ 2 + n) := by ring
          have hh : (n + 1) ^ 2 + n ^ 3 ≤ (n + 1) ^ 3 := by omega
          nlinarith
  calc
    K h ≤ max 1 (K h) := le_max_right _ _
    _ ≤ 2 ^ (c * (h * h + h ^ 3) + d) := haux h le_rfl
    _ ≤ 2 ^ ((2 * c + d) * (h + 1) ^ 3) := by
      apply pow_le_pow_right₀ (by norm_num)
      have hcube : h ^ 3 ≤ (h + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hsq : h * h ≤ (h + 1) ^ 3 := by
        have he : (h + 1) ^ 3 = h * h + (h ^ 3 + 2 * h ^ 2 + 3 * h + 1) := by ring
        omega
      have hone : 1 ≤ (h + 1) ^ 3 := Nat.one_le_pow 3 (h + 1) (by omega)
      nlinarith

end MonoidProduct.FixedHeight
