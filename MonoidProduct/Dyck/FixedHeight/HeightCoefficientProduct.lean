import MonoidProduct.Dyck.FixedHeight.HeightCoefficientRecurrence
import Mathlib.Data.Nat.Factorial.Basic

set_option linter.style.header false

/-! # Explicit factorial, spacing, and amplification coefficient product

The product below is the quantitative research recurrence after replacing its
single absolute primitive constant by `2^c`. Its growth is proved here; no
claim that a physical implementation satisfies the recurrence is built in.
-/
namespace MonoidProduct.FixedHeight

/-- Public spacing majorant `4^(h+2) * (h+2)^4`, written dyadically. -/
def heightSpacingCoefficient (h : ℕ) : ℕ := 2 ^ (2 * (h + 2)) * (h + 2) ^ 4

/-- Explicit per-lift coefficient from the quantitative reconstruction.
For positive `t`, the factorial degree is `p_t+3=2t+1` and count degree is `2t`. -/
def heightLiftCoefficient (c h t : ℕ) : ℕ :=
  2 ^ (2 * c) * heightSpacingCoefficient h ^ 2 * (2 * t + 1).factorial *
    2 ^ ((c + t + 1) * (2 * t + 1)) * 2 ^ (6 * t + 1) *
      (1 + 2 * t * 2 ^ (2 * t + 1)) ^ (2 * t)

/-- Spacing contributes only a linear binary exponent in the target height. -/
theorem heightSpacingCoefficient_le (h : ℕ) :
    heightSpacingCoefficient h ≤ 2 ^ (6 * h + 12) := by
  unfold heightSpacingCoefficient
  calc
    _ ≤ 2 ^ (2 * (h + 2)) * (2 ^ (h + 2)) ^ 4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) 4)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring

/-- A factorial of degree linear in height has a quadratic dyadic exponent. -/
theorem factorial_le_dyadic_square (n : ℕ) : n.factorial ≤ 2 ^ (n ^ 2) := by
  calc
    _ ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) n
    _ = _ := by rw [← pow_mul]; congr 1; ring

/-- The reconstructed count-log absorption factor has a quadratic exponent. -/
theorem heightCountLogCoefficient_le (t : ℕ) :
    (1 + 2 * t * 2 ^ (2 * t + 1)) ^ (2 * t) ≤
      2 ^ ((3 * t + 3) * (2 * t)) := by
  have ht : t ≤ 2 ^ t := Nat.lt_two_pow_self.le
  have hbase : 1 + 2 * t * 2 ^ (2 * t + 1) ≤ 2 ^ (3 * t + 3) := by
    have hh : 2 * t * 2 ^ (2 * t + 1) ≤ 2 ^ (3 * t + 2) := by
      calc
        _ ≤ 2 * 2 ^ t * 2 ^ (2 * t + 1) := by gcongr
        _ = _ := by
          rw [mul_assoc, ← pow_add]
          rw [mul_comm, ← pow_succ]
          congr 1
          omega
    have hp : 1 ≤ 2 ^ (3 * t + 2) := Nat.one_le_pow _ _ (by omega)
    have he : 2 ^ (3 * t + 3) = 2 ^ (3 * t + 2) * 2 := by
      exact pow_succ 2 (3 * t + 2)
    omega
  calc
    _ ≤ (2 ^ (3 * t + 3)) ^ (2 * t) := Nat.pow_le_pow_left hbase _
    _ = _ := (pow_mul _ _ _).symm

/-- The full explicit reconstructed multiplier has binary exponent
at most `64(c+1)(h+(t+1)^2)`, with one primitive constant `2^c`. -/
theorem heightLiftCoefficient_le (c h t : ℕ) :
    heightLiftCoefficient c h t ≤ 2 ^ (64 * (c + 1) * (h + (t + 1) ^ 2)) := by
  have hS := Nat.pow_le_pow_left (heightSpacingCoefficient_le h) 2
  have hf := factorial_le_dyadic_square (2 * t + 1)
  have hl := heightCountLogCoefficient_le t
  unfold heightLiftCoefficient
  calc
    _ ≤ 2 ^ (2 * c) * (2 ^ (6 * h + 12)) ^ 2 * 2 ^ ((2 * t + 1) ^ 2) *
        2 ^ ((c + t + 1) * (2 * t + 1)) * 2 ^ (6 * t + 1) *
          2 ^ ((3 * t + 3) * (2 * t)) := by gcongr
    _ = 2 ^ (2 * c + (6 * h + 12) * 2 + (2 * t + 1) ^ 2 +
        (c + t + 1) * (2 * t + 1) + (6 * t + 1) + (3 * t + 3) * (2 * t)) := by
      simp only [← pow_mul, ← pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      nlinarith [Nat.zero_le (c * t ^ 2), Nat.zero_le (c * h), Nat.zero_le (c * t)]

/-- A scalar recurrence bounded by the explicit research product has cubic
height growth. Identifying `K` with physical query costs is a separate premise. -/
theorem heightLiftCoefficient_recurrence_cubic (K : ℕ → ℝ) (c d h : ℕ)
    (hzero : K 0 ≤ (2 : ℝ) ^ d)
    (hstep : ∀ t, t < h →
      K (t + 1) ≤ (heightLiftCoefficient c h t : ℝ) * max 1 (K t)) :
    K h ≤ (2 : ℝ) ^ ((128 * (c + 1) + d) * (h + 1) ^ 3) := by
  rw [show 128 * (c + 1) = 2 * (64 * (c + 1)) by ring]
  apply heightCoefficient_horizon_cubic_bound K (64 * (c + 1)) d h hzero
  intro t ht
  apply (hstep t ht).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast heightLiftCoefficient_le c h t

/-- The same estimate with event levels starting at one: `K 0` may denote
the `E₁` base, and the first lift uses the research multiplier at `t=1`.
The harmless extra final lift makes this valid for every horizon. -/
theorem heightLiftCoefficient_shifted_recurrence_cubic (K : ℕ → ℝ) (c d h : ℕ)
    (hzero : K 0 ≤ (2 : ℝ) ^ d)
    (hstep : ∀ t, t < h →
      K (t + 1) ≤ (heightLiftCoefficient c h (t + 1) : ℝ) * max 1 (K t)) :
    K h ≤ (2 : ℝ) ^ ((512 * (c + 1) + d) * (h + 1) ^ 3) := by
  rw [show 512 * (c + 1) = 2 * (256 * (c + 1)) by ring]
  apply heightCoefficient_horizon_cubic_bound K (256 * (c + 1)) d h hzero
  intro t ht
  apply (hstep t ht).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hb : (heightLiftCoefficient c h (t + 1) : ℝ) ≤
      (2 : ℝ) ^ (64 * (c + 1) * (h + (t + 1 + 1) ^ 2)) := by
    exact_mod_cast heightLiftCoefficient_le c h (t + 1)
  apply hb.trans
  apply pow_le_pow_right₀ (by norm_num)
  have he : h + (t + 1 + 1) ^ 2 ≤ 4 * (h + (t + 1) ^ 2) := by nlinarith
  have hm := Nat.mul_le_mul_left (64 * (c + 1)) he
  convert hm using 1 <;> ring

end MonoidProduct.FixedHeight
