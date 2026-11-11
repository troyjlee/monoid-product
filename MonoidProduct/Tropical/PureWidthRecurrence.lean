import MonoidProduct.Tropical.WidthParametricCoefficient
import MonoidProduct.Tropical.WidthParametricPayload

set_option linter.style.header false

namespace MonoidProduct.Tropical.LocalQuery.PureWidth

/-- A universal, deliberately generous cost multiplier for one state extension. -/
def stepConstant : ℝ := 100000000000000000000000000

/-- Explicit alphabet-independent recurrence for the retained pure output. -/
noncomputable def coefficient : ℕ → ℝ
  | 0 => 1 + WidthThree.fullDualConstant
  | k + 1 => stepConstant * (1 + coefficient k) + (k + 3 : ℕ)

/-- Every stage of the explicit cost recurrence is nonnegative. -/
theorem coefficient_nonneg (k : ℕ) : 0 ≤ coefficient k := by
  induction k with
  | zero => simp only [coefficient]; linarith [WidthThree.fullDualConstant_nonneg]
  | succ k ih => simp only [coefficient]; unfold stepConstant; positivity

/-- Absorbing the additive width term leaves a single exponential, not a factorial. -/
theorem coefficient_add_width_le (k : ℕ) :
    coefficient k + (k + 3 : ℕ) ≤
      (coefficient 0 + 3) * (stepConstant + 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : 1 ≤ stepConstant := by norm_num [stepConstant]
    have hc := coefficient_nonneg k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hm := mul_le_mul_of_nonneg_left ih (show 0 ≤ stepConstant + 2 by positivity)
    simp only [coefficient, Nat.cast_add, Nat.cast_ofNat, pow_succ] at ⊢
    simp only [coefficient] at hm
    push_cast at hm
    norm_num [stepConstant] at *
    nlinarith

/-- A closed single-exponential upper bound for the explicit recurrence. -/
theorem coefficient_le_exponential (k : ℕ) :
    coefficient k ≤ (coefficient 0 + 3) * (stepConstant + 2) ^ k := by
  have := coefficient_add_width_le k
  have : (0 : ℝ) ≤ (k + 3 : ℕ) := Nat.cast_nonneg _
  linarith [coefficient_add_width_le k]

end MonoidProduct.Tropical.LocalQuery.PureWidth
