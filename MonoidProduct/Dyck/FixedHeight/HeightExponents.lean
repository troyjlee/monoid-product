import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option linter.style.header false

/-! # Explicit height-dependent scalar exponents

These schedules describe analytic losses, not the existence of a query algorithm.
-/
namespace MonoidProduct.FixedHeight

/-- Volume exponent at event height `t`: `1/2 - 2⁻ᵗ`. -/
noncomputable def heightTheta (t : ℕ) : ℝ := 1 / 2 - (1 / 2 : ℝ) ^ t

/-- Positive decay margin at event height `t`: `2^(1-2t)`. -/
noncomputable def heightDelta (t : ℕ) : ℝ := 2 * (1 / 4 : ℝ) ^ t

/-- Polynomial logarithmic degree at positive event height. -/
def heightLogDegree (t : ℕ) : ℕ := 2 * t - 2

/-- The volume exponent advances halfway toward one half. -/
theorem heightTheta_succ (t : ℕ) :
    heightTheta (t + 1) = heightTheta t / 2 + 1 / 4 := by
  simp only [heightTheta, pow_succ]
  ring

/-- Every finite height retains a strictly positive volume margin. -/
theorem heightTheta_lt_half (t : ℕ) : heightTheta t < 1 / 2 := by
  unfold heightTheta
  have : 0 < (1 / 2 : ℝ) ^ t := by positivity
  linarith

/-- Positive event heights have nonnegative volume exponent. -/
theorem heightTheta_nonneg {t : ℕ} (ht : 1 ≤ t) : 0 ≤ heightTheta t := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  have h : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  simp only [heightTheta, pow_add, pow_one]
  nlinarith

/-- The decay margin remains positive at every height. -/
theorem heightDelta_pos (t : ℕ) : 0 < heightDelta t := by
  unfold heightDelta
  positivity

/-- Each height step divides the decay margin by four. -/
theorem heightDelta_succ (t : ℕ) : heightDelta (t + 1) = heightDelta t / 4 := by
  simp only [heightDelta, pow_succ]
  ring

/-- The reciprocal decay loss is exactly a dyadic exponential linear in height. -/
theorem heightDelta_inv (t : ℕ) : (heightDelta t)⁻¹ = (4 : ℝ) ^ t / 2 := by
  simp [heightDelta, mul_inv_rev, inv_pow, one_div]
  ring

/-- Every successor of a positive height adds two logarithmic factors. -/
theorem heightLogDegree_succ {t : ℕ} (ht : 1 ≤ t) :
    heightLogDegree (t + 1) = heightLogDegree t + 2 := by
  unfold heightLogDegree
  omega

end MonoidProduct.FixedHeight
