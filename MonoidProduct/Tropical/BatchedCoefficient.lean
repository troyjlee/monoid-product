import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic
set_option linter.style.header false

/-!
# Scalar bounds for batched state paths

Cauchy–Schwarz and the binomial theorem give a square-root binomial envelope
for the sum of batched state-path coefficients. These are numerical estimates;
no query algorithm or algorithmic recurrence is assumed.
-/

namespace MonoidProduct.Tropical

open Finset

/-- The squared weighted binomial terms sum to the binomial power. -/
theorem sum_sq_weighted_sqrt_choose (A : ℝ) (m : ℕ) :
    (∑ j ∈ range (m + 1), (A ^ j * Real.sqrt (m.choose j)) ^ 2) =
      (1 + A ^ 2) ^ m := by
  simp_rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, Nat.mul_comm _ 2, pow_mul]
  simpa [add_comm, one_pow] using (add_pow (A ^ 2) (1 : ℝ) m).symm

/-- Cauchy–Schwarz bounds the weighted square-root binomial sum by a
square-root dimension factor times a fixed exponential. -/
theorem sum_weighted_sqrt_choose_le (A : ℝ) (m : ℕ) :
    (∑ j ∈ range (m + 1), A ^ j * Real.sqrt (m.choose j)) ≤
      Real.sqrt (m + 1) * (Real.sqrt (1 + A ^ 2)) ^ m := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (range (m + 1))
    (fun _ => (1 : ℝ)) (fun j => A ^ j * Real.sqrt (m.choose j))
  have hs : Real.sqrt ((1 + A ^ 2) ^ m) = (Real.sqrt (1 + A ^ 2)) ^ m := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    rw [← pow_mul, Nat.mul_comm m 2, pow_mul, Real.sq_sqrt (by positivity)]
  simpa [sum_sq_weighted_sqrt_choose, hs] using h

/-- The reindexed batched state-path coefficient has exponential base
`sqrt (1 + A²)`, with prefactor `A² * sqrt (m+1)`. This scalar bound holds
for every real `A`, in particular for nonnegative algorithmic constants. -/
theorem batched_coefficient_le (A : ℝ) (m : ℕ) :
    (∑ j ∈ range (m + 1), A ^ (j + 2) * Real.sqrt (m.choose j)) ≤
      A ^ 2 * Real.sqrt (m + 1) * (Real.sqrt (1 + A ^ 2)) ^ m := by
  calc
    _ = A ^ 2 * ∑ j ∈ range (m + 1), A ^ j * Real.sqrt (m.choose j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [pow_add]
      ring
    _ ≤ _ := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left
        (sum_weighted_sqrt_choose_le A m) (sq_nonneg A)

/-- At distance `d ≥ 1`, summing over the possible numbers of strict
state transitions gives the batched exponential coefficient bound. -/
theorem batched_coefficient_distance_le (A : ℝ) (d : ℕ) (hd : 1 ≤ d) :
    (∑ r ∈ Icc 1 d, A ^ (r + 1) * Real.sqrt ((d - 1).choose (r - 1))) ≤
      A ^ 2 * Real.sqrt d * (Real.sqrt (1 + A ^ 2)) ^ (d - 1) := by
  have he : d - 1 + 1 = d := Nat.sub_add_cancel hd
  have heR : ((d - 1 : ℕ) : ℝ) + 1 = d := by exact_mod_cast he
  have hset : Icc 1 d = Ico 1 (d + 1) := by
    ext i
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hset, sum_Ico_eq_sum_range]
  simpa [he, heR, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    batched_coefficient_le A (d - 1)

end MonoidProduct.Tropical
