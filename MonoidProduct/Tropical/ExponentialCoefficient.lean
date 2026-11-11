import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
set_option linter.style.header false

/-!
# Exponential envelopes for recursive coefficients

These real-sequence bounds isolate the numerical step in dimension-dependent
query bounds. They do not assume or assert a query algorithm recurrence.
-/

namespace MonoidProduct.Tropical

/-- A quadratic dimension factor is bounded by a fixed exponential. -/
theorem quadratic_le_four_pow (k : ℕ) : ((k : ℝ) + 1) ^ 2 ≤ (4 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hs : ((k : ℝ) + 2) ^ 2 ≤ 4 * ((k : ℝ) + 1) ^ 2 := by nlinarith
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    nlinarith

/-- Explicit exponential envelope for a recurrence with quadratic additive cost.
The base `A` is at least both `4` and `2*K`, and the prefactor `D` bounds
both `1` and the initial coefficient. No nonnegativity of `C` is needed. -/
theorem recurrence_quadratic_le_exponential
    (C : ℕ → ℝ) (K A D : ℝ) (hK : 0 ≤ K) (hA4 : 4 ≤ A)
    (hAK : 2 * K ≤ A) (hD : 1 ≤ D) (hC0 : C 0 ≤ D)
    (hstep : ∀ k, C (k + 1) ≤ K * (C k + ((k : ℝ) + 1) ^ 2)) :
    ∀ k, C k ≤ D * A ^ k := by
  intro k
  induction k with
  | zero => simpa using hC0
  | succ k ih =>
    have hA : 0 ≤ A := by linarith
    have hp : 0 ≤ A ^ k := pow_nonneg hA k
    have hq : ((k : ℝ) + 1) ^ 2 ≤ A ^ k :=
      (quadratic_le_four_pow k).trans (pow_le_pow_left₀ (by norm_num) hA4 k)
    have hd : A ^ k ≤ D * A ^ k := by nlinarith
    calc
      C (k + 1) ≤ K * (C k + ((k : ℝ) + 1) ^ 2) := hstep k
      _ ≤ K * (D * A ^ k + D * A ^ k) :=
        mul_le_mul_of_nonneg_left (add_le_add ih (hq.trans hd)) hK
      _ ≤ D * A ^ (k + 1) := by
        rw [pow_succ]
        nlinarith [mul_nonneg (by linarith : 0 ≤ D) hp,
          mul_nonneg (sub_nonneg.mpr hAK)
            (mul_nonneg (by linarith : 0 ≤ D) hp)]

/-- A logarithmic additive term is below the quadratic envelope used above. -/
theorem log_additive_le_quadratic (k : ℕ) :
    ((k : ℝ) + 1) * Real.log ((k : ℝ) + 2) ≤ ((k : ℝ) + 1) ^ 2 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < (k : ℝ) + 2)
  nlinarith [mul_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)
    (sub_nonneg.mpr hl)]

/-- Explicit constants for the logarithmic recurrence: `A = max 4 (2*K)`
and `D = max 1 (C 0)` work for every nonnegative multiplier `K`.
This version requires the recurrence at every width, including zero; use
`recurrence_log_from_three_le_exponential` when it starts at width three. -/
theorem recurrence_log_le_exponential
    (C : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hstep : ∀ k, C (k + 1) ≤
      K * (C k + ((k : ℝ) + 1) * Real.log ((k : ℝ) + 2))) :
    ∀ k, C k ≤ max 1 (C 0) * (max 4 (2 * K)) ^ k := by
  apply recurrence_quadratic_le_exponential C K _ _ hK
    (le_max_left _ _) (le_max_right _ _) (le_max_left _ _) (le_max_right _ _)
  intro k
  exact (hstep k).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (log_additive_le_quadratic k) (C k)) hK)

/-- The logarithmic recurrence starting at width three has an explicit
exponential envelope. Only the base coefficient `C 3` and steps at widths
at least three are used, matching a recurrence for target widths at least four. -/
theorem recurrence_log_from_three_le_exponential
    (C : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hstep : ∀ w, 3 ≤ w → C (w + 1) ≤
      K * (C w + ((w : ℝ) + 1) * Real.log ((w : ℝ) + 2))) :
    ∀ k, C (k + 3) ≤ max 16 (C 3) * (max 4 (2 * K)) ^ k := by
  let A := max 4 (2 * K)
  let D := max 16 (C 3)
  have hA4 : 4 ≤ A := le_max_left _ _
  have hAK : 2 * K ≤ A := le_max_right _ _
  have hD : 16 ≤ D := le_max_left _ _
  have hA : 0 ≤ A := by linarith
  change ∀ k, C (k + 3) ≤ D * A ^ k
  intro k
  induction k with
  | zero => simp [D]
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hp : 0 ≤ A ^ k := pow_nonneg hA k
    have hq : ((k : ℝ) + 4) ^ 2 ≤ 16 * A ^ k := by
      have hfour : (4 : ℝ) ^ k ≤ A ^ k :=
        pow_le_pow_left₀ (by norm_num) hA4 k
      have hquad := quadratic_le_four_pow k
      nlinarith [sq_nonneg (k : ℝ)]
    have hadd : (((k + 3 : ℕ) : ℝ) + 1) *
        Real.log (((k + 3 : ℕ) : ℝ) + 2) ≤ D * A ^ k := by
      have hlog := log_additive_le_quadratic (k + 3)
      push_cast at hlog ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr hD) hp]
    calc
      C (k + 1 + 3) ≤ K * (C (k + 3) +
          (((k + 3 : ℕ) : ℝ) + 1) * Real.log (((k + 3 : ℕ) : ℝ) + 2)) := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          hstep (k + 3) (by omega)
      _ ≤ K * (D * A ^ k + D * A ^ k) :=
        mul_le_mul_of_nonneg_left (add_le_add ih hadd) hK
      _ ≤ D * A ^ (k + 1) := by
        rw [pow_succ]
        nlinarith [mul_nonneg (sub_nonneg.mpr hAK)
          (mul_nonneg (by linarith : 0 ≤ D) hp)]

/-- In terms of the actual width `w ≥ 3`, the same recurrence is bounded by
`max 16 (C 3) * (max 4 (2*K))^w`, without a shifted exponent. -/
theorem recurrence_log_width_le_exponential
    (C : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hstep : ∀ w, 3 ≤ w → C (w + 1) ≤
      K * (C w + ((w : ℝ) + 1) * Real.log ((w : ℝ) + 2)))
    (w : ℕ) (hw : 3 ≤ w) :
    C w ≤ max 16 (C 3) * (max 4 (2 * K)) ^ w := by
  have h := recurrence_log_from_three_le_exponential C K hK hstep (w - 3)
  rw [Nat.sub_add_cancel hw] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by have := le_max_left (4 : ℝ) (2 * K); linarith)
      (Nat.sub_le w 3)) (by have := le_max_left (16 : ℝ) (C 3); linarith))

/-- Any fixed even polynomial factor can be absorbed into the exponential base.
This is a purely numerical estimate, valid for every nonnegative base `B`. -/
theorem polynomial_mul_pow_le (k m : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ((k : ℝ) + 1) ^ (2 * m) * B ^ k ≤ ((4 : ℝ) ^ m * B) ^ k := by
  have h := pow_le_pow_left₀ (sq_nonneg ((k : ℝ) + 1))
    (quadratic_le_four_pow k) m
  calc
    ((k : ℝ) + 1) ^ (2 * m) * B ^ k =
        (((k : ℝ) + 1) ^ 2) ^ m * B ^ k := by rw [pow_mul]
    _ ≤ ((4 : ℝ) ^ k) ^ m * B ^ k :=
      mul_le_mul_of_nonneg_right h (pow_nonneg hB k)
    _ = ((4 : ℝ) ^ m * B) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul]; simp [Nat.mul_comm]

/-- A square-root dimension factor can also be absorbed into a universal
exponential enlargement of any nonnegative base. -/
theorem sqrt_mul_pow_le (k : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    Real.sqrt (k : ℝ) * B ^ k ≤ (4 * B) ^ k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hs : Real.sqrt (k : ℝ) ≤ (k : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  calc
    Real.sqrt (k : ℝ) * B ^ k ≤ (4 : ℝ) ^ k * B ^ k :=
      mul_le_mul_of_nonneg_right (hs.trans (hq.trans (quadratic_le_four_pow k)))
        (pow_nonneg hB k)
    _ = (4 * B) ^ k := (mul_pow _ _ _).symm

end MonoidProduct.Tropical
