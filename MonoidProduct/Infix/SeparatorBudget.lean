import MonoidProduct.Infix.MarkedEnumeration
import MonoidProduct.Infix.CappedQueryRestriction

/-!
# Uniform input-dependent separator budgets

Loose explicit constants convert the concrete enumeration cost and low-branch
probability into the common `sqrt(n/(m+1))` scale used by purification.
-/

namespace MonoidProduct.Infix.SeparatorBudget

open MarkedEnumeration CappedQueryStopped
open scoped BigOperators

/-- Split a square-root length into its count scale and reciprocal count scale. -/
theorem sqrt_length_scale (n m : ℕ) :
    Real.sqrt (n : ℝ) = Real.sqrt ((m : ℝ) + 1) *
      Real.sqrt ((n : ℝ) / ((m : ℝ) + 1)) := by
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
  congr 1
  field_simp

/-- The count-scale square root is bounded by the count scale itself. -/
theorem sqrt_count_le (m : ℕ) : Real.sqrt ((m : ℝ) + 1) ≤ (m : ℝ) + 1 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith

/-- A denominator comparison yields a safe square-root scale comparison. -/
theorem sqrt_ratio_le {a b c C : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (hC : 0 ≤ C) (hbc : b ≤ C ^ 2 * c) :
    Real.sqrt (a / c) ≤ C * Real.sqrt (a / b) := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact mul_nonneg hC (Real.sqrt_nonneg _)
  · rw [mul_pow, Real.sq_sqrt (div_nonneg ha hb.le)]
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hc hb).mpr
    nlinarith [mul_le_mul_of_nonneg_left hbc ha]

/-- Enumeration has an input-dependent square-root expected-cost bound on every
input, including the low-count branch and the threshold `m=M`. -/
theorem enumeration_cost_le {n : ℕ} (hn : 0 < n) (M : ℕ) (x : Word n) :
    (collect hn M ∅).cost x ≤
      (4096 : ℝ) * M * (M + 1) * Real.sqrt ((n : ℝ) / ((twoCount x : ℝ) + 1)) := by
  let m := twoCount x
  by_cases hM : M ≤ m
  · have hc := collect_empty_cost_le hn M x hM
    have hden : (m : ℝ) + 1 ≤ (M + 1 : ℝ) ^ 2 * (((m - M : ℕ) : ℝ) + 1) := by
      rw [Nat.cast_sub hM]
      have hmM : (M : ℝ) ≤ m := by exact_mod_cast hM
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      nlinarith [sq_nonneg (M : ℝ), mul_nonneg (sq_nonneg (M : ℝ)) (sub_nonneg.mpr hmM)]
    have hs := sqrt_ratio_le (Nat.cast_nonneg n)
      (by positivity : (0 : ℝ) < (m : ℝ) + 1)
      (by positivity : (0 : ℝ) < ((m - M : ℕ) : ℝ) + 1)
      (by positivity : (0 : ℝ) ≤ (M : ℝ) + 1) hden
    have hh := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 4096 * (M : ℝ))
    dsimp only [m] at hh
    nlinarith
  · have hlt : m < M := by omega
    have hc := collect_cost_le_coarse hn M ∅ x
    have hs : Real.sqrt (n : ℝ) ≤ (M + 1 : ℝ) *
        Real.sqrt ((n : ℝ) / ((m : ℝ) + 1)) := by
      rw [sqrt_length_scale n m]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact (sqrt_count_le m).trans (by exact_mod_cast Nat.add_le_add_right (Nat.le_of_lt hlt) 1)
    have hh := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 4096 * (M : ℝ))
    dsimp only [m] at hh
    nlinarith

/-- The no-return stopping probability is nonnegative. -/
theorem failureProbability_nonneg {n : ℕ} (hn : 0 < n) (M : ℕ)
    (E : Finset (Fin n)) (x : Word n) : 0 ≤ failureProbability hn M E x :=
  Finset.sum_nonneg fun F _ => (collect hn M E).prob_nonneg x (F, true)

/-- The no-return stopping event has probability at most one. -/
theorem failureProbability_le_one {n : ℕ} (hn : 0 < n) (M : ℕ)
    (E : Finset (Fin n)) (x : Word n) : failureProbability hn M E x ≤ 1 := by
  calc
    failureProbability hn M E x ≤ ∑ F, ∑ b : Bool, (collect hn M E).prob x (F, b) := by
      apply Finset.sum_le_sum
      intro F _
      exact Finset.single_le_sum (fun b _ => (collect hn M E).prob_nonneg x (F, b))
        (Finset.mem_univ true)
    _ = 1 := by rw [← Fintype.sum_prod_type]; exact (collect hn M E).sum_prob x

/-- The probability-weighted `sqrt n` cost of a low branch has the required
reciprocal count scale, with a deliberately loose constant. -/
theorem low_branch_scaled_cost_le {n : ℕ} (hn : 0 < n) (M : ℕ)
    (hMpos : 0 < M) (x : Word n) :
    failureProbability hn M ∅ x * Real.sqrt (n : ℝ) ≤
      (4 : ℝ) * M * Real.sqrt ((n : ℝ) / ((twoCount x : ℝ) + 1)) := by
  let m := twoCount x
  let e := failureProbability hn M ∅ x
  have he0 : 0 ≤ e := failureProbability_nonneg hn M ∅ x
  have he1 : e ≤ 1 := failureProbability_le_one hn M ∅ x
  have hfactor : e * Real.sqrt ((m : ℝ) + 1) ≤ 4 * (M : ℝ) := by
    by_cases hhigh : 2 * M ≤ m
    · have htail := collect_high_failure_le hn M x hMpos hhigh
      change e ≤ (M : ℝ) / (6561 * ((m : ℝ) / 2 + 1) ^ 2) at htail
      have hd : 0 < 6561 * ((m : ℝ) / 2 + 1) ^ 2 := by positivity
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have hden : (m : ℝ) + 1 ≤ 6561 * ((m : ℝ) / 2 + 1) ^ 2 := by
        nlinarith [sq_nonneg (m : ℝ)]
      calc
        e * Real.sqrt ((m : ℝ) + 1) ≤ e * ((m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (sqrt_count_le m) he0
        _ ≤ ((M : ℝ) / (6561 * ((m : ℝ) / 2 + 1) ^ 2)) * ((m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right htail (by positivity)
        _ ≤ 4 * (M : ℝ) := by
          rw [div_mul_eq_mul_div]
          apply (div_le_iff₀ hd).mpr
          nlinarith [mul_le_mul_of_nonneg_left hden hM0]
    · have hm : (m : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast (show m + 1 ≤ 2 * M by omega)
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      calc
        e * Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt ((m : ℝ) + 1) := by
          simpa using mul_le_mul_of_nonneg_right he1 (Real.sqrt_nonneg _)
        _ ≤ (m : ℝ) + 1 := sqrt_count_le m
        _ ≤ 4 * (M : ℝ) := by linarith
  rw [sqrt_length_scale n (twoCount x), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hfactor (Real.sqrt_nonneg _)

end MonoidProduct.Infix.SeparatorBudget
