import MonoidProduct.Tropical.Defs

set_option linter.style.header false

/-!
# Numerical cost of a dyadic interval cover

This file is a numerical estimate, not a construction of a cover or a query
algorithm. The geometric cover construction must supply its two hypotheses:
at most two tiles at each height, and no tile longer than the window.
-/

namespace MonoidProduct

open scoped BigOperators

/-- A deliberately loose universal constant avoids introducing logarithms in
    the geometric-series estimate. -/
theorem sum_sqrt_two_pow_le (H : ℕ) :
    (∑ j ∈ Finset.range (H + 1), Real.sqrt ((2 : ℝ) ^ j)) ≤
      4 * Real.sqrt ((2 : ℝ) ^ H) := by
  induction H with
  | zero => norm_num
  | succ H ih =>
      rw [Finset.sum_range_succ]
      have hmul : Real.sqrt ((2 : ℝ) ^ (H + 1)) =
          Real.sqrt ((2 : ℝ) ^ H) * Real.sqrt 2 := by
        rw [pow_succ, Real.sqrt_mul (by positivity)]
      have hs : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
        have hs0 := Real.sqrt_nonneg (2 : ℝ)
        have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        nlinarith
      have hp := Real.sqrt_nonneg ((2 : ℝ) ^ H)
      rw [hmul]
      nlinarith [mul_nonneg hp (sub_nonneg.mpr hs)]

/-- The numerical square-root bound for any finite collection of dyadic
    lengths with at most two members at each height. -/
theorem sum_sqrt_dyadic_lengths_le {α : Type*} (S : Finset α)
    (height : α → ℕ) (N : ℕ)
    (hcount : ∀ j, (S.filter fun a => height a = j).card ≤ 2)
    (hsize : ∀ a ∈ S, 2 ^ height a ≤ N) :
    (∑ a ∈ S, Real.sqrt ((2 : ℝ) ^ height a)) ≤ 8 * Real.sqrt N := by
  classical
  let H := S.sup height
  have hlevels : ∀ a ∈ S, height a ∈ Finset.range (H + 1) := by
    intro a ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup ha))
  by_cases hS : S.Nonempty
  · have hH : 2 ^ H ≤ N := by
      obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup S hS height
      change 2 ^ S.sup height ≤ N
      rw [he]
      exact hsize a ha
    have hrearrange : (∑ a ∈ S, Real.sqrt ((2 : ℝ) ^ height a)) =
        ∑ j ∈ Finset.range (H + 1),
          ((S.filter fun a => height a = j).card : ℝ) * Real.sqrt ((2 : ℝ) ^ j) := by
      symm
      calc
        _ = ∑ j ∈ Finset.range (H + 1),
            ∑ a ∈ S.filter (fun a => height a = j), Real.sqrt ((2 : ℝ) ^ height a) := by
              apply Finset.sum_congr rfl
              intro j hj
              have heq : (∑ a ∈ S.filter (fun a => height a = j),
                  Real.sqrt ((2 : ℝ) ^ height a)) =
                  ∑ _a ∈ S.filter (fun a => height a = j), Real.sqrt ((2 : ℝ) ^ j) := by
                apply Finset.sum_congr rfl
                intro a ha
                rw [(Finset.mem_filter.mp ha).2]
              rw [heq, Finset.sum_const, nsmul_eq_mul]
        _ = _ := Finset.sum_fiberwise_of_maps_to hlevels _
    rw [hrearrange]
    calc
      _ ≤ ∑ j ∈ Finset.range (H + 1), 2 * Real.sqrt ((2 : ℝ) ^ j) := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount j) (Real.sqrt_nonneg _)
      _ = 2 * ∑ j ∈ Finset.range (H + 1), Real.sqrt ((2 : ℝ) ^ j) := by
        rw [Finset.mul_sum]
      _ ≤ 2 * (4 * Real.sqrt ((2 : ℝ) ^ H)) := by
        exact mul_le_mul_of_nonneg_left (sum_sqrt_two_pow_le H) (by norm_num)
      _ ≤ 8 * Real.sqrt N := by
        have hcast : (2 : ℝ) ^ H ≤ N := by exact_mod_cast hH
        nlinarith [Real.sqrt_le_sqrt hcast]
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [he, Real.sqrt_nonneg]

end MonoidProduct
