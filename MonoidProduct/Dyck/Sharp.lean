import MonoidProduct.Dyck.Sharp.Bounds
import MonoidProduct.Dyck.Sharp.Corollaries
import MonoidProduct.Dyck.Sharp.Exponent

set_option linter.style.header false

/-!
# Stronger Dyck lower bounds

All theorems concern error 1/3. Recognition uses one sign per query and
requires even length. A query to the product returns an arbitrary element
of `DyckNF h`. The product bounds hold at either parity.

* `language_exp` and `product_exp` give the overheads
  min(2^(h/4), n^η) and min(2^(h/2), n^η) over √n, for η = log₁₈₇ 4.
  The two corollaries below isolate the logarithmic-height regime.
* `language_smooth` and `product_smooth` give the lower bounds approaching
  linear cost. `language_linear` and `product_linear` sandwich the cost
  between a positive multiple of n and n at height Ω((log n)^(3/2)).
* `language_log_exponent` and `product_log_exponent` give exponent one
  for any superlogarithmic sequence of heights. `envelope_linear` gives
  linear worst-case cost for order budgets of at least 64 (log₂ n)^(9/2).
-/

namespace MonoidProduct.DyckSharp

open QuantumQueryComplexity

variable {h n : ℕ}

private theorem height_term {x : ℝ} (hn : 1 ≤ n) (hx : x ≤ Real.logb 2 n / 4) :
    (2 : ℝ) ^ x ≤ (n : ℝ) ^ Real.logb 187 4 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ (2 : ℝ) ^ (Real.logb 2 n * (1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
        (by linarith : (0 : ℝ) < n)]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' eta_gt_quarter.le

/-- For height at most log₂ n the language requires Ω(2^(h/4) √n) queries. -/
theorem language_log_height (he : Even n) (hh : 1 ≤ h) (hn : 2 ≤ n)
    (ht : (h : ℝ) ≤ Real.logb 2 n) :
    7 / 176128 * (2 : ℝ) ^ ((h : ℝ) / 4) * Real.sqrt n ≤ (qQuery (dyck h n) (1 / 3) : ℝ) := by
  have hl := height_term (x := (h : ℝ) / 4) (n := n) (by omega) (by linarith)
  simpa only [min_eq_left hl] using language_exp he hh hn

/-- For twice the height at most log₂ n the product requires Ω(2^(h/2) √n) queries. -/
theorem product_log_height (hn : 1 ≤ n) (ht : 2 * (h : ℝ) ≤ Real.logb 2 n) :
    7 / 176128 * (2 : ℝ) ^ ((h : ℝ) / 2) * Real.sqrt n ≤
      (qQuery (orderedProd : (Fin n → DyckNF h) → DyckNF h) (1 / 3) : ℝ) := by
  have hl := height_term (x := (h : ℝ) / 2) hn (by linarith)
  simpa only [min_eq_left hl] using product_exp h hn

end MonoidProduct.DyckSharp
