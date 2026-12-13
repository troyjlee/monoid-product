import MonoidProduct.Tropical.LongProduct.Quarter
import MonoidProduct.Tropical.LongProduct.ExponentTransfer
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.openClassical false

/-!
# The unconditional bound in logarithmic coordinates

The uniform version makes the overhead for long time trees explicit.
Specializing to polynomial growth of log n in log k gives the leading
quarter with an explicit lower-order term.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {k n H r : ℕ}

private lemma ceil_log_le (hn : 2 ≤ n) : (Nat.clog 2 n : ℝ) ≤ lg n + 1 := by
  have hp := Nat.clog_pos (by decide : 1 < 2) hn
  have ht : (2 : ℝ) ^ (Nat.clog 2 n - 1) ≤ n := by
    exact_mod_cast (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn).le
  have he := lg_mono (by positivity) ht
  rw [lg, logb_pow, show logb 2 2 = 1 from lg_two, mul_one, Nat.cast_pred hp] at he
  unfold lg
  linarith

private lemma overhead_power (hH : 1 ≤ H) :
    rowOverhead H ≤ 2 ^ 30 * (H : ℝ) ^ 6 := by
  have hp : (1 : ℝ) ≤ H := by exact_mod_cast hH
  obtain ⟨z,hz,he⟩ := exists_nonneg_add_of_le hp
  unfold rowOverhead rowFactor rounds
  push_cast
  rw [← he, ← sub_nonneg]
  ring_nf
  positivity

private lemma overhead_log (hn : 2 ≤ n) :
    lg (rowOverhead (Nat.clog 2 n)) ≤ 36 + 6 * lg (lg n) := by
  have hp := Nat.clog_pos (by decide : 1 < 2) hn
  have hn' : 1 ≤ lg n := lg_ge_one (by exact_mod_cast hn)
  have hH : 0 < (Nat.clog 2 n : ℝ) := by exact_mod_cast hp
  have h₀ : 0 < rowOverhead (Nat.clog 2 n) := zero_lt_one.trans_le (rowOverhead_ge_one _)
  have hs := lg_mono h₀ (overhead_power hp)
  have ht : (Nat.clog 2 n : ℝ) ≤ 2 * lg n := by linarith [ceil_log_le hn]
  have he := lg_mono hH ht
  rw [lg, logb_mul (by norm_num) (by positivity), logb_pow, logb_pow] at hs
  rw [lg, logb_mul (by norm_num) (show lg n ≠ 0 by linarith)] at he
  have hl : logb 2 2 = 1 := lg_two
  norm_num [hl] at hs he
  unfold lg at *
  linarith

private lemma factor_log (H r : ℕ) :
    lg (jointFactor H r) ≤ r * lg (rowOverhead H) + (r : ℝ) * (r + 1) / 4 := by
  have hh := zero_lt_one.trans_le (rowOverhead_ge_one H)
  have ht : ((r * (r + 1) / 2 : ℕ) : ℝ) * 2 ≤ r * ((r : ℝ) + 1) := by
    exact_mod_cast Nat.div_mul_le_self (r * (r + 1)) 2
  rw [jointFactor, lg, logb_mul (by positivity) (by positivity), logb_pow,
    sqrt_eq_rpow, logb_rpow_eq_mul_logb_of_pos (by positivity), logb_pow,
    show logb 2 2 = 1 from lg_two]
  linarith

private lemma total_factor (hk : 2 ≤ k) (hn : 2 ≤ n) :
    65536 * (k : ℝ) * √(k : ℝ) * jointFactor (Nat.clog 2 n) (Nat.clog 2 k) ≤
      (2 : ℝ) ^ (lg k ^ 2 / 4 + 6 * (lg k + 1) * lg (lg n) + 92 * lg k) := by
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk₁ : 1 ≤ lg k := lg_ge_one (by exact_mod_cast hk)
  have hJ : 0 ≤ lg (lg n) := logb_nonneg (by norm_num) (lg_ge_one (by exact_mod_cast hn))
  let H := Nat.clog 2 n
  let r := Nat.clog 2 k
  have hr : (r : ℝ) ≤ lg k + 1 := ceil_log_le hk
  have hf := zero_lt_one.trans_le (jointFactor_ge_one H r)
  have he : lg (jointFactor H r) ≤
      (lg k + 1) * (36 + 6 * lg (lg n)) + (lg k + 1) * (lg k + 1 + 1) / 4 := by
    apply le_trans (factor_log H r)
    have hp : 0 ≤ lg (rowOverhead H) :=
      logb_nonneg (by norm_num) (rowOverhead_ge_one H)
    have hv : lg (rowOverhead H) ≤ 36 + 6 * lg (lg n) := overhead_log hn
    gcongr
  change 65536 * (k : ℝ) * √(k : ℝ) * jointFactor H r ≤ _
  apply (logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).mp
  rw [logb_mul (by positivity) hf.ne', logb_mul (by positivity) (by positivity),
    logb_mul (by norm_num) hk₀.ne', sqrt_eq_rpow, logb_rpow_eq_mul_logb_of_pos hk₀,
    show (65536 : ℝ) = 2 ^ 16 by norm_num, logb_pow, show logb 2 2 = 1 from lg_two]
  push_cast
  unfold lg at *
  linarith

/-- Uniform explicit upper bound. Writing K = log₂ k, N = log₂ n, the
exponent over √n is at most K²/4 + 6 (K+1) log₂ N + 92 K. -/
theorem logarithmic_upper (F : Finset (UTrop k)) (hk : 2 ≤ k) (hkn : k ≤ n) :
    (qQuery (product F n) (1 / 3) : ℝ) ≤
      min (n : ℝ) (√(n : ℝ) *
        (2 : ℝ) ^ (lg k ^ 2 / 4 + 6 * (lg k + 1) * lg (lg n) + 92 * lg k)) := by
  apply le_trans (batched_upper F (by omega) hkn)
  refine min_le_min le_rfl ?_
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (total_factor hk (hk.trans hkn)) (sqrt_nonneg _))

/-- For every fixed D, including D = 3, the lower-order term is at most
12 D K log₂ K + 92 K when N ≤ K^D. -/
theorem polynomial_log_upper (F : Finset (UTrop k)) (hk : 2 ≤ k) (hkn : k ≤ n)
    {D : ℝ} (hN : lg n ≤ lg k ^ D) :
    (qQuery (product F n) (1 / 3) : ℝ) ≤
      min (n : ℝ) (√(n : ℝ) *
        (2 : ℝ) ^ (lg k ^ 2 / 4 + 12 * D * lg k * lg (lg k) + 92 * lg k)) := by
  have hk₁ : 1 ≤ lg k := lg_ge_one (by exact_mod_cast hk)
  have hn₁ : 1 ≤ lg n := lg_ge_one (by exact_mod_cast hk.trans hkn)
  have hj := lg_mono (zero_lt_one.trans_le hn₁) hN
  rw [lg, logb_rpow_eq_mul_logb_of_pos (show 0 < lg k by linarith)] at hj
  have hj' : 0 ≤ lg (lg n) := logb_nonneg (by norm_num) hn₁
  apply le_trans (logarithmic_upper F hk hkn)
  refine min_le_min le_rfl (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (by norm_num) ?_) (sqrt_nonneg _))
  have hm := mul_le_mul (show 6 * (lg k + 1) ≤ 12 * lg k by linarith)
    hj hj' (show 0 ≤ 12 * lg k by linarith)
  unfold lg at *
  linarith

end MonoidProduct.Tropical.LongProduct
