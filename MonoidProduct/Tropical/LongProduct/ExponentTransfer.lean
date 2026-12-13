import MonoidProduct.Tropical.LongProduct.Entropy
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Scaling the single-entry exponent through a rectangle

The gap in log length survives the packing without additive losses,
even for lengths arbitrarily close to the transition volume.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open Real

/-- The gain in the exponent at the h-th power threshold. Here h is 1
for a single entry, 2 for a row and 3 for the entire product. -/
def gain (h k n : ℕ) : ℝ :=
  min (lg n - h * lg k) (min (√(lg k * lg n)) (lg k ^ 2 / lg (lg k)))

private lemma min_gain {K N R L t : ℝ} (hK : 8 ≤ K) (ht : t ≤ 3)
    (hR : K / 2 ≤ R) (hRK : R ≤ K) (hRL : R ≤ L)
    (hN : 0 ≤ N) (hgap : N - t * K ≤ L - R) :
    min (N - t * K) (min (√(K * N)) (K ^ 2 / lg K)) / 4 ≤
      min (L - R) (min (√(R * L)) (R ^ 2 / lg R)) := by
  have hR0 : 0 < R := by linarith
  have hK0 : 0 < K := by linarith
  have hL0 : 0 < L := by linarith
  have hL : N / 6 ≤ L := by nlinarith
  have hprod : K * N / 16 ≤ R * L := by
    nlinarith [mul_le_mul hR hL (by positivity) hR0.le]
  have hs : √(K * N) / 4 ≤ √(R * L) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [div_pow, sq_sqrt (by positivity)]
    norm_num
    exact hprod
  have hlog : 0 < lg R := lt_of_lt_of_le zero_lt_one (lg_ge_one (by linarith))
  have hq : K ^ 2 / lg K / 4 ≤ R ^ 2 / lg R := by
    rw [div_right_comm]
    exact div_le_div₀ (sq_nonneg R) (by nlinarith) hlog (lg_mono hR0 hRK)
  refine le_min ?_ (le_min ?_ ?_)
  · have hm := min_le_left (N - t * K) (min (√(K * N)) (K ^ 2 / lg K))
    linarith
  · exact le_trans (div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)) hs
  · exact le_trans (div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)) hq

variable {k n r m h p : ℕ}

/-- A packet occupying at most a 1/p fraction of the word loses at most
a factor four in the exponent when its width is within a factor 16 of k. -/
theorem gain_transfer (hk : 256 ≤ k) (hr : r ≤ k) (hkr : k ≤ 16 * r)
    (hm : r ≤ m) (hn : 1 ≤ n) (hh : h ≤ 3) (hvol : n * r ≤ m * k ^ h) :
    gain h k n / 4 ≤ gain 1 r m := by
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hK : 8 ≤ lg k := by
    have e := lg_mono (by norm_num : (0 : ℝ) < 2 ^ 8)
      (show (2 : ℝ) ^ 8 ≤ k by exact_mod_cast hk)
    rw [lg, logb_pow, show logb 2 2 = 1 from lg_two] at e
    norm_num at e
    exact e
  have hR : lg k / 2 ≤ lg r := by
    have e := lg_mono hk0 (show (k : ℝ) ≤ 2 ^ 4 * r by exact_mod_cast hkr)
    rw [lg, logb_mul (by norm_num) hr0.ne', logb_pow, show logb 2 2 = 1 from lg_two] at e
    norm_num at e
    unfold lg at *
    linarith
  have he := lg_mono (mul_pos hn0 hr0)
    (show (n : ℝ) * r ≤ m * (k : ℝ) ^ h by exact_mod_cast hvol)
  rw [lg, logb_mul hn0.ne' hr0.ne', logb_mul hm0.ne' (by positivity), logb_pow] at he
  have hN : 0 ≤ lg n := by
    simpa [lg] using lg_mono zero_lt_one (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  unfold gain
  rw [Nat.cast_one, one_mul]
  exact min_gain hK (by exact_mod_cast hh) hR (lg_mono hr0 (by exact_mod_cast hr))
    (lg_mono hr0 (by exact_mod_cast hm)) hN (by unfold lg; linarith)

/-- Rescale the full lower bound, including its leading square root and
the constant of the operational adversary theorem. -/
theorem scale_packet {v c : ℝ} (hc : 0 ≤ c) (hk : 256 ≤ k)
    (hr : r ≤ k) (hkr : k ≤ 16 * r) (hm : r ≤ m)
    (hn : 1 ≤ n) (hh : h ≤ 3) (hv : n ≤ 2 * m * p)
    (hlo : 2 * p * r ≤ k ^ h) (hhi : k ^ h ≤ 1728 * p * r)
    (hadv : c * √((m : ℝ) * r) * (2 : ℝ) ^ (c * gain 1 r m) ≤ v) :
    c / 20000 * √((n : ℝ) * k ^ h) * (2 : ℝ) ^ (c / 4 * gain h k n) ≤
      7 / 1376 * (p * v) := by
  have hvol : n * r ≤ m * k ^ h := by
    calc
      _ ≤ 2 * m * p * r := Nat.mul_le_mul_right _ hv
      _ = m * (2 * p * r) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hlo
  have hg := gain_transfer hk hr hkr hm hn hh hvol
  have he : (2 : ℝ) ^ (c / 4 * gain h k n) ≤ (2 : ℝ) ^ (c * gain 1 r m) :=
    rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hsq : n * k ^ h ≤ 4096 * p ^ 2 * (m * r) := by
    calc
      _ ≤ 2 * m * p * (1728 * p * r) := Nat.mul_le_mul hv hhi
      _ = 3456 * p ^ 2 * (m * r) := by ring
      _ ≤ _ := by gcongr; norm_num
  have hs : √((n : ℝ) * k ^ h) ≤ 64 * p * √((m : ℝ) * r) := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (by positivity), mul_pow]
    norm_num
    exact_mod_cast hsq
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hs
    (div_nonneg hc (by norm_num))) he (by positivity) (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hadv (by positivity)) (by norm_num))
  have ht : 0 ≤ c * p * √((m : ℝ) * r) * (2 : ℝ) ^ (c * gain 1 r m) := by positivity
  linarith

end MonoidProduct.Tropical.LongProduct
