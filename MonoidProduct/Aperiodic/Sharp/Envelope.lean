import MonoidProduct.Aperiodic.Sharp.Applications
import MonoidProduct.Quantum.EnvelopeDisplays

set_option linter.style.header false

/-!
# The sharp worst-case envelope for aperiodic products

At size budget `N` and length `n`, the base-two logarithm of the overhead
over square-root cost has order `min (N ^ (1/3)) (log₂ n)` once both
parameters are sufficiently large. The lower bound uses the existing
Dyck estimate at a smaller size budget when the word is short.
-/

namespace MonoidProduct.Sharp

variable {K N n : ℕ}

/-- The capped upper bound holds uniformly over all admissible monoids. -/
theorem envelope_upper (H : IdealEstimate K) (hN : 1 ≤ N) (n : ℕ) :
    aperiodicEnvelope N n ≤ upper K N n := by
  refine csSup_le (envelopeSet_nonempty hN n) ?_
  rintro q ⟨M, _, _, _, _, hM, rfl⟩
  refine (qQuery_bound (M := M) (n := n) H).trans (min_le_min le_rfl ?_)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hM) (by norm_num))
    (by unfold exponentConst; positivity)

/-- The smaller of the cube root of the size budget and the binary logarithm of the length. -/
noncomputable def envelopeScale (N n : ℕ) : ℝ :=
  min ((N : ℝ) ^ (1 / 3 : ℝ)) (Real.logb 2 n)

private theorem enlarge_budget {s : ℕ} (hs : 1 ≤ s) (h : s ≤ N) (n : ℕ) :
    aperiodicEnvelope s n ≤ aperiodicEnvelope N n := by
  refine csSup_le (envelopeSet_nonempty hs n) ?_
  rintro q ⟨M, _, _, _, _, hM, rfl⟩
  exact le_aperiodicEnvelope (hM.trans h)

private theorem round_log (hn : 2 ^ 2048 ≤ n) :
    ∃ t : ℕ, 512 ≤ t ∧ Real.logb 2 n / 4 ≤ (t : ℝ) ∧
      (t : ℝ) ≤ Real.log ((n : ℝ) + 2) / 2 := by
  have hn' : (0 : ℝ) < n := by
    exact_mod_cast lt_of_lt_of_le (pow_pos (by decide : 0 < (2 : ℕ)) _) hn
  let L := Real.logb 2 n
  have hL : 2048 ≤ L := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hn').2
    rw [show (2048 : ℝ) = ((2048 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hn
  have hceil := Nat.le_ceil (L / 4)
  refine ⟨⌈L / 4⌉₊, ?_, hceil, ?_⟩
  · exact_mod_cast (show (512 : ℝ) ≤ (⌈L / 4⌉₊ : ℝ) by linarith)
  have hlog : L * Real.log 2 = Real.log n :=
    div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hlog' : L * (2 / 3) ≤ Real.log n := by
    rw [← hlog]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by linarith)
  have hm := Real.log_le_log hn' (by linarith : (n : ℝ) ≤ n + 2)
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ L / 4)]

/-- The Dyck witnesses at size budget `min N ⌈log₂(n) / 4⌉³` give this
lower bound with no restriction on the relative growth of `N` and `n`. -/
theorem envelope_lower (hN : 2 ^ 27 ≤ N) (hn : 2 ^ 2048 ≤ n) :
    Real.sqrt n * (2 : ℝ) ^ (envelopeScale N n / 160) ≤ aperiodicEnvelope N n := by
  obtain ⟨t, ht, hl, hu⟩ := round_log hn
  let s := min N (t ^ 3)
  have hs : 2 ^ 27 ≤ s :=
    le_min hN ((by norm_num : (2 : ℕ) ^ 27 ≤ 512 ^ 3).trans (Nat.pow_le_pow_left ht _))
  have hreg : (s : ℝ) ≤ Real.log ((n : ℝ) + 2) ^ 3 / 8 := by
    calc
      (s : ℝ) ≤ (t : ℝ) ^ 3 := by exact_mod_cast (min_le_right N (t ^ 3))
      _ ≤ (Real.log ((n : ℝ) + 2) / 2) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hu _
      _ = _ := by ring
  have h := (envD_aperiodicEnvelope_lower_paper hs hreg).trans
    (enlarge_budget (by omega) (min_le_left N (t ^ 3)) n)
  refine le_trans ?_ h
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold envelopeScale s
  rcases le_total N (t ^ 3) with hNt | htN
  · rw [min_eq_left hNt]
    have hr : 0 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by positivity
    linarith [min_le_left ((N : ℝ) ^ (1 / 3 : ℝ)) (Real.logb 2 n)]
  · have htroot : ((↑(t ^ 3 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) = t := by
      rw [Nat.cast_pow, show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by norm_num)
    rw [min_eq_right htN, htroot]
    linarith [min_le_right ((N : ℝ) ^ (1 / 3 : ℝ)) (Real.logb 2 n)]

private theorem upper_scale (hn : 1 ≤ n) :
    upper K N n ≤ Real.sqrt n * (2 : ℝ) ^ (exponentConst K * envelopeScale N n) := by
  unfold upper envelopeScale
  rcases le_total ((N : ℝ) ^ (1 / 3 : ℝ)) (Real.logb 2 n) with h | h
  · rw [min_eq_left h, mul_comm (Real.sqrt _)]
    exact min_le_right _ _
  rw [min_eq_right h]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (1 : ℝ) < 2 := by norm_num
  refine le_trans (min_le_left _ _) ?_
  calc
    (n : ℝ) ≤ Real.sqrt n * n := le_mul_of_one_le_left
      (Nat.cast_nonneg _) (Real.one_le_sqrt.mpr hn')
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      apply (Real.logb_le_iff_le_rpow h₂ (by linarith : (0 : ℝ) < n)).1
      apply le_mul_of_one_le_left (Real.logb_nonneg h₂ hn')
      unfold exponentConst
      linarith [Nat.cast_nonneg (α := ℝ) K]

/-- Uniform matching exponents once both parameters are large. -/
theorem envelope_bounds (H : IdealEstimate K) (hN : 2 ^ 27 ≤ N) (hn : 2 ^ 2048 ≤ n) :
    Real.sqrt n * (2 : ℝ) ^ (envelopeScale N n / 160) ≤ aperiodicEnvelope N n ∧
    aperiodicEnvelope N n ≤ Real.sqrt n * (2 : ℝ) ^ (exponentConst K * envelopeScale N n) :=
  ⟨envelope_lower hN hn, (envelope_upper H (by omega) n).trans
    (upper_scale ((Nat.one_le_pow _ _ (by decide)).trans hn))⟩

/-- The logarithm of the worst-case overhead over square-root cost is
within absolute factors of `min (N ^ (1/3)) (log₂ n)`. -/
theorem envelope_log_bounds (H : IdealEstimate K) (hN : 2 ^ 27 ≤ N) (hn : 2 ^ 2048 ≤ n) :
    envelopeScale N n / 160 ≤ Real.logb 2 (aperiodicEnvelope N n / Real.sqrt n) ∧
    Real.logb 2 (aperiodicEnvelope N n / Real.sqrt n) ≤ exponentConst K * envelopeScale N n := by
  obtain ⟨hl, hu⟩ := envelope_bounds H hN hn
  have hn' : 0 < n := lt_of_lt_of_le (pow_pos (by decide : 0 < (2 : ℕ)) _) hn
  have hs : 0 < Real.sqrt n := by positivity
  have hw : 0 < aperiodicEnvelope N n / Real.sqrt n :=
    div_pos (lt_of_lt_of_le (by positivity) hl) hs
  have h₂ : (1 : ℝ) < 2 := by norm_num
  rw [Real.le_logb_iff_rpow_le h₂ hw, Real.logb_le_iff_le_rpow h₂ hw,
    le_div_iff₀ hs, div_le_iff₀ hs]
  exact ⟨(mul_comm _ _).le.trans hl, hu.trans (mul_comm _ _).le⟩

end MonoidProduct.Sharp
