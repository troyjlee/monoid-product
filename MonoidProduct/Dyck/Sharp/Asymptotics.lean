import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-!
# Choosing parameters in the Dyck lower bounds

These inequalities apply pointwise to a lower bound `q` for the relevant
height and length. This allows the same optimization for the sign language
and the product of pairs. Evenness of the sign length enters when supplying
the discrete estimates.
-/

namespace MonoidProduct.DyckSharp

variable {h n : ℕ} {c C q : ℝ}

/-- The exponent of the length term strictly exceeds a quarter. -/
theorem eta_gt_quarter : (1 : ℝ) / 4 < Real.logb 187 4 := by
  apply (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 187) (by norm_num)).2
  have h : (187 : ℝ) < 4 ^ (4 : ℕ) := by norm_num
  have he := Real.rpow_lt_rpow (by norm_num) h (by norm_num : 0 < ((4 : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at he
  simpa using he

private theorem choose_level {b w : ℕ} (hb : 1 < b) (hw : 0 < w) (hn : w ≤ n) :
    ∃ l : ℕ, w * b ^ l ≤ n ∧ n < w * b ^ (l + 1) := by
  have hn' : n / w ≠ 0 := (Nat.div_pos hn hw).ne'
  refine ⟨Nat.log b (n / w), ?_, ?_⟩
  · rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hw).mp (Nat.pow_log_le_self _ hn')
  · rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_pow_succ_log_self hb _)

private theorem sharp_height {l : ℕ} (hh : h ≤ 8 * (l + 1)) :
    (2 : ℝ) ^ ((h : ℝ) / 4) ≤ 16 * 4 ^ l := by
  have hh' : (h : ℝ) ≤ 8 * ((l : ℝ) + 1) := by exact_mod_cast hh
  calc
    _ ≤ (2 : ℝ) ^ (((2 * (l + 2) : ℕ) : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith
    _ = _ := by rw [Real.rpow_natCast, pow_mul, pow_add]; norm_num; ring

private theorem sharp_length {l : ℕ} (hn : n < 2 * 187 ^ (l + 1)) :
    (n : ℝ) ^ Real.logb 187 4 ≤ 16 * 4 ^ l := by
  have hn' : n ≤ 187 ^ (l + 2) := by
    rw [pow_succ' 187 (l + 1)]
    omega
  calc
    _ ≤ ((187 : ℝ) ^ (l + 2)) ^ Real.logb 187 4 :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn')
        (by linarith [eta_gt_quarter])
    _ = _ := by
      rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), pow_add]
      ring

/-- Optimize the discrete lower bound at arity `187`. The two constraints on
the number of levels yield the minimum of the height and length terms. -/
theorem sharp_bound (hc : 0 < c) (hh : 1 ≤ h) (hn : 2 ≤ n)
    (hs : ∀ l : ℕ, 2 * 187 ^ l ≤ n → 8 * l + 1 ≤ h → c * 4 ^ l * Real.sqrt n ≤ q) :
    c / 16 * min ((2 : ℝ) ^ ((h : ℝ) / 4)) ((n : ℝ) ^ Real.logb 187 4) * Real.sqrt n ≤ q := by
  obtain ⟨t, ht, ht'⟩ := choose_level (by decide : 1 < 187) (by decide) hn
  let l := min t ((h - 1) / 8)
  have htl : 2 * 187 ^ l ≤ n :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (min_le_left _ _))).trans ht
  have hhl : 8 * l + 1 ≤ h := by unfold l; omega
  have hmin : min ((2 : ℝ) ^ ((h : ℝ) / 4)) ((n : ℝ) ^ Real.logb 187 4) ≤
      16 * 4 ^ l := by
    rcases le_total t ((h - 1) / 8) with hle | hle
    · rw [show l = t from min_eq_left hle]
      exact (min_le_right _ _).trans (sharp_length ht')
    · exact (min_le_left _ _).trans (sharp_height (by unfold l; omega))
  refine le_trans ?_ (hs l htl hhl)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ c / 16)).trans_eq (by ring)

/-- Pairing signs doubles the height parameter in the exponential term. -/
theorem paired_sharp_bound (hc : 0 < c)
    (hs : c * min ((2 : ℝ) ^ (((2 * h + 1 : ℕ) : ℝ) / 4))
      (((2 * n : ℕ) : ℝ) ^ Real.logb 187 4) * Real.sqrt (2 * n : ℕ) ≤ q) :
    c * min ((2 : ℝ) ^ ((h : ℝ) / 2)) ((n : ℝ) ^ Real.logb 187 4) * Real.sqrt n ≤ q := by
  have he : 0 ≤ Real.logb 187 4 := by linarith [eta_gt_quarter]
  have hn : (n : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 2 * n by omega)
  refine le_trans ?_ hs
  apply mul_le_mul _ (Real.sqrt_le_sqrt hn) (Real.sqrt_nonneg _) (by positivity)
  apply mul_le_mul_of_nonneg_left _ hc.le
  refine min_le_min (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hn he)
  push_cast
  linarith

/-! ## Width and depth for the linear lower bound -/

private theorem log_ge_one (hn : 2 ≤ n) : 1 ≤ Real.logb 2 n := by
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)

private theorem choose_width {L : ℝ} (hL : 1 ≤ L) (hh : 96 * L ≤ (h : ℝ)) :
    ∃ W : ℕ, 2 ≤ W ∧ 48 * (W : ℝ) * L ≤ h ∧ (h : ℝ) ≤ 96 * W * L := by
  let x := (h : ℝ) / (48 * L)
  let W := ⌊x⌋₊
  have hL' : 0 < 48 * L := by linarith
  have hx : 2 ≤ x := (le_div_iff₀ hL').mpr (by linarith)
  have hW : 2 ≤ W := Nat.le_floor (by push_cast; exact hx)
  refine ⟨W, hW, ?_, ?_⟩
  · have h1 : (W : ℝ) ≤ x := Nat.floor_le (by linarith : 0 ≤ x)
    linarith [(le_div_iff₀ hL').mp h1]
  · have hw : (2 : ℝ) ≤ W := by exact_mod_cast hW
    have h2 : x ≤ 2 * W := (Nat.lt_floor_add_one x).le.trans
      (by change (W : ℝ) + 1 ≤ 2 * W; linarith)
    linarith [(div_le_iff₀ hL').mp h2]

private theorem smooth_params (hn : 2 ≤ n) (hle : h ≤ n)
    (hh : 96 * Real.logb 2 n ≤ (h : ℝ)) :
    ∃ W l : ℕ, 2 ≤ W ∧ 32 * W * 2 ^ l ≤ n ∧ 16 * W * (l + 2) ≤ h ∧
      n ≤ 64 * W * 2 ^ l ∧ (l : ℝ) ≤ Real.logb 2 n ∧
      (h : ℝ) ≤ 96 * W * Real.logb 2 n := by
  have hL := log_ge_one hn
  obtain ⟨W, hw, hw₁, hw₂⟩ := choose_width hL hh
  have hfit : 32 * W ≤ n := by
    have h' : (32 : ℝ) * W ≤ h := by
      nlinarith [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg W : (0 : ℝ) ≤ W)]
    exact (show 32 * W ≤ h by exact_mod_cast h').trans hle
  obtain ⟨l, hl, hl'⟩ := choose_level (by decide : 1 < 2) (by omega) hfit
  have hlr : (l : ℝ) ≤ Real.logb 2 n := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.le_mul_of_pos_left _ (by omega : 0 < 32 * W)).trans hl
  refine ⟨W, l, hw, hl, ?_, ?_, hlr, hw₂⟩
  · have h' : 16 * (W : ℝ) * ((l : ℝ) + 2) ≤ h := by
      have ht : (l : ℝ) + 2 ≤ 3 * Real.logb 2 n := by linarith
      linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg W : (0 : ℝ) ≤ W)]
    exact_mod_cast h'
  · exact hl'.le.trans_eq (by rw [pow_succ]; ring)

private theorem smooth_decay {L u w a : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hu : 0 < u) (hw : 0 < w) (ha : a ≤ L) (hh : u ≤ 96 * w * L) :
    C * a / w ^ 2 ≤ 10000 * (C + 1) * L ^ 3 / u ^ 2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ C * L * (96 * w * L) ^ 2 := by gcongr
    _ = 9216 * C * L ^ 3 * w ^ 2 := by ring
    _ ≤ _ := by gcongr <;> linarith

private theorem short_height {L u : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hu : 0 < u) (hh : u ≤ 96 * L) :
    L ≤ 10000 * (C + 1) * L ^ 3 / u ^ 2 := by
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ L * (96 * L) ^ 2 := by gcongr
    _ = 9216 * L ^ 3 := by ring
    _ ≤ _ := by gcongr; linarith

private theorem from_floor {D : ℝ} (hc : 0 < c) (hn : 2 ≤ n)
    (hf : c * Real.sqrt n ≤ q) (h : (n : ℝ) * Real.exp (-D) ≤ 64) :
    c / 64 * (n : ℝ) * Real.exp (-D) ≤ q := by
  have hr : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr
    (by exact_mod_cast (show 1 ≤ n by omega))
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c / 64)).trans
    ((show c / 64 * 64 = c by ring).le.trans ((le_mul_of_one_le_right hc.le hr).trans hf))

private theorem from_level {W l : ℕ} {D : ℝ} (hc : 0 < c)
    (hn : n ≤ 64 * W * 2 ^ l) (hD : C * (l : ℝ) / (W : ℝ) ^ 2 ≤ D)
    (hs : c * (W : ℝ) * 2 ^ l * Real.exp (-C * (l : ℝ) / (W : ℝ) ^ 2) ≤ q) :
    c / 64 * (n : ℝ) * Real.exp (-D) ≤ q := by
  refine le_trans ?_ hs
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · have hn' : (n : ℝ) ≤ 64 * W * 2 ^ l := by exact_mod_cast hn
    exact (mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ c / 64)).trans_eq (by ring)
  · rw [neg_mul, neg_div]
    exact Real.exp_le_exp.mpr (neg_le_neg hD)

/-- The optimized width estimate for every positive height and length at least two.
The square-root estimate covers short words and heights below `96 log₂ n`. -/
theorem smooth_bound (hc : 0 < c) (hC : 0 ≤ C) (hh : 1 ≤ h) (hn : 2 ≤ n)
    (hf : c * Real.sqrt n ≤ q)
    (hs : ∀ W l : ℕ, 2 ≤ W → 32 * W * 2 ^ l ≤ n → 16 * W * (l + 2) ≤ h →
      c * (W : ℝ) * 2 ^ l * Real.exp (-C * (l : ℝ) / (W : ℝ) ^ 2) ≤ q) :
    c / 64 * (n : ℝ) *
      Real.exp (-(10000 * (C + 1)) * Real.logb 2 n ^ 3 / (h : ℝ) ^ 2) ≤ q := by
  rw [neg_mul, neg_div]
  let L := Real.logb 2 n
  let D := 10000 * (C + 1) * L ^ 3 / (h : ℝ) ^ 2
  have hL : 0 ≤ L := le_trans zero_le_one (log_ge_one hn)
  have hD : 0 ≤ D := by unfold D; positivity
  rcases lt_or_ge n 64 with hsmall | hlarge
  · apply from_floor hc hn hf
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hD))).trans (by exact_mod_cast hsmall.le)
  rcases le_total n h with hhigh | hle
  · let W := n / 32
    have hw : 2 ≤ W := by unfold W; omega
    have hfit : 32 * W * 2 ^ 0 ≤ n := by unfold W; omega
    have hgt : 16 * W * (0 + 2) ≤ h := by omega
    refine from_level hc (by unfold W; omega) ?_ (hs W 0 hw hfit hgt)
    simpa using hD
  rcases le_total (h : ℝ) (96 * L) with hlow | hcentral
  · apply from_floor hc hn hf
    have hlog : Real.log n ≤ D := by
      have he : L * Real.log 2 = Real.log n :=
        div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
      exact he.ge.trans ((mul_le_of_le_one_right hL (by linarith [Real.log_two_lt_d9])).trans
        (short_height hC hL (by positivity) hlow))
    calc
      _ = Real.exp (Real.log n + -D) := by rw [Real.exp_add, Real.exp_log (by positivity)]
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      _ ≤ (64 : ℝ) := by norm_num
  obtain ⟨W, l, hw, hfit, hgt, hsize, hl, hw'⟩ := smooth_params hn hle hcentral
  exact from_level hc hsize (smooth_decay hC hL (by positivity) (by positivity) hl hw')
    (hs W l hw hfit hgt)

/-! ## Pairing and consequences of the optimized estimate -/

/-- Pair the signs, retaining the `h + 1` and `log₂(2n)` form that includes
height zero and product length one. -/
theorem paired_smooth_bound (hc : 0 < c) (hC : 0 ≤ C)
    (hs : c * ((2 * n : ℕ) : ℝ) * Real.exp
      (-C * Real.logb 2 (2 * n : ℕ) ^ 3 / ((↑(2 * h + 1 : ℕ) : ℝ) ^ 2)) ≤ q) :
    c * (n : ℝ) * Real.exp
      (-C * Real.logb 2 (2 * n : ℕ) ^ 3 / ((h : ℝ) + 1) ^ 2) ≤ q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hs
  have hL : 0 ≤ Real.logb 2 (2 * n : ℕ) := zero_le_one.trans (log_ge_one (by omega))
  refine le_trans ?_ hs
  apply mul_le_mul _ (Real.exp_le_exp.mpr _) (Real.exp_pos _).le (by positivity)
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show n ≤ 2 * n by omega)) hc.le
  · rw [neg_mul, neg_div, neg_div]
    apply neg_le_neg
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith

/-- At positive height and length at least two, the paired bound has
the same form as for the language, with an eightfold change in the exponent. -/
theorem paired_smooth_simple (hc : 0 < c) (hC : 0 ≤ C) (hh : 1 ≤ h) (hn : 2 ≤ n)
    (hs : c * ((2 * n : ℕ) : ℝ) * Real.exp
      (-C * Real.logb 2 (2 * n : ℕ) ^ 3 / ((↑(2 * h + 1 : ℕ) : ℝ) ^ 2)) ≤ q) :
    c * (n : ℝ) * Real.exp (-(8 * C) * Real.logb 2 n ^ 3 / (h : ℝ) ^ 2) ≤ q := by
  have hL : 0 ≤ Real.logb 2 (2 * n : ℕ) := zero_le_one.trans (log_ge_one (by omega))
  have hL' : Real.logb 2 (2 * n : ℕ) ≤ 2 * Real.logb 2 n := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one (by norm_num)]
    linarith [log_ge_one hn]
  have hLn : 0 ≤ Real.logb 2 n := zero_le_one.trans (log_ge_one hn)
  refine le_trans ?_ (paired_smooth_bound hc hC hs)
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
  rw [neg_mul, neg_mul, neg_div, neg_div]
  apply neg_le_neg
  calc
    _ ≤ C * (2 * Real.logb 2 n) ^ 3 / (h : ℝ) ^ 2 := by gcongr; linarith
    _ = _ := by ring

/-- Any fixed positive multiple of `(log₂ n)^(3/2)` in the height
suffices for a linear lower bound. -/
theorem linear_bound {A : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hA : 0 < A)
    (hh : 1 ≤ h) (hn : 2 ≤ n)
    (hheight : A * Real.logb 2 n ^ (3 / 2 : ℝ) ≤ h)
    (hs : c * (n : ℝ) * Real.exp (-C * Real.logb 2 n ^ 3 / (h : ℝ) ^ 2) ≤ q) :
    c * Real.exp (-C / A ^ 2) * (n : ℝ) ≤ q := by
  have hL : 0 ≤ Real.logb 2 n := zero_le_one.trans (log_ge_one hn)
  have hsq := pow_le_pow_left₀ (by positivity) hheight 2
  rw [mul_pow, ← Real.rpow_mul_natCast hL, show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 3 by norm_num,
    show Real.logb 2 n ^ (3 : ℝ) = Real.logb 2 n ^ (3 : ℕ) by norm_num] at hsq
  refine le_trans ?_ hs
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
  rw [neg_mul, neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hsq hC]

/-- For any `ε > 0`, height `sqrt (2C/ε) * log₂ n` suffices for
the lower bound `c * n^(1-ε)`. -/
theorem near_linear_bound {ε : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hε : 0 < ε)
    (hh : 1 ≤ h) (hn : 2 ≤ n)
    (hheight : Real.sqrt (2 * C / ε) * Real.logb 2 n ≤ h)
    (hs : c * (n : ℝ) * Real.exp (-C * Real.logb 2 n ^ 3 / (h : ℝ) ^ 2) ≤ q) :
    c * (n : ℝ) ^ (1 - ε) ≤ q := by
  have hL : 0 ≤ Real.logb 2 n := zero_le_one.trans (log_ge_one hn)
  have hlog : Real.logb 2 n / 2 ≤ Real.log n := by
    have he : Real.logb 2 n * Real.log 2 = Real.log n :=
      div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    nlinarith [Real.log_two_gt_d9]
  have hsq := pow_le_pow_left₀ (by positivity) hheight 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have he : C * Real.logb 2 n ^ 3 / (h : ℝ) ^ 2 ≤ ε * Real.log n := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ = (ε * (Real.logb 2 n / 2)) * (2 * C / ε * Real.logb 2 n ^ 2) := by
        field_simp
      _ ≤ _ := by gcongr
  refine le_trans ?_ hs
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < n),
    show Real.log n * (1 - ε) = Real.log n + -(ε * Real.log n) by ring,
    Real.exp_add, Real.exp_log (by positivity), ← mul_assoc, neg_mul, neg_div]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg he)) (by positivity)

end MonoidProduct.DyckSharp
