/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Dyck.M2.ScalarThresholdSchedule
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exponent and dyadic-sum arithmetic of the source sampler

This file proves the real-number estimates in the proof of `lem:sampler` of the Jones
manuscript. Fix the level exponents `0 ≤ θ < 1/2` and `δ > 0`, and put
`α = 1/4 - θ/2`, `β = 1/4 + θ/2 = 1/2 - α`, `γ = min (α, δ/2)` (`eq:exponentdefinitions`).
The manuscript's logarithmic factor is `ellog x = 1 + log (x + 2)`, and
`h(s) = ellog s ^ d / (s + 1) ^ γ`. The allowance cost is `A_W = b ^ β (k (k + W)) ^ (1/4)`.

* `threshold_cost_eq`: the detector cost `eq:threshold` is the square root of the two opposite
  loads.
* `isolated_cap_le`: the isolated finder cap `eq:isolatedcap`.
* `stage_density_bound`, `scale_work_sum_le`: the expected work of all scale-estimation stages
  is at most `K A_W ellog b ^ c h(s)` (`eq:oneguesswork`).
* `premature_sum_le`: stopping too early, the finder cap times `eq:premature` sums to at most
  `K ellog b ^ c ellog s ^ c (s + 1) ^ (-α)`.
* `guessWeight`, `first_adequate_guess`, `guess_cost_le`: the public volume guesses
  `W_j = 2 ^ j k` with probabilities proportional to `2 ^ (-j/4)`.
* `dense_branch_le`, `dense_empty_eq`, `empty_charge_le`: the dense branch and the EMPTY charge.
* `central_isolation_mass`, `volume_loss_le`: the constant isolation mass on a good scale.
* `ratio_negative`, `ratio_positive`: `eq:ratio-negative` and `eq:ratio-positive` from the raw
  bounds `eq:rawsimultaneous`.

Every existential constant depends only on the fixed exponents and logarithm powers, never on
`b`, `s`, `k`, the number of stages or the input.
-/

namespace MonoidProduct.Jones.SamplerBudget

open scoped BigOperators

/-- The manuscript's logarithmic factor `ellog x = 1 + log (x + 2)`. -/
noncomputable def ellog (x : ℝ) : ℝ := 1 + Real.log (x + 2)

/-- `α = 1/4 - θ/2`. -/
noncomputable def alpha (θ : ℝ) : ℝ := 1 / 4 - θ / 2

/-- `β = 1/4 + θ/2`. -/
noncomputable def beta (θ : ℝ) : ℝ := 1 / 4 + θ / 2

/-- `γ = min (α, δ/2)`. -/
noncomputable def gamma (θ δ : ℝ) : ℝ := min (alpha θ) (δ / 2)

/-- The decay factor `h(s) = ellog s ^ d / (s + 1) ^ γ`. -/
noncomputable def decay (d : ℕ) (γ s : ℝ) : ℝ := ellog s ^ d / (s + 1) ^ γ

/-- The allowance cost `A_W = b ^ β (k (k + W)) ^ (1/4)`. -/
noncomputable def allowanceCost (θ b k W : ℝ) : ℝ := b ^ beta θ * (k * (k + W)) ^ (1 / 4 : ℝ)

/-- The probability of the public volume guess `W_j = 2 ^ j k` among `j < J`: proportional
to `2 ^ (-j/4)`. -/
noncomputable def guessWeight (J j : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(j : ℝ) / 4) / ∑ i ∈ Finset.range J, (2 : ℝ) ^ (-(i : ℝ) / 4)

theorem one_le_ellog {x : ℝ} (hx : 0 ≤ x) : 1 ≤ ellog x := by
  unfold ellog
  have : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith)
  linarith

theorem ellog_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : ellog x ≤ ellog y := by
  unfold ellog
  have := Real.log_le_log (by linarith) (by linarith : x + 2 ≤ y + 2)
  linarith

/-- Powers of `log (x y + 2)` split between powers of `log (x + 2)` and `log (y + 2)`. -/
theorem ellog_mul_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ellog (x * y) ≤ ellog x * ellog y := by
  unfold ellog
  have h1 : Real.log (x * y + 2) ≤ Real.log (x + 2) + Real.log (y + 2) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h2 : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith)
  have h3 : 0 ≤ Real.log (y + 2) := Real.log_nonneg (by linarith)
  nlinarith [mul_nonneg h2 h3]

theorem alpha_pos {θ : ℝ} (hθ : θ < 1 / 2) : 0 < alpha θ := by
  unfold alpha; linarith

theorem beta_eq (θ : ℝ) : beta θ = 1 / 2 - alpha θ := by
  unfold alpha beta; ring

theorem alpha_add_beta (θ : ℝ) : alpha θ + beta θ = 1 / 2 := by
  unfold alpha beta; ring

theorem gamma_pos {θ δ : ℝ} (hθ : θ < 1 / 2) (hδ : 0 < δ) : 0 < gamma θ δ := by
  unfold gamma
  exact lt_min (alpha_pos hθ) (by linarith)

theorem le_beta {θ : ℝ} (hθ : θ ≤ 1 / 2) : θ ≤ beta θ := by
  unfold beta; linarith

theorem alpha_le_quarter {θ : ℝ} (hθ : 0 ≤ θ) : alpha θ ≤ 1 / 4 := by
  unfold alpha; linarith

/-- `eq:threshold`: the detector cost is the square root of the product of the negative load
`(b B) ^ θ sqrt ((k + W) / B)` and the positive load `sqrt (b k) / R ^ δ`. -/
theorem threshold_cost_eq {θ δ b B k W R : ℝ} (hb : 0 < b) (hB : 0 < B) (hk : 0 < k)
    (hW : 0 ≤ W) (hR : 0 < R) :
    Real.sqrt ((b * B) ^ θ * Real.sqrt ((k + W) / B) * (Real.sqrt (b * k) / R ^ δ)) =
      allowanceCost θ b k W * B ^ (-alpha θ) * R ^ (-(δ / 2)) := by
  have hkW : 0 < k + W := by linarith
  unfold allowanceCost
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos hb, Real.rpow_def_of_pos (mul_pos hk hkW), Real.rpow_def_of_pos hB,
    Real.rpow_def_of_pos hR, Real.rpow_def_of_pos hR, Real.rpow_def_of_pos (mul_pos hb hB),
    Real.rpow_def_of_pos (div_pos hkW hB), Real.rpow_def_of_pos (mul_pos hb hk),
    ← Real.exp_sub]
  simp only [← Real.exp_add]
  congr 1
  rw [Real.log_mul hb.ne' hB.ne', Real.log_div hkW.ne' hB.ne', Real.log_mul hb.ne' hk.ne',
    Real.log_mul hk.ne' hkW.ne']
  unfold alpha beta
  ring

/-- `eq:isolatedcap`: on a host of length `L ≤ C b k`, the isolated finder cap at thinning
`B` is at most `C ^ (1/4) A_W B ^ (-α)`. -/
theorem isolated_cap_le {θ b B k W L C : ℝ} (hb : 0 < b) (hB : 0 < B) (hk : 0 < k)
    (hW : 0 ≤ W) (hL0 : 0 ≤ L) (hL : L ≤ C * b * k) :
    (b * B) ^ (θ / 2) * (L * (k + W) / B) ^ (1 / 4 : ℝ) ≤
      C ^ (1 / 4 : ℝ) * allowanceCost θ b k W * B ^ (-alpha θ) := by
  have hkW : 0 < k + W := by linarith
  have hC : 0 ≤ C := by nlinarith [mul_pos hb hk]
  have hexp : (b * B) ^ (θ / 2) * (b * (k * (k + W)) / B) ^ (1 / 4 : ℝ) =
      b ^ beta θ * (k * (k + W)) ^ (1 / 4 : ℝ) * B ^ (-alpha θ) := by
    rw [Real.rpow_def_of_pos (mul_pos hb hB), Real.rpow_def_of_pos (by positivity),
      Real.rpow_def_of_pos hb, Real.rpow_def_of_pos (mul_pos hk hkW), Real.rpow_def_of_pos hB]
    simp only [← Real.exp_add]
    congr 1
    rw [Real.log_div (by positivity) hB.ne', Real.log_mul hb.ne' (mul_pos hk hkW).ne',
      Real.log_mul hb.ne' hB.ne', Real.log_mul hk.ne' hkW.ne']
    unfold alpha beta
    ring
  calc (b * B) ^ (θ / 2) * (L * (k + W) / B) ^ (1 / 4 : ℝ)
      ≤ (b * B) ^ (θ / 2) * (C * (b * (k * (k + W)) / B)) ^ (1 / 4 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        rw [show C * (b * (k * (k + W)) / B) = C * b * k * (k + W) / B by ring]
        gcongr
    _ = C ^ (1 / 4 : ℝ) * ((b * B) ^ (θ / 2) * (b * (k * (k + W)) / B) ^ (1 / 4 : ℝ)) := by
        rw [Real.mul_rpow hC (by positivity)]
        ring
    _ = C ^ (1 / 4 : ℝ) * allowanceCost θ b k W * B ^ (-alpha θ) := by
        rw [hexp, allowanceCost]
        ring

/-- The common threshold of a stage with mean `μ ≥ 2` lies below `μ / 2`. -/
theorem two_pow_log_floor_le {μ : ℝ} (hμ : 2 ≤ μ) :
    (2 : ℝ) ^ Nat.log 2 ⌊μ / 2⌋₊ ≤ μ / 2 := by
  have h1 : 1 ≤ ⌊μ / 2⌋₊ := Nat.le_floor (by norm_num; linarith)
  have h2 : 2 ^ Nat.log 2 ⌊μ / 2⌋₊ ≤ ⌊μ / 2⌋₊ := Nat.pow_log_le_self 2 (by omega)
  calc (2 : ℝ) ^ Nat.log 2 ⌊μ / 2⌋₊ = ((2 ^ Nat.log 2 ⌊μ / 2⌋₊ : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (⌊μ / 2⌋₊ : ℝ) := by exact_mod_cast h2
    _ ≤ μ / 2 := Nat.floor_le (by linarith)

/-- One stage with mean `μ ≥ 2`: its Chernoff tail, cascade work and error at the threshold
`2 ^ j ≤ μ / 2`, `j = log₂ ⌊μ / 2⌋`, total at most `K ellog μ μ ^ (-δ/2)`, when `a ≥ δ / 2`. -/
theorem stage_density_bound {δ : ℝ} (hδ : 0 < δ) {a : ℕ} (ha : δ / 2 ≤ a) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ η : ℝ, 2 ≤ μ → 0 ≤ η → η ≤ 1 →
      Real.exp (-(μ / 8)) +
          ((Nat.log 2 ⌊μ / 2⌋₊ : ℝ) + 1) * ((2 : ℝ) ^ (-(δ / 2))) ^ Nat.log 2 ⌊μ / 2⌋₊ +
          η / ((2 : ℝ) ^ Nat.log 2 ⌊μ / 2⌋₊ + 1) ^ a ≤
        K * ellog μ * μ ^ (-(δ / 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨(a.factorial : ℝ) * 8 ^ a + 4 ^ a + (1 / Real.log 2 + 1) * (4 : ℝ) ^ (δ / 2),
    by positivity, ?_⟩
  intro μ η hμ hη0 hη1
  have hP1 : (2 : ℝ) ^ Nat.log 2 ⌊μ / 2⌋₊ ≤ μ / 2 := two_pow_log_floor_le hμ
  set j := Nat.log 2 ⌊μ / 2⌋₊ with hj
  have hμ0 : 0 < μ := by linarith
  have hP2 : μ / 4 < (2 : ℝ) ^ j := by
    have h1 : ⌊μ / 2⌋₊ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    have h2 : ((⌊μ / 2⌋₊ : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast h1
    have h3 := Nat.lt_floor_add_one (μ / 2)
    rw [pow_succ] at h2
    linarith
  have hE : 1 ≤ ellog μ := one_le_ellog hμ0.le
  have hlogμ : Real.log μ ≤ ellog μ := by
    unfold ellog
    have := Real.log_le_log hμ0 (by linarith : μ ≤ μ + 2)
    linarith
  have hj2 : (j : ℝ) ≤ Real.log μ / Real.log 2 := by
    rw [le_div_iff₀ hlog2, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by linarith)
  have hm : 0 < μ ^ (-(δ / 2)) := Real.rpow_pos_of_pos hμ0 _
  have hma : 1 / μ ^ a ≤ μ ^ (-(δ / 2)) := by
    rw [Real.rpow_neg hμ0.le, one_div]
    apply inv_anti₀ (Real.rpow_pos_of_pos hμ0 _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) ha
  have t1 : Real.exp (-(μ / 8)) ≤ (a.factorial : ℝ) * 8 ^ a * (1 / μ ^ a) := by
    have h := Real.pow_div_factorial_le_exp (μ / 8) (by positivity) a
    rw [Real.exp_neg]
    calc (Real.exp (μ / 8))⁻¹ ≤ ((μ / 8) ^ a / (a.factorial : ℝ))⁻¹ :=
          inv_anti₀ (by positivity) h
      _ = (a.factorial : ℝ) * 8 ^ a * (1 / μ ^ a) := by
          rw [div_pow]
          field_simp
  have t2 : ((j : ℝ) + 1) * ((2 : ℝ) ^ (-(δ / 2))) ^ j ≤
      (1 / Real.log 2 + 1) * (4 : ℝ) ^ (δ / 2) * ellog μ * μ ^ (-(δ / 2)) := by
    have e : ((2 : ℝ) ^ (-(δ / 2))) ^ j = ((2 : ℝ) ^ j) ^ (-(δ / 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    have hq : ((2 : ℝ) ^ (-(δ / 2))) ^ j ≤ (4 : ℝ) ^ (δ / 2) * μ ^ (-(δ / 2)) := by
      rw [e]
      calc ((2 : ℝ) ^ j) ^ (-(δ / 2)) ≤ (μ / 4) ^ (-(δ / 2)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hP2.le (by linarith)
        _ = (4 : ℝ) ^ (δ / 2) * μ ^ (-(δ / 2)) := by
            rw [Real.div_rpow hμ0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
            field_simp
    have hj1 : (j : ℝ) + 1 ≤ (1 / Real.log 2 + 1) * ellog μ := by
      have : Real.log μ / Real.log 2 ≤ ellog μ / Real.log 2 :=
        div_le_div_of_nonneg_right hlogμ hlog2.le
      calc (j : ℝ) + 1 ≤ ellog μ / Real.log 2 + ellog μ := by linarith
        _ = (1 / Real.log 2 + 1) * ellog μ := by ring
    calc ((j : ℝ) + 1) * ((2 : ℝ) ^ (-(δ / 2))) ^ j
        ≤ ((1 / Real.log 2 + 1) * ellog μ) * ((4 : ℝ) ^ (δ / 2) * μ ^ (-(δ / 2))) :=
          mul_le_mul hj1 hq (by positivity) (by positivity)
      _ = (1 / Real.log 2 + 1) * (4 : ℝ) ^ (δ / 2) * ellog μ * μ ^ (-(δ / 2)) := by ring
  have t3 : η / ((2 : ℝ) ^ j + 1) ^ a ≤ 4 ^ a * (1 / μ ^ a) := by
    calc η / ((2 : ℝ) ^ j + 1) ^ a ≤ 1 / (μ / 4) ^ a :=
          div_le_div₀ zero_le_one hη1 (by positivity)
            (pow_le_pow_left₀ (by positivity) (by linarith) a)
      _ = 4 ^ a * (1 / μ ^ a) := by
          rw [div_pow]
          field_simp
  have hmE : 1 / μ ^ a ≤ ellog μ * μ ^ (-(δ / 2)) :=
    hma.trans (le_mul_of_one_le_left hm.le hE)
  calc Real.exp (-(μ / 8)) + ((j : ℝ) + 1) * ((2 : ℝ) ^ (-(δ / 2))) ^ j +
        η / ((2 : ℝ) ^ j + 1) ^ a
      ≤ (a.factorial : ℝ) * 8 ^ a * (1 / μ ^ a) +
          (1 / Real.log 2 + 1) * (4 : ℝ) ^ (δ / 2) * ellog μ * μ ^ (-(δ / 2)) +
          4 ^ a * (1 / μ ^ a) := by linarith
    _ ≤ (a.factorial : ℝ) * 8 ^ a * (ellog μ * μ ^ (-(δ / 2))) +
          (1 / Real.log 2 + 1) * (4 : ℝ) ^ (δ / 2) * ellog μ * μ ^ (-(δ / 2)) +
          4 ^ a * (ellog μ * μ ^ (-(δ / 2))) := by gcongr
    _ = ((a.factorial : ℝ) * 8 ^ a + 4 ^ a + (1 / Real.log 2 + 1) * (4 : ℝ) ^ (δ / 2)) *
          ellog μ * μ ^ (-(δ / 2)) := by ring

/-- A decreasing geometric sequence, summed over the indices where it is at most `1`. -/
private theorem sum_ite_geom_dec (u : ℕ → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hu : ∀ j, 0 ≤ u j) (hstep : ∀ j, u (j + 1) = r * u j) (J : ℕ) :
    ∑ j ∈ Finset.range J, (if u j ≤ 1 then u j else 0) ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have key : ∀ n : ℕ, ∑ j ∈ Finset.range n, (if u j ≤ 1 then u j else 0) ≤
      max 0 (1 - u n) / (1 - r) := by
    intro n
    induction n with
    | zero =>
      rw [Finset.sum_range_zero]
      exact div_nonneg (le_max_left _ _) h1r.le
    | succ n ih =>
      rw [Finset.sum_range_succ, hstep]
      split_ifs with h
      · rw [max_eq_right (by linarith)] at ih
        have h2 : 0 ≤ 1 - r * u n := by nlinarith [hu n]
        rw [max_eq_right h2]
        rw [le_div_iff₀ h1r] at ih ⊢
        nlinarith
      · rw [max_eq_left (by linarith)] at ih
        rw [add_zero]
        exact ih.trans (div_le_div_of_nonneg_right (le_max_left _ _) h1r.le)
  exact (key J).trans
    (div_le_div_of_nonneg_right (max_le zero_le_one (by linarith [hu J])) h1r.le)

/-- An increasing geometric sequence, summed over the indices where it is at most `B`. -/
private theorem sum_ite_geom_inc (v : ℕ → ℝ) {R B : ℝ} (hR : 1 < R) (hB : 0 ≤ B)
    (hv : ∀ j, 0 ≤ v j) (hstep : ∀ j, v (j + 1) = R * v j) (J : ℕ) :
    ∑ j ∈ Finset.range J, (if v j ≤ B then v j else 0) ≤ R * B / (R - 1) := by
  have hR1 : 0 < R - 1 := by linarith
  have key : ∀ n : ℕ, ∑ j ∈ Finset.range n, (if v j ≤ B then v j else 0) ≤
      min (v n) (R * B) / (R - 1) := by
    intro n
    induction n with
    | zero =>
      rw [Finset.sum_range_zero]
      exact div_nonneg (le_min (hv 0) (mul_nonneg (by linarith) hB)) hR1.le
    | succ n ih =>
      rw [Finset.sum_range_succ, hstep]
      split_ifs with h
      · have h2 : R * v n ≤ R * B := mul_le_mul_of_nonneg_left h (by linarith)
        rw [min_eq_left h2]
        have ih' := ih.trans (div_le_div_of_nonneg_right (min_le_left _ _) hR1.le)
        rw [le_div_iff₀ hR1] at ih' ⊢
        nlinarith
      · rw [add_zero]
        refine ih.trans (div_le_div_of_nonneg_right ?_ hR1.le)
        exact min_le_min (by nlinarith [hv n]) le_rfl
  exact (key J).trans (div_le_div_of_nonneg_right (min_le_right _ _) hR1.le)

/-- At most `log₂ s + 1` dyadic scales lie below `s`. -/
private theorem count_dyadic_le {s : ℝ} (hs : 1 ≤ s) (J : ℕ) :
    ∑ j ∈ Finset.range J, (if (2 : ℝ) ^ j ≤ s then (1 : ℝ) else 0) ≤
      (1 / Real.log 2 + 1) * ellog s := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogs : 0 ≤ Real.log s := Real.log_nonneg hs
  set x := Real.log s / Real.log 2 with hx
  have hx0 : 0 ≤ x := div_nonneg hlogs hl2.le
  rw [← Finset.sum_filter]
  calc ∑ j ∈ Finset.range J with (2 : ℝ) ^ j ≤ s, (1 : ℝ)
      ≤ ∑ j ∈ Finset.range (⌊x⌋₊ + 1), (1 : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          rw [Finset.mem_filter] at hj
          rw [Finset.mem_range, Nat.lt_succ_iff]
          apply Nat.le_floor
          rw [hx, le_div_iff₀ hl2, ← Real.log_pow]
          exact Real.log_le_log (by positivity) hj.2
        · intros
          exact zero_le_one
    _ = (⌊x⌋₊ : ℝ) + 1 := by simp
    _ ≤ x + 1 := by linarith [Nat.floor_le hx0]
    _ ≤ (1 / Real.log 2 + 1) * ellog s := by
        have h1 : 1 ≤ ellog s := one_le_ellog (by linarith)
        have h2 : Real.log s ≤ ellog s := by
          unfold ellog
          have := Real.log_le_log (by linarith) (by linarith : s ≤ s + 2)
          linarith
        rw [hx, add_mul, one_mul, div_mul_eq_mul_div, one_mul]
        gcongr

/-- `ellog t ^ c` grows more slowly than any power of `t`. -/
private theorem ellog_pow_le_rpow {α : ℝ} (hα : 0 < α) (c : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 1 ≤ t → ellog t ^ c ≤ M * t ^ α := by
  set ε : ℝ := α / (c + 1) with hε
  have hε0 : 0 < ε := by positivity
  set L : ℝ := 1 + 3 ^ ε / ε with hL
  have hL0 : 0 < L := by positivity
  refine ⟨L ^ c, by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have h1 : ellog t ≤ L * t ^ ε := by
    unfold ellog
    have hlog : Real.log (t + 2) ≤ (t + 2) ^ ε / ε := Real.log_le_rpow_div (by linarith) hε0
    have h3 : (t + 2) ^ ε ≤ 3 ^ ε * t ^ ε := by
      rw [← Real.mul_rpow (by norm_num) ht0.le]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hε0.le
    have h4 : 1 ≤ t ^ ε := Real.one_le_rpow ht hε0.le
    have h5 : (t + 2) ^ ε / ε ≤ 3 ^ ε * t ^ ε / ε := div_le_div_of_nonneg_right h3 hε0.le
    have h6 : L * t ^ ε = t ^ ε + 3 ^ ε * t ^ ε / ε := by rw [hL]; ring
    linarith
  have h0 : 0 ≤ ellog t := by linarith [one_le_ellog ht0.le]
  have hexp : ε * c ≤ α := by
    rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc ellog t ^ c ≤ (L * t ^ ε) ^ c := pow_le_pow_left₀ h0 h1 c
    _ = L ^ c * t ^ (ε * c) := by
        rw [mul_pow, Real.rpow_mul ht0.le, Real.rpow_natCast]
    _ ≤ L ^ c * t ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht hexp) (by positivity)

/-- `s ^ (-γ) ≤ 2 ^ γ / (s + 1) ^ γ` for `s ≥ 1`. -/
private theorem rpow_neg_le_two_rpow_div {s γ : ℝ} (hs : 1 ≤ s) (hγ : 0 ≤ γ) :
    s ^ (-γ) ≤ 2 ^ γ / (s + 1) ^ γ := by
  have hs0 : 0 < s := by linarith
  rw [Real.rpow_neg hs0.le, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, ← Real.mul_rpow (by norm_num) hs0.le]
  exact Real.rpow_le_rpow (by linarith) (by linarith) hγ

/-- The Chernoff factor `exp (-(μ / 8))` is at most `a! 8 ^ a / μ ^ a`. -/
private theorem exp_neg_div_eight_le {μ : ℝ} (hμ : 0 < μ) (a : ℕ) :
    Real.exp (-(μ / 8)) ≤ (a.factorial : ℝ) * 8 ^ a / μ ^ a := by
  have h := Real.pow_div_factorial_le_exp (μ / 8) (by positivity) a
  calc Real.exp (-(μ / 8)) = (Real.exp (μ / 8))⁻¹ := Real.exp_neg _
    _ ≤ ((μ / 8) ^ a / (a.factorial : ℝ))⁻¹ := inv_anti₀ (by positivity) h
    _ = (a.factorial : ℝ) * 8 ^ a / μ ^ a := by
        rw [inv_div, div_pow, div_div_eq_mul_div]

/-- `eq:oneguesswork`: the stage at scale `2 ^ j` costs `A_W (2 ^ j) ^ (-α) ellog (b 2 ^ j) ^ c`
times `ellog μ ^ d μ ^ (-δ/2)` for `μ = s / 2 ^ j ≥ 1`, and its cap otherwise. Over all
stages this is at most `K A_W ellog b ^ c h(s)` with `h(s) = ellog s ^ (c + d + 1) /
(s + 1) ^ min (α, δ/2)`. -/
theorem scale_work_sum_le {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (c d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (b s : ℝ) (J : ℕ), 0 ≤ b → 1 ≤ s →
      ∑ j ∈ Finset.range J, ((2 : ℝ) ^ j) ^ (-α) * ellog (b * 2 ^ j) ^ c *
          (if (2 : ℝ) ^ j ≤ s then ellog (s / 2 ^ j) ^ d * (s / 2 ^ j) ^ (-(δ / 2)) else 1) ≤
        K * ellog b ^ c * decay (c + d + 1) (min α (δ / 2)) s := by
  set γ := min α (δ / 2) with hγ
  have hγ0 : 0 < γ := lt_min hα (by linarith)
  have hγα : γ ≤ α := min_le_left _ _
  have hγδ : γ ≤ δ / 2 := min_le_right _ _
  obtain ⟨M, hM, hMt⟩ := ellog_pow_le_rpow (half_pos hα) c
  set r : ℝ := (2 : ℝ) ^ (-(α / 2)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1r : 0 < 1 - r := by linarith
  set C0 : ℝ := 1 / Real.log 2 + 1 with hC0
  have hC0 : 0 < C0 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  refine ⟨(C0 + M / (1 - r)) * 2 ^ γ, by positivity, ?_⟩
  intro b s J hb hs
  have hs0 : 0 < s := by linarith
  have hEb : 1 ≤ ellog b := one_le_ellog hb
  have hEs : 1 ≤ ellog s := one_le_ellog hs0.le
  have hEb0 : 0 < ellog b := by linarith
  have hEs0 : 0 < ellog s := by linarith
  set u : ℕ → ℝ := fun j => ((2 : ℝ) ^ j / s) ^ (-(α / 2)) with hu
  have hu0 : ∀ j, 0 ≤ u j := fun j => by simp only [hu]; positivity
  have hstep : ∀ j, u (j + 1) = r * u j := by
    intro j
    simp only [hu, hr]
    rw [show (2 : ℝ) ^ (j + 1) / s = 2 * (2 ^ j / s) by rw [pow_succ]; ring]
    exact Real.mul_rpow (by norm_num) (by positivity)
  set X1 := ellog b ^ c * ellog s ^ (c + d) * s ^ (-γ) with hX1
  set X2 := ellog b ^ c * ellog s ^ c * s ^ (-α) * M with hX2
  have hX1n : 0 ≤ X1 := by positivity
  have hX2n : 0 ≤ X2 := by positivity
  have hterm : ∀ j ∈ Finset.range J, ((2 : ℝ) ^ j) ^ (-α) * ellog (b * 2 ^ j) ^ c *
      (if (2 : ℝ) ^ j ≤ s then ellog (s / 2 ^ j) ^ d * (s / 2 ^ j) ^ (-(δ / 2)) else 1) ≤
      X1 * (if (2 : ℝ) ^ j ≤ s then 1 else 0) + X2 * (if u j ≤ 1 then u j else 0) := by
    intro j _
    have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2j0 : (0 : ℝ) < 2 ^ j := by positivity
    have hE2 : 0 < ellog (2 ^ j) := by linarith [one_le_ellog h2j0.le]
    have hEbj0 : 0 < ellog (b * 2 ^ j) := by
      linarith [one_le_ellog (by positivity : 0 ≤ b * 2 ^ j)]
    have hEbj : ellog (b * 2 ^ j) ^ c ≤ ellog b ^ c * ellog (2 ^ j) ^ c := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hEbj0.le (ellog_mul_le hb h2j0.le) c
    by_cases h1 : (2 : ℝ) ^ j ≤ s
    · rw [ite_eq_left h1, ite_eq_left h1, mul_one]
      have hq : 1 ≤ s / 2 ^ j := by rw [le_div_iff₀ h2j0]; linarith
      have hEq0 : 0 < ellog (s / 2 ^ j) := by
        linarith [one_le_ellog (by positivity : 0 ≤ s / 2 ^ j)]
      have hA : ((2 : ℝ) ^ j) ^ (-α) * (s / 2 ^ j) ^ (-(δ / 2)) ≤ s ^ (-γ) := by
        calc ((2 : ℝ) ^ j) ^ (-α) * (s / 2 ^ j) ^ (-(δ / 2))
            ≤ ((2 : ℝ) ^ j) ^ (-γ) * (s / 2 ^ j) ^ (-γ) :=
              mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2j (by linarith))
                (Real.rpow_le_rpow_of_exponent_le hq (by linarith)) (by positivity)
                (by positivity)
          _ = s ^ (-γ) := by
              rw [← Real.mul_rpow h2j0.le (by positivity), mul_div_cancel₀ _ h2j0.ne']
      have hE2s : ellog (2 ^ j) ≤ ellog s := ellog_mono h2j0.le h1
      have hEqs : ellog (s / 2 ^ j) ≤ ellog s :=
        ellog_mono (by positivity) (div_le_self hs0.le h2j)
      have hmain : ((2 : ℝ) ^ j) ^ (-α) * ellog (b * 2 ^ j) ^ c *
          (ellog (s / 2 ^ j) ^ d * (s / 2 ^ j) ^ (-(δ / 2))) ≤ X1 := by
        calc ((2 : ℝ) ^ j) ^ (-α) * ellog (b * 2 ^ j) ^ c *
              (ellog (s / 2 ^ j) ^ d * (s / 2 ^ j) ^ (-(δ / 2)))
            = (((2 : ℝ) ^ j) ^ (-α) * (s / 2 ^ j) ^ (-(δ / 2))) *
                (ellog (b * 2 ^ j) ^ c * ellog (s / 2 ^ j) ^ d) := by ring
          _ ≤ s ^ (-γ) * (ellog b ^ c * ellog s ^ c * ellog s ^ d) := by
              apply mul_le_mul hA _ (by positivity) (by positivity)
              apply mul_le_mul _ (pow_le_pow_left₀ hEq0.le hEqs d) (by positivity)
                (by positivity)
              calc ellog (b * 2 ^ j) ^ c ≤ ellog b ^ c * ellog (2 ^ j) ^ c := hEbj
                _ ≤ ellog b ^ c * ellog s ^ c := by gcongr
          _ = X1 := by rw [hX1]; ring
      have : 0 ≤ X2 * (if u j ≤ 1 then u j else 0) := by
        apply mul_nonneg hX2n
        split_ifs
        · exact hu0 j
        · exact le_rfl
      linarith
    · rw [ite_eq_right h1, ite_eq_right h1, mul_zero, zero_add, mul_one]
      rw [not_le] at h1
      set t : ℝ := (2 : ℝ) ^ j / s with ht_def
      have ht : 1 ≤ t := by rw [ht_def, le_div_iff₀ hs0]; linarith
      have ht0 : 0 < t := by linarith
      have hu1 : u j ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)
      rw [ite_eq_left hu1]
      have h2eq : (2 : ℝ) ^ j = s * t := by rw [ht_def]; field_simp
      have hpow : ((2 : ℝ) ^ j) ^ (-α) = s ^ (-α) * t ^ (-α) := by
        rw [h2eq, Real.mul_rpow hs0.le ht0.le]
      have hE : ellog (2 ^ j) ≤ ellog s * ellog t := by
        rw [h2eq]; exact ellog_mul_le hs0.le ht0.le
      have hEt0 : 0 < ellog t := by linarith [one_le_ellog ht0.le]
      have ht' : t ^ (-α) * t ^ (α / 2) = u j := by
        rw [← Real.rpow_add ht0]
        simp only [hu, ht_def]
        congr 1
        ring
      calc ((2 : ℝ) ^ j) ^ (-α) * ellog (b * 2 ^ j) ^ c
          ≤ ((2 : ℝ) ^ j) ^ (-α) * (ellog b ^ c * ellog (2 ^ j) ^ c) := by gcongr
        _ ≤ ((2 : ℝ) ^ j) ^ (-α) * (ellog b ^ c * (ellog s * ellog t) ^ c) := by gcongr
        _ = ellog b ^ c * ellog s ^ c * s ^ (-α) * (t ^ (-α) * ellog t ^ c) := by
            rw [hpow, mul_pow]; ring
        _ ≤ ellog b ^ c * ellog s ^ c * s ^ (-α) * (t ^ (-α) * (M * t ^ (α / 2))) := by
            gcongr
            exact hMt t ht
        _ = X2 * u j := by rw [← ht', hX2]; ring
  have hp1 : ellog s ^ c ≤ ellog s ^ (c + d + 1) := pow_le_pow_right₀ hEs (by omega)
  have hp2 : s ^ (-α) ≤ s ^ (-γ) := Real.rpow_le_rpow_of_exponent_le hs (by linarith)
  have h5 := rpow_neg_le_two_rpow_div hs hγ0.le
  calc _ ≤ ∑ j ∈ Finset.range J, (X1 * (if (2 : ℝ) ^ j ≤ s then 1 else 0) +
          X2 * (if u j ≤ 1 then u j else 0)) := Finset.sum_le_sum hterm
    _ = X1 * ∑ j ∈ Finset.range J, (if (2 : ℝ) ^ j ≤ s then (1 : ℝ) else 0) +
          X2 * ∑ j ∈ Finset.range J, (if u j ≤ 1 then u j else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ X1 * (C0 * ellog s) + X2 * (1 / (1 - r)) := by
        gcongr
        · exact count_dyadic_le hs J
        · exact sum_ite_geom_dec u hr0 hr1 hu0 hstep J
    _ = C0 * (ellog b ^ c * ellog s ^ (c + d + 1) * s ^ (-γ)) +
          M / (1 - r) * (ellog b ^ c * (ellog s ^ c * s ^ (-α))) := by
        rw [hX1, hX2]; ring
    _ ≤ C0 * (ellog b ^ c * ellog s ^ (c + d + 1) * s ^ (-γ)) +
          M / (1 - r) * (ellog b ^ c * (ellog s ^ (c + d + 1) * s ^ (-γ))) := by
        gcongr
    _ = (C0 + M / (1 - r)) * ellog b ^ c * ellog s ^ (c + d + 1) * s ^ (-γ) := by ring
    _ ≤ (C0 + M / (1 - r)) * ellog b ^ c * ellog s ^ (c + d + 1) * (2 ^ γ / (s + 1) ^ γ) := by
        gcongr
    _ = (C0 + M / (1 - r)) * 2 ^ γ * ellog b ^ c * decay (c + d + 1) γ s := by
        unfold decay; ring

/-- Premature stops: at a scale `2 ^ j` with `μ = s / 2 ^ j ≥ 2`, the finder cap
`(2 ^ j) ^ (-α) ellog (b 2 ^ j) ^ c` is charged with the probability `eq:premature`. The sum
is at most `K ellog b ^ c ellog s ^ c (s + 1) ^ (-α)` when `α < a`. -/
theorem premature_sum_le {α : ℝ} (hα : 0 < α) (c a : ℕ) (hαa : α < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ (b s η : ℝ) (J : ℕ), 0 ≤ b → 1 ≤ s → 0 ≤ η → η ≤ 1 →
      ∑ j ∈ Finset.range J, (if 2 * (2 : ℝ) ^ j ≤ s then
          ((2 : ℝ) ^ j) ^ (-α) * ellog (b * 2 ^ j) ^ c *
            (Real.exp (-((s / 2 ^ j) / 8)) + 4 ^ a * η / (s / 2 ^ j) ^ a) else 0) ≤
        K * ellog b ^ c * decay c α s := by
  set q : ℝ := a - α with hq
  have hq0 : 0 < q := by linarith
  set R : ℝ := (2 : ℝ) ^ q with hR_def
  have hR : 1 < R := Real.one_lt_rpow (by norm_num) hq0
  have hR1 : 0 < R - 1 := by linarith
  set B : ℝ := (1 / 2 : ℝ) ^ q with hB_def
  have hB : 0 ≤ B := by positivity
  set C1 : ℝ := (a.factorial : ℝ) * 8 ^ a + 4 ^ a with hC1_def
  have hC1 : 0 < C1 := by positivity
  refine ⟨C1 * (R * B / (R - 1)) * 2 ^ α, by positivity, ?_⟩
  intro b s η J hb hs hη0 hη1
  have hs0 : 0 < s := by linarith
  have hEb : 1 ≤ ellog b := one_le_ellog hb
  have hEs : 1 ≤ ellog s := one_le_ellog hs0.le
  have hEb0 : 0 < ellog b := by linarith
  have hEs0 : 0 < ellog s := by linarith
  set v : ℕ → ℝ := fun j => ((2 : ℝ) ^ j / s) ^ q with hv
  have hv0 : ∀ j, 0 ≤ v j := fun j => by simp only [hv]; positivity
  have hstep : ∀ j, v (j + 1) = R * v j := by
    intro j
    simp only [hv, hR_def]
    rw [show (2 : ℝ) ^ (j + 1) / s = 2 * (2 ^ j / s) by rw [pow_succ]; ring]
    exact Real.mul_rpow (by norm_num) (by positivity)
  set X := ellog b ^ c * ellog s ^ c * s ^ (-α) * C1 with hX_def
  have hX : 0 ≤ X := by positivity
  have hterm : ∀ j ∈ Finset.range J, (if 2 * (2 : ℝ) ^ j ≤ s then
      ((2 : ℝ) ^ j) ^ (-α) * ellog (b * 2 ^ j) ^ c *
        (Real.exp (-((s / 2 ^ j) / 8)) + 4 ^ a * η / (s / 2 ^ j) ^ a) else 0) ≤
      X * (if v j ≤ B then v j else 0) := by
    intro j _
    have h2j0 : (0 : ℝ) < 2 ^ j := by positivity
    by_cases h1 : 2 * (2 : ℝ) ^ j ≤ s
    · rw [ite_eq_left h1]
      have hvB : v j ≤ B := by
        simp only [hv, hB_def]
        refine Real.rpow_le_rpow (by positivity) ?_ hq0.le
        rw [div_le_iff₀ hs0]
        linarith
      rw [ite_eq_left hvB]
      have hjs : (2 : ℝ) ^ j ≤ s := by linarith
      have hEbj0 : 0 < ellog (b * 2 ^ j) := by
        linarith [one_le_ellog (by positivity : 0 ≤ b * 2 ^ j)]
      have hEbj : ellog (b * 2 ^ j) ^ c ≤ ellog b ^ c * ellog s ^ c := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ hEbj0.le ?_ c
        calc ellog (b * 2 ^ j) ≤ ellog b * ellog (2 ^ j) := ellog_mul_le hb h2j0.le
          _ ≤ ellog b * ellog s := by gcongr; exact ellog_mono h2j0.le hjs
      set μ : ℝ := s / 2 ^ j with hμ
      have hμ2 : 2 ≤ μ := by rw [hμ, le_div_iff₀ h2j0]; linarith
      have hμ0 : 0 < μ := by linarith
      have hpow : ((2 : ℝ) ^ j) ^ (-α) = s ^ (-α) * μ ^ α := by
        rw [hμ, Real.div_rpow hs0.le h2j0.le, Real.rpow_neg hs0.le, Real.rpow_neg h2j0.le]
        have : 0 < s ^ α := by positivity
        field_simp
      have hexp : Real.exp (-(μ / 8)) ≤ (a.factorial : ℝ) * 8 ^ a / μ ^ a :=
        exp_neg_div_eight_le hμ0 a
      have hη' : 4 ^ a * η / μ ^ a ≤ 4 ^ a / μ ^ a := by
        gcongr
        calc 4 ^ a * η ≤ 4 ^ a * 1 := by gcongr
          _ = 4 ^ a := mul_one _
      have hvμ : μ ^ α / μ ^ a = v j := by
        rw [← Real.rpow_natCast, ← Real.rpow_sub hμ0]
        simp only [hv]
        rw [show (2 : ℝ) ^ j / s = μ⁻¹ by rw [hμ, inv_div], Real.inv_rpow hμ0.le,
          ← Real.rpow_neg hμ0.le, hq]
        congr 1
        ring
      calc ((2 : ℝ) ^ j) ^ (-α) * ellog (b * 2 ^ j) ^ c *
            (Real.exp (-(μ / 8)) + 4 ^ a * η / μ ^ a)
          ≤ (s ^ (-α) * μ ^ α) * (ellog b ^ c * ellog s ^ c) *
            ((a.factorial : ℝ) * 8 ^ a / μ ^ a + 4 ^ a / μ ^ a) := by
            rw [hpow]
            gcongr
        _ = X * (μ ^ α / μ ^ a) := by rw [hX_def, hC1_def]; ring
        _ = X * v j := by rw [hvμ]
    · rw [ite_eq_right h1]
      apply mul_nonneg hX
      split_ifs
      · exact hv0 j
      · exact le_rfl
  have h5 := rpow_neg_le_two_rpow_div hs hα.le
  calc _ ≤ ∑ j ∈ Finset.range J, X * (if v j ≤ B then v j else 0) := Finset.sum_le_sum hterm
    _ = X * ∑ j ∈ Finset.range J, (if v j ≤ B then v j else 0) := by
        rw [← Finset.mul_sum]
    _ ≤ X * (R * B / (R - 1)) := by
        gcongr
        exact sum_ite_geom_inc v hR hB hv0 hstep J
    _ = C1 * (R * B / (R - 1)) * ellog b ^ c * ellog s ^ c * s ^ (-α) := by
        rw [hX_def]; ring
    _ ≤ C1 * (R * B / (R - 1)) * ellog b ^ c * ellog s ^ c * (2 ^ α / (s + 1) ^ α) := by
        gcongr
    _ = C1 * (R * B / (R - 1)) * 2 ^ α * ellog b ^ c * decay c α s := by
        unfold decay; ring

theorem guessWeight_nonneg (J j : ℕ) : 0 ≤ guessWeight J j := by
  unfold guessWeight
  exact div_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)

private theorem guess_norm_pos {J : ℕ} (hJ : 0 < J) :
    1 ≤ ∑ i ∈ Finset.range J, (2 : ℝ) ^ (-(i : ℝ) / 4) := by
  rw [← Nat.succ_pred_eq_of_pos hJ, Finset.sum_range_succ']
  have : 0 ≤ ∑ i ∈ Finset.range J.pred, (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ) / 4) :=
    Finset.sum_nonneg fun _ _ => by positivity
  simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero]
  linarith

theorem sum_guessWeight {J : ℕ} (hJ : 0 < J) : ∑ j ∈ Finset.range J, guessWeight J j = 1 := by
  unfold guessWeight
  rw [← Finset.sum_div]
  exact div_self (by linarith [guess_norm_pos hJ])

private theorem guess_norm_mul_le (J : ℕ) :
    (∑ i ∈ Finset.range J, (2 : ℝ) ^ (-(i : ℝ) / 4)) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) ≤ 1 := by
  have h : ∀ i : ℕ, (2 : ℝ) ^ (-(i : ℝ) / 4) = ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ i := by
    intro i
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  simp only [h]
  rw [geom_sum_mul_neg]
  have : 0 ≤ ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ J := by positivity
  linarith

/-- Every guess keeps a fixed fraction of its unnormalized weight. -/
theorem guessWeight_ge {J : ℕ} (hJ : 0 < J) (j : ℕ) :
    (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) * (2 : ℝ) ^ (-(j : ℝ) / 4) ≤ guessWeight J j := by
  unfold guessWeight
  have hZ := guess_norm_pos hJ
  have h := guess_norm_mul_le J
  have ht : 0 ≤ (2 : ℝ) ^ (-(j : ℝ) / 4) := by positivity
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h ht]

theorem guessWeight_le {J : ℕ} (hJ : 0 < J) (j : ℕ) :
    guessWeight J j ≤ (2 : ℝ) ^ (-(j : ℝ) / 4) := by
  unfold guessWeight
  exact div_le_self (by positivity) (guess_norm_pos hJ)

/-- The first adequate guess `W_j = 2 ^ j k ≥ U` has probability at least
`c (k / (k + U)) ^ (1/4)`, `c = (1 - 2 ^ (-1/4)) 2 ^ (-1/4)`. -/
theorem first_adequate_guess {J : ℕ} {k U : ℝ} (hk : 0 < k) (hU : 0 ≤ U) (hJ : 0 < J)
    (hUJ : U ≤ 2 ^ (J - 1) * k) :
    ∃ j < J, U ≤ 2 ^ j * k ∧
      (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (k / (k + U)) ^ (1 / 4 : ℝ) ≤
        guessWeight J j := by
  have hex : ∃ j : ℕ, U ≤ 2 ^ j * k := ⟨J - 1, hUJ⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · have := Nat.find_min' hex hUJ
    omega
  set j := Nat.find hex with hj
  have hkU : 0 < k + U := by linarith
  have hpow : (2 : ℝ) ^ j * k ≤ 2 * (k + U) := by
    rcases Nat.eq_zero_or_eq_succ_pred j with h0 | hs
    · rw [h0]; simp; linarith
    · have hlt : j.pred < j := by omega
      have hmin := Nat.find_min hex (show j.pred < Nat.find hex from hlt)
      push Not at hmin
      rw [hs, pow_succ]
      nlinarith
  have hr : (2 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hkey : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (k / (k + U)) ^ (1 / 4 : ℝ) ≤
      (2 : ℝ) ^ (-(j : ℝ) / 4) := by
    have e1 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (k / (k + U)) ^ (1 / 4 : ℝ) =
        (k / (2 * (k + U))) ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num),
        ← Real.mul_rpow (by norm_num) (by positivity)]
      congr 1
      field_simp
    have e2 : (2 : ℝ) ^ (-(j : ℝ) / 4) = (1 / (2 : ℝ) ^ j) ^ (1 / 4 : ℝ) := by
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
      ring_nf
    rw [e1, e2]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hge := guessWeight_ge hJ j
  have h1r : 0 ≤ 1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by linarith
  calc (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (k / (k + U)) ^ (1 / 4 : ℝ)
      = (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) *
          ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * (k / (k + U)) ^ (1 / 4 : ℝ)) := by ring
    _ ≤ (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) * (2 : ℝ) ^ (-(j : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left hkey h1r
    _ ≤ guessWeight J j := hge

/-- Mixing the one-guess allowance costs over the `J` guesses costs at most
`2 ^ (1/4) J b ^ β sqrt k`. -/
theorem guess_cost_le (θ : ℝ) {b k : ℝ} (hb : 0 ≤ b) (hk : 0 ≤ k) (J : ℕ) :
    ∑ j ∈ Finset.range J, guessWeight J j * allowanceCost θ b k (2 ^ j * k) ≤
      2 ^ (1 / 4 : ℝ) * J * b ^ beta θ * Real.sqrt k := by
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ; simp
  have hterm : ∀ j ∈ Finset.range J, guessWeight J j * allowanceCost θ b k (2 ^ j * k) ≤
      2 ^ (1 / 4 : ℝ) * b ^ beta θ * Real.sqrt k := by
    intro j _
    have hbb : 0 ≤ b ^ beta θ := Real.rpow_nonneg hb _
    have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hA : allowanceCost θ b k (2 ^ j * k) ≤
        b ^ beta θ * (Real.sqrt k * 2 ^ (1 / 4 : ℝ) * (2 : ℝ) ^ ((j : ℝ) / 4)) := by
      unfold allowanceCost
      apply mul_le_mul_of_nonneg_left _ hbb
      calc (k * (k + 2 ^ j * k)) ^ (1 / 4 : ℝ) ≤ (k ^ 2 * 2 * 2 ^ j) ^ (1 / 4 : ℝ) := by
            apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
            nlinarith [sq_nonneg k, mul_nonneg (sq_nonneg k) (by linarith : (0 : ℝ) ≤ 2 ^ j - 1)]
        _ = Real.sqrt k * 2 ^ (1 / 4 : ℝ) * (2 : ℝ) ^ ((j : ℝ) / 4) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow,
              ← Real.rpow_natCast k 2, ← Real.rpow_mul hk, ← Real.rpow_natCast (2 : ℝ) j,
              ← Real.rpow_mul (by norm_num)]
            have e3 : ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 := by norm_num
            have e4 : (j : ℝ) * (1 / 4 : ℝ) = (j : ℝ) / 4 := by ring
            rw [e3, e4]
    have hw := guessWeight_le hJ j
    calc guessWeight J j * allowanceCost θ b k (2 ^ j * k)
        ≤ (2 : ℝ) ^ (-(j : ℝ) / 4) *
            (b ^ beta θ * (Real.sqrt k * 2 ^ (1 / 4 : ℝ) * (2 : ℝ) ^ ((j : ℝ) / 4))) :=
          mul_le_mul hw hA (by unfold allowanceCost; positivity) (by positivity)
      _ = ((2 : ℝ) ^ (-(j : ℝ) / 4) * (2 : ℝ) ^ ((j : ℝ) / 4)) *
            (2 ^ (1 / 4 : ℝ) * b ^ beta θ * Real.sqrt k) := by ring
      _ = 2 ^ (1 / 4 : ℝ) * b ^ beta θ * Real.sqrt k := by
          rw [← Real.rpow_add (by norm_num)]
          ring_nf
          simp
  calc ∑ j ∈ Finset.range J, guessWeight J j * allowanceCost θ b k (2 ^ j * k)
      ≤ ∑ _j ∈ Finset.range J, 2 ^ (1 / 4 : ℝ) * b ^ beta θ * Real.sqrt k :=
        Finset.sum_le_sum hterm
    _ = 2 ^ (1 / 4 : ℝ) * J * b ^ beta θ * Real.sqrt k := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

private theorem neg_alpha_mul_sqrt (θ : ℝ) {b k : ℝ} (hb : 0 < b) (hk : 0 ≤ k) :
    b ^ (-alpha θ) * Real.sqrt (b * k) = b ^ beta θ * Real.sqrt k := by
  calc b ^ (-alpha θ) * Real.sqrt (b * k) = (b ^ (-alpha θ) * b ^ (1 / 2 : ℝ)) * Real.sqrt k := by
        rw [Real.sqrt_mul' b hk, Real.sqrt_eq_rpow b]
        ring
    _ = b ^ beta θ * Real.sqrt k := by
        rw [← Real.rpow_add hb, beta_eq]
        ring_nf

/-- The dense branch, run with probability proportional to `b ^ (-α)` on a host of length
`L ≤ C b k`, costs at most `sqrt C b ^ β sqrt k`. -/
theorem dense_branch_le (θ : ℝ) {b k L C : ℝ} (hb : 0 < b) (hk : 0 ≤ k) (hL0 : 0 ≤ L)
    (hL : L ≤ C * b * k) :
    b ^ (-alpha θ) * Real.sqrt L ≤ Real.sqrt C * b ^ beta θ * Real.sqrt k := by
  calc b ^ (-alpha θ) * Real.sqrt L ≤ b ^ (-alpha θ) * Real.sqrt (C * b * k) :=
        mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt_iff (hL0.trans hL)).2 hL) (by positivity)
    _ = Real.sqrt C * (b ^ (-alpha θ) * Real.sqrt (b * k)) := by
        rw [mul_assoc C, Real.sqrt_mul' C (by positivity)]
        ring
    _ = Real.sqrt C * b ^ beta θ * Real.sqrt k := by
        rw [neg_alpha_mul_sqrt θ hb hk]
        ring

/-- The dense branch's false-EMPTY charge `b ^ (-α) sqrt (b k)` equals `b ^ β sqrt k`. -/
theorem dense_empty_eq (θ : ℝ) {b k : ℝ} (hb : 0 < b) (hk : 0 ≤ k) :
    b ^ (-alpha θ) * Real.sqrt (b * k) = b ^ beta θ * Real.sqrt k :=
  neg_alpha_mul_sqrt θ hb hk

/-- The weighted EMPTY charge: `η_b = b ^ (-d)` with `d ≥ α` pays the difference between
`sqrt b` and `b ^ β`. -/
theorem empty_charge_le (θ : ℝ) {b k d : ℝ} (hb : 1 ≤ b) (hk : 0 ≤ k) (hd : alpha θ ≤ d) :
    b ^ (-d) * Real.sqrt (b * k) ≤ b ^ beta θ * Real.sqrt k := by
  calc b ^ (-d) * Real.sqrt (b * k) ≤ b ^ (-alpha θ) * Real.sqrt (b * k) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hb (by linarith))
          (Real.sqrt_nonneg _)
    _ = b ^ beta θ * Real.sqrt k := dense_empty_eq θ (by linarith) hk

/-- On a good scale `2 s ≤ B ≤ C₂ s`, uniquely isolating one of `c ≥ s / 2` designated
sources has probability at least `1 / (4 C₂)`. -/
theorem central_isolation_mass {s B c C₂ : ℝ} (hs : 0 < s) (hB : 2 * s ≤ B) (hBC : B ≤ C₂ * s)
    (hc : s / 2 ≤ c) :
    1 / (4 * C₂) ≤ (c / B) * (1 - s / B) := by
  have hB0 : 0 < B := by linarith
  have hC2 : 2 ≤ C₂ := le_of_mul_le_mul_right (hB.trans hBC) hs
  have hc0 : 0 < c := by linarith
  have h1 : 1 / (2 * C₂) ≤ c / B := by
    rw [div_le_div_iff₀ (by positivity) hB0]
    nlinarith
  have h2 : 1 / 2 ≤ 1 - s / B := by
    have : s / B ≤ 1 / 2 := by
      rw [div_le_iff₀ hB0]
      linarith
    linarith
  calc 1 / (4 * C₂) = 1 / (2 * C₂) * (1 / 2) := by field_simp; ring
    _ ≤ (c / B) * (1 - s / B) := mul_le_mul h1 h2 (by norm_num) (by positivity)

/-- The unconditional volume loss at allowance `W' = C_F (k + W) / B` is at most `1 / C_F`
when `V ≤ W`. -/
theorem volume_loss_le {V W k B CF : ℝ} (hB : 0 < B) (hCF : 0 < CF) (hk : 0 ≤ k)
    (hV0 : 0 ≤ V) (hV : V ≤ W) (hkW : 0 < k + W) :
    V / B / (CF * (k + W) / B) ≤ 1 / CF := by
  have e : V / B / (CF * (k + W) / B) = V / (CF * (k + W)) := by
    field_simp
  have hVkW : V ≤ k + W := by linarith
  rw [e]
  calc V / (CF * (k + W)) ≤ (k + W) / (CF * (k + W)) :=
        div_le_div₀ (hV0.trans hVkW) hVkW (by positivity) le_rfl
    _ = 1 / CF := by field_simp

/-- `eq:ratio-negative` from `eq:rawsimultaneous`: `D ≤ X b ^ β sqrt k h` and
`g ≥ c (k / (k + U)) ^ (1/4)` give `D / g ≤ (X / c) b ^ β sqrt (k + U) h`. -/
theorem ratio_negative (θ : ℝ) {X c D g b k U h : ℝ} (hb : 0 < b) (hk : 0 < k) (hU : 0 ≤ U)
    (hc : 0 < c) (hX : 0 ≤ X) (hh : 0 ≤ h)
    (hD : D ≤ X * b ^ beta θ * Real.sqrt k * h)
    (hg : c * (k / (k + U)) ^ (1 / 4 : ℝ) ≤ g) :
    D / g ≤ X / c * b ^ beta θ * Real.sqrt (k + U) * h := by
  have hkU : 0 < k + U := by linarith
  have hq : 0 < (k / (k + U)) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (div_pos hk hkU) _
  have hg0 : 0 < g := lt_of_lt_of_le (mul_pos hc hq) hg
  have hR0 : 0 ≤ X / c * b ^ beta θ * Real.sqrt (k + U) * h := by positivity
  have key : Real.sqrt k ≤ Real.sqrt (k + U) * (k / (k + U)) ^ (1 / 4 : ℝ) := by
    have e1 : Real.sqrt (k + U) = (k + U) ^ (1 / 4 : ℝ) * (k + U) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hkU, Real.sqrt_eq_rpow]
      norm_num
    have e2 : Real.sqrt k = k ^ (1 / 4 : ℝ) * k ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hk, Real.sqrt_eq_rpow]
      norm_num
    have hp : 0 < (k + U) ^ (1 / 4 : ℝ) := by positivity
    have hle : k ^ (1 / 4 : ℝ) ≤ (k + U) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hk.le (by linarith) (by norm_num)
    rw [e1, e2, Real.div_rpow hk.le hkU.le,
      show (k + U) ^ (1 / 4 : ℝ) * (k + U) ^ (1 / 4 : ℝ) * (k ^ (1 / 4 : ℝ) / (k + U) ^ (1 / 4 : ℝ))
        = (k + U) ^ (1 / 4 : ℝ) * k ^ (1 / 4 : ℝ) by field_simp]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  rw [div_le_iff₀ hg0]
  calc D ≤ X * b ^ beta θ * Real.sqrt k * h := hD
    _ ≤ X * b ^ beta θ * (Real.sqrt (k + U) * (k / (k + U)) ^ (1 / 4 : ℝ)) * h := by gcongr
    _ = X / c * b ^ beta θ * Real.sqrt (k + U) * h * (c * (k / (k + U)) ^ (1 / 4 : ℝ)) := by
        field_simp
    _ ≤ X / c * b ^ beta θ * Real.sqrt (k + U) * h * g := mul_le_mul_of_nonneg_left hg hR0

/-- `eq:ratio-positive` from `eq:rawsimultaneous`: `D ≤ X b ^ β sqrt k h` and
`g ≥ c b ^ (-α)` give `D / g ≤ (X / c) sqrt (b k) h`. -/
theorem ratio_positive (θ : ℝ) {X c D g b k h : ℝ} (hb : 0 < b) (hk : 0 ≤ k) (hc : 0 < c)
    (hX : 0 ≤ X) (hh : 0 ≤ h)
    (hD : D ≤ X * b ^ beta θ * Real.sqrt k * h)
    (hg : c * b ^ (-alpha θ) ≤ g) :
    D / g ≤ X / c * Real.sqrt (b * k) * h := by
  have hg0 : 0 < g := lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hb _)) hg
  have hR0 : 0 ≤ X / c * Real.sqrt (b * k) * h := by positivity
  rw [div_le_iff₀ hg0]
  calc D ≤ X * b ^ beta θ * Real.sqrt k * h := hD
    _ = X / c * Real.sqrt (b * k) * h * (c * b ^ (-alpha θ)) := by
        rw [mul_assoc X, ← dense_empty_eq θ hb hk]
        field_simp
    _ ≤ X / c * Real.sqrt (b * k) * h * g := mul_le_mul_of_nonneg_left hg hR0

end MonoidProduct.Jones.SamplerBudget
