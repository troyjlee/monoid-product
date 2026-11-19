/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.DenseSampler

/-!
# The load of the dense transfer sampler

`square-root-products-and-optimization.tex`, proof of `js:one-guess` (load `js:one-guess-load`)
at scale `b = 1` on the dense base, and the EMPTY branch of `jt:sampler-transfer`.

* `load_bound`: on every input with `m` minimal `I_{p_t}` intervals, the raw
  preparation-plus-validity load of `DenseSampler.sampler` is at most
  `C √N (1 + log (m + 2))^d / (m + 1)^{ζ_t}`.

Write `L = N - 1`, `s = max m 1`, `α = 1/4 - θ_t/2`, `δ' = min (δ_t, 1/2)` and
`q = 2^{-δ'/2}`; then `ζ_t = min (α, δ'/2)`.  The load is twice the expected work of count-scale
estimation plus the average branch charge (`rawCharge_bind`).

* **Count-scale estimation** (`js:count-detector`, `js:early-stop`).  The detectors of stage `i`
  have balanced cost at least one below `⌊log₂ N⌋ + 1` thresholds (`detectors_hone`), so their
  budgets are geometric with scale at most `K √N (2^i)^{-α} ellog (2^i)^c` uniformly in the mask
  (`detectorScale_le`: the thinned base has at most `L / 2^i + 1` addresses and
  `2^i ≤ 2^13 N`).  A stage costs this cap over `(1 - q)^2`, times the density bound at mean
  `s / 2^i ≥ 2` (`stage_cost_bound`); `scale_work_sum_le` sums the stages.
* **EMPTY**: the complete product and the terminal check cost `20 C_R √N`
  (`emptyBranch_charge`), and EMPTY has probability at most `2 (1/2)^6 / (m + 1)` when `m ≥ 1`,
  at most one when `m = 0` (`empty_le`).
* **Isolation** after a stop at `2^i` (`js:isolated-finder`): the finder cap at error `1/4` and
  the recovered pivot (span at most `W' + 1`) cost `K √N (2^i)^{-α} ellog (128 · 2^i)^d` plus a
  constant (`branch_charge`).  A stop at `2^i` has probability at most the stage's NO
  probability, hence the premature bound `exp (-μ/8) + 4 (1/2)^6 / μ` when `2 · 2^i ≤ s`
  (`stop_le`); premature stops sum by `premature_sum_le` and late stops by the geometric tail
  of `scale_work_sum_le` (`stops_le`).  FAIL costs nothing.

Constant charges are paid by `1 ≤ √N (m + 1)^{-ζ_t}`, since `m + 1 ≤ N` and `ζ_t ≤ 1/2`.  Every
constant depends only on the level dual, the finder, the `R_t` family and `t`.
-/

set_option linter.unusedSectionVars false

namespace MonoidProduct.Jones.DenseSampler

open Finset QuantumQueryComplexity MonoidProduct.M2 MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.Infix.CappedQueryStopped
open Continuation SourceDetector ThresholdDetector SamplerBudget QuotientSearch Transfer
open ScaleEstimation SourceIsolation RecordRecovery DenseHost RankFinder SamplerPurification
open scoped BigOperators

/-! ### Real-number estimates -/

private theorem ellog_pow_pos (d : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 < ellog s ^ d :=
  pow_pos (lt_of_lt_of_le one_pos (one_le_ellog hs)) d

private theorem decay_pos (d : ℕ) (γ : ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 < decay d γ s := by
  unfold decay
  have := ellog_pow_pos d hs
  positivity

/-- `decay` is monotone in the logarithm power and antitone in the exponent. -/
private theorem decay_mono {d D : ℕ} {γ γ' s : ℝ} (hs : 0 ≤ s) (hd : d ≤ D) (hγ : γ' ≤ γ) :
    decay d γ s ≤ decay D γ' s := by
  unfold decay
  have hE : 1 ≤ ellog s := one_le_ellog hs
  have h1 : (1 : ℝ) ≤ s + 1 := by linarith
  exact div_le_div₀ (ellog_pow_pos D hs).le (pow_le_pow_right₀ hE hd) (by positivity)
    (Real.rpow_le_rpow_of_exponent_le h1 hγ)

/-- Replacing `m` by `max m 1` costs at most the factor `ellog 1 ^ D`. -/
private theorem decay_max_one_le (D : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (m : ℕ) :
    decay D γ (max (m : ℝ) 1) ≤ ellog 1 ^ D * decay D γ m := by
  have hE1 : 1 ≤ ellog 1 ^ D := one_le_pow₀ (one_le_ellog zero_le_one)
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have h0 : 1 ≤ decay D γ ((0 : ℕ) : ℝ) := by
      unfold decay
      rw [Nat.cast_zero, zero_add, Real.one_rpow, div_one]
      exact one_le_pow₀ (one_le_ellog le_rfl)
    have h1 : decay D γ (max ((0 : ℕ) : ℝ) 1) ≤ ellog 1 ^ D := by
      rw [Nat.cast_zero, max_eq_right zero_le_one]
      unfold decay
      exact div_le_self (ellog_pow_pos D zero_le_one).le (Real.one_le_rpow (by norm_num) hγ)
    nlinarith
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [max_eq_left hm1]
    have := decay_pos D γ (Nat.cast_nonneg m)
    nlinarith

/-- `1 ≤ √N · decay D ζ m` when `m + 1 ≤ N` and `0 ≤ ζ ≤ 1/2`. -/
private theorem one_le_sqrt_mul_decay (D : ℕ) {ζ : ℝ} (hζ : ζ ≤ 1 / 2) {m N : ℕ}
    (hmN : m + 1 ≤ N) : 1 ≤ Real.sqrt N * decay D ζ m := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hmN' : (m : ℝ) + 1 ≤ N := by exact_mod_cast hmN
  have hpow : ((m : ℝ) + 1) ^ ζ ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    calc ((m : ℝ) + 1) ^ ζ ≤ ((m : ℝ) + 1) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hm1 hζ
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by linarith) hmN' (by norm_num)
  have hp : 0 < ((m : ℝ) + 1) ^ ζ := by positivity
  have hE : 1 ≤ ellog (m : ℝ) ^ D := one_le_pow₀ (one_le_ellog (Nat.cast_nonneg m))
  unfold decay
  rw [mul_div_assoc', le_div_iff₀ hp]
  calc 1 * ((m : ℝ) + 1) ^ ζ ≤ Real.sqrt N * 1 := by linarith
    _ ≤ Real.sqrt N * ellog (m : ℝ) ^ D :=
        mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg _)

/-- The dyadic profile factor of `scale_work_sum_le` with one logarithm. -/
private noncomputable def prof (δ s : ℝ) (j : ℕ) : ℝ :=
  if (2 : ℝ) ^ j ≤ s then ellog (s / 2 ^ j) ^ 1 * (s / 2 ^ j) ^ (-(δ / 2)) else 1

private theorem prof_nonneg (δ : ℝ) {s : ℝ} (hs : 0 ≤ s) (j : ℕ) : 0 ≤ prof δ s j := by
  unfold prof
  split_ifs
  · have := ellog_pow_pos 1 (by positivity : 0 ≤ s / 2 ^ j)
    positivity
  · exact zero_le_one

/-- Below mean two, the profile factor is at least `1/2`. -/
private theorem one_le_two_prof {δ s : ℝ} (hδ : δ ≤ 2) (j : ℕ)
    (hμ : ¬ 2 ≤ s / 2 ^ j) : 1 ≤ 2 * prof δ s j := by
  unfold prof
  split_ifs with h
  · have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have hμ1 : 1 ≤ s / 2 ^ j := by rw [le_div_iff₀ h2j]; linarith
    have hμ2 : s / 2 ^ j ≤ 2 := (lt_of_not_ge hμ).le
    have hE : 1 ≤ ellog (s / 2 ^ j) ^ 1 := one_le_pow₀ (one_le_ellog (by linarith))
    have hr : (s / 2 ^ j) ^ (-1 : ℝ) ≤ (s / 2 ^ j) ^ (-(δ / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hμ1 (by linarith)
    rw [Real.rpow_neg_one] at hr
    have hinv : (1 / 2 : ℝ) ≤ (s / 2 ^ j)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (by linarith) hμ2
    have hp : 0 ≤ (s / 2 ^ j) ^ (-(δ / 2)) := by positivity
    nlinarith
  · norm_num

/-- The late-stop indicator is at most twice the profile factor. -/
private theorem late_le_prof {δ s : ℝ} (hδ : δ ≤ 2) (hs : 0 ≤ s) (j : ℕ) :
    (if 2 * (2 : ℝ) ^ j ≤ s then 0 else 1) ≤ 2 * prof δ s j := by
  split_ifs with h
  · have := prof_nonneg δ hs j
    linarith
  · refine one_le_two_prof hδ j fun h2 => h ?_
    rw [le_div_iff₀ (by positivity)] at h2
    linarith

/-- The stage factor (density bound above mean two, the cap below) against the profile. -/
private theorem stageFactor_le_prof {δ s Ks : ℝ} (hδ : δ ≤ 2) (hs : 0 ≤ s)
    (j : ℕ) :
    (if 2 ≤ s / 2 ^ j then Ks * ellog (s / 2 ^ j) * (s / 2 ^ j) ^ (-(δ / 2)) else 1) ≤
      max Ks 2 * prof δ s j := by
  split_ifs with h
  · have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have hj : (2 : ℝ) ^ j ≤ s := by rw [le_div_iff₀ h2j] at h; linarith
    unfold prof
    rw [ite_eq_left hj, pow_one]
    have := ellog_pow_pos 1 (by positivity : 0 ≤ s / 2 ^ j)
    rw [pow_one] at this
    have hp : 0 ≤ ellog (s / 2 ^ j) * (s / 2 ^ j) ^ (-(δ / 2)) := by positivity
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hp
  · have h1 := one_le_two_prof hδ j h
    have h2 := prof_nonneg δ hs j
    nlinarith [le_max_right Ks 2]

/-! ### The dyadic sums of the stops -/

/-- The isolation scale factor `(2^j)^{-α} ellog (128 · 2^j)^d`. -/
private noncomputable def isoScale (α : ℝ) (d j : ℕ) : ℝ :=
  ((2 : ℝ) ^ j) ^ (-α) * ellog (128 * 2 ^ j) ^ d

private theorem isoScale_nonneg (α : ℝ) (d j : ℕ) : 0 ≤ isoScale α d j := by
  unfold isoScale
  have := ellog_pow_pos d (by positivity : (0 : ℝ) ≤ 128 * 2 ^ j)
  positivity

/-- The bound on a stop at stage `j`: the premature bound when `2 · 2^j ≤ s`, one otherwise. -/
private noncomputable def stopBound (s : ℝ) (j : ℕ) : ℝ :=
  if 2 * (2 : ℝ) ^ j ≤ s then
    Real.exp (-((s / 2 ^ j) / 8)) + 4 ^ 1 * (1 / 2 : ℝ) ^ errExp / (s / 2 ^ j) ^ 1
  else 1

/-- If `2 b ≤ max s 1` with `b ≥ 1`, then `max s 1 = s`. -/
private theorem max_one_eq_of_le {s : ℕ} {b : ℝ} (hb : 1 ≤ b) (h : 2 * b ≤ max (s : ℝ) 1) :
    max (s : ℝ) 1 = s := by
  apply max_eq_left
  by_contra hs
  rw [max_eq_right (le_of_lt (lt_of_not_ge hs))] at h
  linarith

/-- `(b^{-α})^2 = b^θ / √b`. -/
private theorem rpow_neg_alpha_sq {θ b : ℝ} (hb : 0 < b) :
    (b ^ (-alpha θ)) ^ 2 = b ^ θ / Real.sqrt b := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, Real.sqrt_eq_rpow, ← Real.rpow_sub hb]
  congr 1
  unfold alpha
  push_cast
  ring

/-- The stops weighted by the isolation scale factors: premature stops by `premature_sum_le`,
late stops by the geometric tail of `scale_work_sum_le`. -/
private theorem stops_le {α δ : ℝ} (hδ : δ ≤ 2) (d : ℕ) {Kp Kw : ℝ}
    (hKp : ∀ (b s η : ℝ) (J : ℕ), 0 ≤ b → 1 ≤ s → 0 ≤ η → η ≤ 1 →
      ∑ j ∈ Finset.range J, (if 2 * (2 : ℝ) ^ j ≤ s then
          ((2 : ℝ) ^ j) ^ (-α) * ellog (b * 2 ^ j) ^ d *
            (Real.exp (-((s / 2 ^ j) / 8)) + 4 ^ 1 * η / (s / 2 ^ j) ^ 1) else 0) ≤
        Kp * ellog b ^ d * decay d α s)
    (hKw : ∀ (b s : ℝ) (J : ℕ), 0 ≤ b → 1 ≤ s →
      ∑ j ∈ Finset.range J, ((2 : ℝ) ^ j) ^ (-α) * ellog (b * 2 ^ j) ^ d *
          (if (2 : ℝ) ^ j ≤ s then ellog (s / 2 ^ j) ^ 1 * (s / 2 ^ j) ^ (-(δ / 2)) else 1) ≤
        Kw * ellog b ^ d * decay (d + 1 + 1) (min α (δ / 2)) s)
    {s : ℝ} (hs : 1 ≤ s) (J : ℕ) :
    ∑ j ∈ Finset.range J, stopBound s j * isoScale α d j ≤
      Kp * ellog 128 ^ d * decay d α s +
        2 * (Kw * ellog 128 ^ d * decay (d + 1 + 1) (min α (δ / 2)) s) := by
  have hs0 : 0 ≤ s := by linarith
  have hη0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ errExp := by positivity
  have hη1 : (1 / 2 : ℝ) ^ errExp ≤ 1 := by
    unfold errExp
    norm_num
  have h1 := hKp 128 s ((1 / 2 : ℝ) ^ errExp) J (by norm_num) hs hη0 hη1
  have h2 := hKw 128 s J (by norm_num) hs
  calc ∑ j ∈ Finset.range J, stopBound s j * isoScale α d j
      ≤ ∑ j ∈ Finset.range J,
          ((if 2 * (2 : ℝ) ^ j ≤ s then ((2 : ℝ) ^ j) ^ (-α) * ellog (128 * 2 ^ j) ^ d *
              (Real.exp (-((s / 2 ^ j) / 8)) + 4 ^ 1 * (1 / 2 : ℝ) ^ errExp / (s / 2 ^ j) ^ 1)
            else 0) +
          2 * (((2 : ℝ) ^ j) ^ (-α) * ellog (128 * 2 ^ j) ^ d * prof δ s j)) := by
        apply Finset.sum_le_sum
        intro j _
        have hh := isoScale_nonneg α d j
        have hp := prof_nonneg δ hs0 j
        have hl := late_le_prof hδ hs0 j
        have hq : 0 ≤ isoScale α d j * prof δ s j := mul_nonneg hh hp
        unfold stopBound
        unfold isoScale at hh hq ⊢
        split_ifs at hl ⊢ with h
        · nlinarith
        · nlinarith
    _ = ∑ j ∈ Finset.range J, (if 2 * (2 : ℝ) ^ j ≤ s then ((2 : ℝ) ^ j) ^ (-α) *
            ellog (128 * 2 ^ j) ^ d *
              (Real.exp (-((s / 2 ^ j) / 8)) + 4 ^ 1 * (1 / 2 : ℝ) ^ errExp / (s / 2 ^ j) ^ 1)
            else 0) +
          2 * ∑ j ∈ Finset.range J,
            ((2 : ℝ) ^ j) ^ (-α) * ellog (128 * 2 ^ j) ^ d * prof δ s j := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
        unfold prof
        linarith

/-! ### Constants and the isolation allowance -/

/-- The cap constant of the stage detectors. -/
private noncomputable def detConst (C : ℝ) (t : ℕ) : ℝ :=
  32768 * 7 * max C 1 *
    Real.sqrt (Real.sqrt ((2 ^ 13 + 1) * (1 + volFactor * (1 + volConst t) + 2 ^ 13)))

/-- The constant of the isolation charge. -/
private noncomputable def isoConst (A θ CR : ℝ) (t : ℕ) : ℝ :=
  2 * max A 0 * ((128 : ℝ) ^ (θ / 2) * (volFactor * (1 + volConst t) / 128) ^ (1 / 4 : ℝ)) +
    (68 * CR + 8) * Real.sqrt (volFactor * (1 + volConst t) / 128)

private theorem volConst_nonneg (t : ℕ) : 0 ≤ volConst t := by
  unfold volConst
  positivity

private theorem volFactor_pos : 0 < volFactor := by
  unfold volFactor
  positivity

private theorem one_le_volume (t : ℕ) : 1 ≤ volFactor * (1 + volConst t) := by
  have := volConst_nonneg t
  unfold volFactor
  nlinarith

/-- The isolation finder cap: `(128 · 2^i)^{θ/2} (L W')^{1/4} ≤ K √N (2^i)^{-α}`. -/
private theorem iso_cap_le (θ : ℝ) (t N i : ℕ) :
    ((isoFactor * 2 ^ i : ℕ) : ℝ) ^ (θ / 2) * (((N - 1 : ℕ) : ℝ) * isoAllow t N i) ^ (1 / 4 : ℝ) ≤
      (128 : ℝ) ^ (θ / 2) * (volFactor * (1 + volConst t) / 128) ^ (1 / 4 : ℝ) *
        Real.sqrt N * ((2 : ℝ) ^ i) ^ (-alpha θ) := by
  have hb : (0 : ℝ) < 2 ^ i := by positivity
  have hc : 0 < volFactor * (1 + volConst t) / 128 := by
    have := one_le_volume t
    positivity
  have hL : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hLN : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
  have h1 : ((isoFactor * 2 ^ i : ℕ) : ℝ) = 128 * 2 ^ i := by
    simp [isoFactor]
  have h2 : ((N - 1 : ℕ) : ℝ) * isoAllow t N i =
      volFactor * (1 + volConst t) / 128 * (((N - 1 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ i)⁻¹) := by
    unfold isoAllow allowance isoFactor
    push_cast
    field_simp
  rw [h1, h2, Real.mul_rpow (by norm_num) hb.le, Real.mul_rpow hc.le (by positivity),
    Real.mul_rpow (by positivity) (by positivity)]
  have h3 : (((N - 1 : ℕ) : ℝ) ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt ((N - 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL]
    norm_num
  have h4 : ((2 : ℝ) ^ i)⁻¹ ^ (1 / 4 : ℝ) = ((2 : ℝ) ^ i) ^ (-(1 / 4 : ℝ)) := by
    rw [Real.inv_rpow hb.le, Real.rpow_neg hb.le]
  have h5 : ((2 : ℝ) ^ i) ^ (θ / 2) * ((2 : ℝ) ^ i) ^ (-(1 / 4 : ℝ)) =
      ((2 : ℝ) ^ i) ^ (-alpha θ) := by
    rw [← Real.rpow_add hb]
    congr 1
    unfold alpha
    ring
  rw [h3, h4]
  have hs : Real.sqrt ((N - 1 : ℕ) : ℝ) ≤ Real.sqrt N := Real.sqrt_le_sqrt hLN
  calc (128 : ℝ) ^ (θ / 2) * ((2 : ℝ) ^ i) ^ (θ / 2) *
        ((volFactor * (1 + volConst t) / 128) ^ (1 / 4 : ℝ) *
          (Real.sqrt ((N - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ (-(1 / 4 : ℝ))))
      = (128 : ℝ) ^ (θ / 2) * (volFactor * (1 + volConst t) / 128) ^ (1 / 4 : ℝ) *
          Real.sqrt ((N - 1 : ℕ) : ℝ) *
          (((2 : ℝ) ^ i) ^ (θ / 2) * ((2 : ℝ) ^ i) ^ (-(1 / 4 : ℝ))) := by ring
    _ = (128 : ℝ) ^ (θ / 2) * (volFactor * (1 + volConst t) / 128) ^ (1 / 4 : ℝ) *
          Real.sqrt ((N - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ (-alpha θ) := by rw [h5]
    _ ≤ _ := by gcongr

/-- The pivot span: `√(W' + 1) ≤ K √N (2^i)^{-α} + 1`. -/
private theorem iso_sqrt_le {θ : ℝ} (hθ : 0 ≤ θ) (t N i : ℕ) :
    Real.sqrt (isoAllow t N i + 1) ≤
      Real.sqrt (volFactor * (1 + volConst t) / 128) * Real.sqrt N *
        ((2 : ℝ) ^ i) ^ (-alpha θ) + 1 := by
  have hb : (0 : ℝ) < 2 ^ i := by positivity
  have hb1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hc : 0 < volFactor * (1 + volConst t) / 128 := by
    have := one_le_volume t
    positivity
  have hLN : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
  have hW : isoAllow t N i ≤ volFactor * (1 + volConst t) / 128 * (N / 2 ^ i) := by
    unfold isoAllow allowance isoFactor
    push_cast
    rw [show volFactor * (1 + volConst t) / 128 * (N / 2 ^ i) =
      volFactor * (1 + volConst t) * N / (128 * 2 ^ i) by ring]
    gcongr
    · have := one_le_volume t
      positivity
  have hW0 : 0 ≤ isoAllow t N i := by
    unfold isoAllow allowance isoFactor
    have := volConst_nonneg t
    have := volFactor_pos
    positivity
  have hs1 : Real.sqrt (isoAllow t N i + 1) ≤ Real.sqrt (isoAllow t N i) + 1 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have := Real.sq_sqrt hW0
    nlinarith [Real.sqrt_nonneg (isoAllow t N i)]
  have hpow : 1 / Real.sqrt (2 ^ i) ≤ ((2 : ℝ) ^ i) ^ (-alpha θ) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hb.le]
    apply Real.rpow_le_rpow_of_exponent_le hb1
    have := alpha_le_quarter hθ
    linarith
  have hs2 : Real.sqrt (isoAllow t N i) ≤
      Real.sqrt (volFactor * (1 + volConst t) / 128) * Real.sqrt N *
        (1 / Real.sqrt (2 ^ i)) := by
    calc Real.sqrt (isoAllow t N i)
        ≤ Real.sqrt (volFactor * (1 + volConst t) / 128 * (N / 2 ^ i)) := Real.sqrt_le_sqrt hW
      _ = _ := by
          rw [Real.sqrt_mul hc.le, Real.sqrt_div' _ hb.le]
          ring
  have hcN : 0 ≤ Real.sqrt (volFactor * (1 + volConst t) / 128) * Real.sqrt N := by positivity
  have := mul_le_mul_of_nonneg_left hpow hcN
  linarith

/-! ### Block sizes and thinned bases -/

/-- The thinned base at block size `2^i` has at most `L / 2^i + 1` addresses. -/
private theorem kappa_le (N i : ℕ) (σ : Mask (denseBase N) (2 ^ i)) :
    kappa (Nat.two_pow_pos i) σ ≤ ((N - 1 : ℕ) : ℝ) / 2 ^ i + 1 := by
  have h : (selectedCarrier (denseBase N) (Nat.two_pow_pos i) σ).card ≤ (N - 1) / 2 ^ i + 1 := by
    have := selectedCarrier_card_le (denseBase N) (Nat.two_pow_pos i) σ
    have hc : (denseBase N).card = N - 1 := Finset.card_range _
    rwa [hc] at this
  have hdiv : (((N - 1) / 2 ^ i : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) / 2 ^ i := by
    have := Nat.cast_div_le (α := ℝ) (m := N - 1) (n := 2 ^ i)
    simpa using this
  have h' : ((denseThin N (Nat.two_pow_pos i) σ).base.card : ℝ) ≤
      (((N - 1) / 2 ^ i : ℕ) : ℝ) + 1 := by
    exact_mod_cast h
  have h0 : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) / 2 ^ i := by positivity
  unfold kappa
  exact max_le (by linarith) (by linarith)

/-- Stage block sizes are at most `2^13 N`. -/
private theorem two_pow_le_of_stage {N i : ℕ} (hN : 0 < N) (hi : i < stages N) :
    (2 : ℝ) ^ i ≤ 2 ^ 13 * N := by
  have h1 : i ≤ Nat.log 2 N + 13 := by
    unfold stages at hi
    omega
  have h3 : 2 ^ i ≤ 2 ^ 13 * N :=
    calc 2 ^ i ≤ 2 ^ (Nat.log 2 N + 13) := Nat.pow_le_pow_right (by norm_num) h1
      _ = 2 ^ 13 * 2 ^ Nat.log 2 N := by ring
      _ ≤ 2 ^ 13 * N := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hN.ne')
  exact_mod_cast h3

/-- The negative allowance times the block size is the whole allowance. -/
private theorem two_pow_mul_stageAllow (t N i : ℕ) :
    2 ^ i * stageAllow t N i = volFactor * (1 + volConst t) * ((N - 1 : ℕ) : ℝ) := by
  unfold stageAllow allowance
  field_simp

private theorem stageAllow_nonneg (t N i : ℕ) : 0 ≤ stageAllow t N i := by
  unfold stageAllow allowance
  have := volConst_nonneg t
  have := volFactor_pos
  positivity

variable {k t : ℕ} [Fact ((k + 2) % 2 ≤ k - 2 * t)] [Fact (k - 2 * t < k + 2)]

section Charges

variable (I : LevelDual k t) (L : Ladder k t) (F : EligibleFinder k t I.θ)

/-! ### The charges of the branches -/

/-- EMPTY: the complete product and the terminal check cost at most `20 C_R √N`. -/
private theorem emptyBranch_charge (N : ℕ) (x : Fin N → Option (Fin (k + 1))) :
    rawCharge (emptyBranch L N) (fun o _ => vcost (family L).coefficient o) x ≤
      20 * (family L).coefficient * Real.sqrt N := by
  have hC := (family L).nonneg
  unfold emptyBranch
  rw [rawCharge_relabel]
  have hc := (family L).cost N 1 x
  push_cast at hc
  have hs : ∑ v, ((family L).trial N 1).prob x v *
      vcost (family L).coefficient
        (if v = 0 then none else some (Sum.inr (rankLift.lift v)) : Label k N) ≤
      16 * (family L).coefficient * Real.sqrt N := by
    apply sum_prob_mul_le
    intro v
    split_ifs
    · simp only [vcost]
      positivity
    · simp only [vcost, le_refl]
  have hsN := Real.sqrt_nonneg (N : ℝ)
  linarith

/-- A pivot after a guarded hull costs at most `(68 C_R + 8) √(W + 1) + 2`. -/
private theorem pivotOf_charge (N : ℕ) {W : ℝ} (hW : 0 ≤ W) (e : Option (Fin N × Fin N))
    (x : Fin N → Option (Fin (k + 1))) :
    rawCharge (pivotOf L N W e) (fun o _ => vcost (family L).coefficient o) x ≤
      (68 * (family L).coefficient + 8) * Real.sqrt (W + 1) + 2 := by
  have hC := (family L).nonneg
  have h0 : (0 : ℝ) ≤ (68 * (family L).coefficient + 8) * Real.sqrt (W + 1) + 2 := by
    positivity
  rcases e with _ | e
  · rw [pivotOf, rawCharge_pure]
    exact h0
  · rw [pivotOf]
    split_ifs with hg
    · rw [rawCharge_relabel]
      obtain ⟨hlt, hle⟩ := hg
      have hspan : (((pivotPair e).2.val - (pivotPair e).1.val : ℕ) : ℝ) ≤ W + 1 := by
        simp only [pivotPair, Fin.val_succ, Fin.val_castSucc]
        rw [show e.2.val + 1 - e.1.val = (e.2.val - e.1.val) + 1 by omega]
        push_cast
        linarith
      have hsq := Real.sqrt_le_sqrt hspan
      have hc := recoverProduct_cost (ψ k t) rankLift (letter k) (family L).toBlocks
        (pivotPair e).1 (pivotPair e).2 1 x
      have hcoef : (family L).toBlocks.coefficient = (family L).coefficient := rfl
      rw [hcoef] at hc
      push_cast at hc
      have hs : ∑ p, (recoverProduct (ψ k t) rankLift (letter k) (family L).toBlocks
          (pivotPair e).1 (pivotPair e).2 1).prob x p *
          vcost (family L).coefficient
            (some (Sum.inl ((pivotPair e).1, (pivotPair e).2, p)) : Label k N) ≤
          (64 * (family L).coefficient + 8) * Real.sqrt (W + 1) := by
        apply sum_prob_mul_le
        intro p
        simp only [vcost]
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      have h2 : (family L).coefficient * 2 *
          Real.sqrt (((pivotPair e).2.val - (pivotPair e).1.val : ℕ) : ℝ) ≤
          (family L).coefficient * 2 * Real.sqrt (W + 1) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith
    · rw [rawCharge_pure]
      exact h0

/-- Isolation after one mask: the finder cap and the pivot charge. -/
private theorem isoBranch_charge (N i : ℕ) (σ : Mask (denseBase N) (isoFactor * 2 ^ i))
    (x : Fin N → Option (Fin (k + 1))) :
    rawCharge (isoBranch I L F N i σ) (fun o _ => vcost (family L).coefficient o) x ≤
      2 * (max (F.A (1 / 4)) 0 * (((isoFactor * 2 ^ i : ℕ) : ℝ) ^ (I.θ / 2) *
        (((N - 1 : ℕ) : ℝ) * isoAllow t N i) ^ (1 / 4 : ℝ) *
          ellog ((isoFactor * 2 ^ i : ℕ) : ℝ) ^ F.d)) +
      ((68 * (family L).coefficient + 8) * Real.sqrt (isoAllow t N i + 1) + 2) := by
  have hW : 0 ≤ isoAllow t N i := by
    unfold isoAllow allowance isoFactor
    have := volConst_nonneg t
    have := volFactor_pos
    positivity
  have hC := (family L).nonneg
  have hX : 0 ≤ ((isoFactor * 2 ^ i : ℕ) : ℝ) ^ (I.θ / 2) *
      (((N - 1 : ℕ) : ℝ) * isoAllow t N i) ^ (1 / 4 : ℝ) *
        ellog ((isoFactor * 2 ^ i : ℕ) : ℝ) ^ F.d := by
    have := ellog_pow_pos F.d (Nat.cast_nonneg (isoFactor * 2 ^ i))
    positivity
  have hA : 0 ≤ max (F.A (1 / 4)) 0 * (((isoFactor * 2 ^ i : ℕ) : ℝ) ^ (I.θ / 2) *
      (((N - 1 : ℕ) : ℝ) * isoAllow t N i) ^ (1 / 4 : ℝ) *
        ellog ((isoFactor * 2 ^ i : ℕ) : ℝ) ^ F.d) :=
    mul_nonneg (le_max_right _ _) hX
  unfold isoBranch
  split_ifs with hg
  · rw [rawCharge_bind]
    have hcost := F.cost (1 / 4) N (isoFactor * 2 ^ i) (isoBlock_pos i) σ (isoAllow t N i) x
      (by norm_num) hg.1 hg.2
    have hcost' : (F.finder (1 / 4) N (isoFactor * 2 ^ i) (isoBlock_pos i) σ
        (isoAllow t N i)).cost x ≤ max (F.A (1 / 4)) 0 *
          (((isoFactor * 2 ^ i : ℕ) : ℝ) ^ (I.θ / 2) *
            (((N - 1 : ℕ) : ℝ) * isoAllow t N i) ^ (1 / 4 : ℝ) *
              ellog ((isoFactor * 2 ^ i : ℕ) : ℝ) ^ F.d) := by
      refine hcost.trans ?_
      calc F.A (1 / 4) * ((isoFactor * 2 ^ i : ℕ) : ℝ) ^ (I.θ / 2) *
            (((N - 1 : ℕ) : ℝ) * isoAllow t N i) ^ (1 / 4 : ℝ) *
              ellog ((isoFactor * 2 ^ i : ℕ) : ℝ) ^ F.d
          = F.A (1 / 4) * (((isoFactor * 2 ^ i : ℕ) : ℝ) ^ (I.θ / 2) *
            (((N - 1 : ℕ) : ℝ) * isoAllow t N i) ^ (1 / 4 : ℝ) *
              ellog ((isoFactor * 2 ^ i : ℕ) : ℝ) ^ F.d) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hX
    have hs := sum_prob_mul_le
      (F.finder (1 / 4) N (isoFactor * 2 ^ i) (isoBlock_pos i) σ (isoAllow t N i)) x _
      (fun e => pivotOf_charge L N hW e x)
    linarith
  · rw [rawCharge_pure]
    simp only [vcost]
    positivity

/-- Fresh isolation: the mask average of the one-mask charges. -/
private theorem isolation_charge (N i : ℕ) (x : Fin N → Option (Fin (k + 1))) :
    rawCharge (isolation I L F N i) (fun o _ => vcost (family L).coefficient o) x ≤
      2 * (max (F.A (1 / 4)) 0 * (((isoFactor * 2 ^ i : ℕ) : ℝ) ^ (I.θ / 2) *
        (((N - 1 : ℕ) : ℝ) * isoAllow t N i) ^ (1 / 4 : ℝ) *
          ellog ((isoFactor * 2 ^ i : ℕ) : ℝ) ^ F.d)) +
      ((68 * (family L).coefficient + 8) * Real.sqrt (isoAllow t N i + 1) + 2) := by
  unfold isolation
  rw [afterMask_rawCharge]
  exact (stratifiedAverage_mono fun σ => isoBranch_charge I L F N i σ x).trans
    (stratifiedAverage_const (isoBlock_pos i) _).le

/-- Every branch: EMPTY costs `20 C_R √N`; isolation after a stop at `2^i` costs
`K √N (2^i)^{-α} ellog (128 · 2^i)^d + 68 C_R + 10`; FAIL costs nothing. -/
private theorem branch_charge (N : ℕ) (x : Fin N → Option (Fin (k + 1)))
    (o : Fin (stages N + 1)) :
    rawCharge (branch I L F N o) (fun o _ => vcost (family L).coefficient o) x ≤
      20 * (family L).coefficient * Real.sqrt N * (if o = 0 then 1 else 0) +
        (68 * (family L).coefficient + 10) +
        isoConst (F.A (1 / 4)) I.θ (family L).coefficient t * Real.sqrt N *
          (if o.val < stages N then isoScale (alpha I.θ) F.d o.val else 0) := by
  unfold isoScale
  have hC := (family L).nonneg
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hiso0 : 0 ≤ isoConst (F.A (1 / 4)) I.θ (family L).coefficient t := by
    unfold isoConst
    have := one_le_volume t
    have : (0 : ℝ) ≤ max (F.A (1 / 4)) 0 := le_max_right _ _
    positivity
  have hg0 : 0 ≤ (if o.val < stages N then
      ((2 : ℝ) ^ o.val) ^ (-alpha I.θ) * ellog (128 * 2 ^ o.val) ^ F.d else 0) := by
    split_ifs
    · have := ellog_pow_pos F.d (by positivity : (0 : ℝ) ≤ 128 * 2 ^ o.val)
      positivity
    · exact le_rfl
  have hrest : 0 ≤ isoConst (F.A (1 / 4)) I.θ (family L).coefficient t * Real.sqrt N *
      (if o.val < stages N then
        ((2 : ℝ) ^ o.val) ^ (-alpha I.θ) * ellog (128 * 2 ^ o.val) ^ F.d else 0) := by
    positivity
  unfold branch
  by_cases h0 : o.val = 0
  · rw [ite_eq_left h0, ite_eq_left (Fin.ext h0 : o = 0), mul_one]
    have := emptyBranch_charge L N x
    linarith
  · have ho : ¬ o = 0 := fun h => h0 (by rw [h]; rfl)
    rw [ite_eq_right h0, ite_eq_right ho, mul_zero, zero_add]
    by_cases hlt : o.val < stages N
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      have hch := isolation_charge I L F N o.val x
      have hcap := iso_cap_le I.θ t N o.val
      have hsq := iso_sqrt_le I.θ_nonneg t N o.val
      have hcast : ((isoFactor * 2 ^ o.val : ℕ) : ℝ) = 128 * 2 ^ o.val := by
        simp [isoFactor]
      rw [hcast] at hch hcap
      set E := ellog (128 * 2 ^ o.val) ^ F.d with hE
      have hE1 : 1 ≤ E := one_le_pow₀ (one_le_ellog (by positivity))
      set P := ((2 : ℝ) ^ o.val) ^ (-alpha I.θ) with hP
      have hP0 : 0 ≤ P := by positivity
      set A := max (F.A (1 / 4)) 0 with hA
      have hA0 : 0 ≤ A := le_max_right _ _
      set KF := (128 : ℝ) ^ (I.θ / 2) * (volFactor * (1 + volConst t) / 128) ^ (1 / 4 : ℝ)
        with hKF
      set KW := Real.sqrt (volFactor * (1 + volConst t) / 128) with hKW
      have hKW0 : 0 ≤ KW := Real.sqrt_nonneg _
      have h1 : 2 * (A * ((128 * 2 ^ o.val) ^ (I.θ / 2) *
          (((N - 1 : ℕ) : ℝ) * isoAllow t N o.val) ^ (1 / 4 : ℝ) * E)) ≤
          2 * A * KF * Real.sqrt N * P * E := by
        have := mul_le_mul_of_nonneg_right hcap (by linarith : (0 : ℝ) ≤ E)
        have := mul_le_mul_of_nonneg_left this hA0
        linarith
      have h2 : (68 * (family L).coefficient + 8) * Real.sqrt (isoAllow t N o.val + 1) ≤
          (68 * (family L).coefficient + 8) * KW * Real.sqrt N * P * E +
            (68 * (family L).coefficient + 8) := by
        have h3 : KW * Real.sqrt N * P ≤ KW * Real.sqrt N * P * E :=
          le_mul_of_one_le_right (by positivity) hE1
        have := mul_le_mul_of_nonneg_left hsq (by positivity :
          (0 : ℝ) ≤ 68 * (family L).coefficient + 8)
        nlinarith
      have h4 : isoConst (F.A (1 / 4)) I.θ (family L).coefficient t * Real.sqrt N * (P * E) =
          2 * A * KF * Real.sqrt N * P * E +
            (68 * (family L).coefficient + 8) * KW * Real.sqrt N * P * E := by
        rw [isoConst]
        ring
      linarith
    · rw [ite_eq_right hlt, ite_eq_right hlt, rawCharge_pure]
      simp only [vcost, mul_zero, add_zero]
      positivity

/-! ### The stage detectors -/

/-- Every threshold below `thresholds N` has balanced cost at least one. -/
private theorem detectors_hone {N i : ℕ} (hN : 0 < N) (σ : Mask (denseBase N) (2 ^ i)) {h : ℕ}
    (hh : h < thresholds N) :
    1 ≤ posFactor I (Nat.two_pow_pos i) σ / ((2 : ℝ) ^ h) ^ saving I *
      (negFactor I (2 ^ i) * Real.sqrt (kappa (Nat.two_pow_pos i) σ + stageAllow t N i)) := by
  have hκ : 1 ≤ kappa (Nat.two_pow_pos i) σ := le_max_right _ _
  set κ := kappa (Nat.two_pow_pos i) σ with hκdef
  have hb : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hE : 1 ≤ ellog ((2 : ℝ) ^ i) ^ I.c := one_le_pow₀ (one_le_ellog (by positivity))
  have hC : 1 ≤ max I.C 1 := le_max_right _ _
  have hbθ : 1 ≤ ((2 : ℝ) ^ i) ^ I.θ := Real.one_le_rpow hb I.θ_nonneg
  have hW0 := stageAllow_nonneg t N i
  have hbW := two_pow_mul_stageAllow t N i
  have hcA := one_le_volume t
  have hNL : (N : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
    ring
  have hL0 : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hprod : (N : ℝ) ≤ 2 ^ i * κ * (κ + stageAllow t N i) := by
    have e : 2 ^ i * κ * (κ + stageAllow t N i) =
        2 ^ i * κ * κ + κ * (2 ^ i * stageAllow t N i) := by ring
    rw [e, hbW]
    have h1 : 1 ≤ 2 ^ i * κ * κ := by
      have := one_le_mul_of_one_le_of_one_le hb hκ
      exact one_le_mul_of_one_le_of_one_le this hκ
    have h2 : ((N - 1 : ℕ) : ℝ) ≤ κ * (volFactor * (1 + volConst t) * ((N - 1 : ℕ) : ℝ)) := by
      have h3 := mul_le_mul_of_nonneg_right hcA hL0
      have h4 : 0 ≤ volFactor * (1 + volConst t) * ((N - 1 : ℕ) : ℝ) := by positivity
      nlinarith
    linarith
  have h2h : (2 : ℝ) ^ h ≤ N := by
    have : 2 ^ h ≤ N :=
      (Nat.pow_le_pow_right (by norm_num) (by unfold thresholds at hh; omega)).trans
        (Nat.pow_log_le_self 2 hN.ne')
    exact_mod_cast this
  have hδ : saving I ≤ 1 / 2 := min_le_right _ _
  have hpow : ((2 : ℝ) ^ h) ^ saving I ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    calc ((2 : ℝ) ^ h) ^ saving I ≤ ((2 : ℝ) ^ h) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hδ
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h2h (by norm_num)
  have hpos : 0 < ((2 : ℝ) ^ h) ^ saving I := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, one_mul]
  have ha : 1 ≤ max I.C 1 * ellog ((2 : ℝ) ^ i) ^ I.c := one_le_mul_of_one_le_of_one_le hC hE
  have hc : 1 ≤ max I.C 1 * ((2 : ℝ) ^ i) ^ I.θ * ellog ((2 : ℝ) ^ i) ^ I.c :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hbθ) hE
  have hXY : 0 ≤ Real.sqrt (2 ^ i * κ) * Real.sqrt (κ + stageAllow t N i) := by positivity
  calc ((2 : ℝ) ^ h) ^ saving I ≤ Real.sqrt N := hpow
    _ ≤ Real.sqrt (2 ^ i * κ * (κ + stageAllow t N i)) := Real.sqrt_le_sqrt hprod
    _ = Real.sqrt (2 ^ i * κ) * Real.sqrt (κ + stageAllow t N i) :=
        Real.sqrt_mul (by positivity) _
    _ = 1 * (Real.sqrt (2 ^ i * κ) * Real.sqrt (κ + stageAllow t N i)) := (one_mul _).symm
    _ ≤ (max I.C 1 * ellog ((2 : ℝ) ^ i) ^ I.c) *
          (max I.C 1 * ((2 : ℝ) ^ i) ^ I.θ * ellog ((2 : ℝ) ^ i) ^ I.c) *
          (Real.sqrt (2 ^ i * κ) * Real.sqrt (κ + stageAllow t N i)) :=
        mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le ha hc) hXY
    _ = posFactor I (Nat.two_pow_pos i) σ *
          (negFactor I (2 ^ i) * Real.sqrt (κ + stageAllow t N i)) := by
        unfold posFactor negFactor
        simp only [Nat.cast_pow, Nat.cast_ofNat]
        ring

/-- The detector scale of stage `i` is at most `K √N (2^i)^{-α} ellog (2^i)^c`, uniformly in
the mask. -/
private theorem detectorScale_le {N i : ℕ} (hN : 0 < N) (hi : i < stages N)
    (σ : Mask (denseBase N) (2 ^ i)) :
    detectorScale (negFactor I (2 ^ i)) (posFactor I (Nat.two_pow_pos i) σ)
        (kappa (Nat.two_pow_pos i) σ) (stageAllow t N i) errExp 1 ≤
      detConst I.C t * Real.sqrt N * ((2 : ℝ) ^ i) ^ (-alpha I.θ) *
        ellog ((2 : ℝ) ^ i) ^ I.c := by
  have hκ1 : 1 ≤ kappa (Nat.two_pow_pos i) σ := le_max_right _ _
  have hκ := kappa_le N i σ
  set κ := kappa (Nat.two_pow_pos i) σ with hκdef
  set b : ℝ := 2 ^ i with hbdef
  set W := stageAllow t N i with hWdef
  set cA := volFactor * (1 + volConst t) with hcAdef
  set Lr : ℝ := ((N - 1 : ℕ) : ℝ) with hLr
  set KN : ℝ := (2 ^ 13 + 1) * (1 + cA + 2 ^ 13) with hKN
  set C' := max I.C 1 with hC'
  set E := ellog b ^ I.c with hE
  have hb1 : 1 ≤ b := one_le_pow₀ (by norm_num)
  have hb0 : 0 < b := by linarith
  have hcA : 1 ≤ cA := one_le_volume t
  have hbW : b * W = cA * Lr := two_pow_mul_stageAllow t N i
  have hW0 : 0 ≤ W := stageAllow_nonneg t N i
  have hL0 : 0 ≤ Lr := Nat.cast_nonneg _
  have hLN : Lr ≤ N := by
    rw [hLr]
    exact_mod_cast Nat.sub_le N 1
  have hbN : b ≤ 2 ^ 13 * N := two_pow_le_of_stage hN hi
  have hC0 : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hE0 : 0 < E := ellog_pow_pos I.c hb0.le
  have hbκ' : b * κ ≤ Lr + b := by
    have := mul_le_mul_of_nonneg_left hκ hb0.le
    rwa [mul_add, mul_div_cancel₀ _ hb0.ne', mul_one] at this
  have hbκ : b * κ ≤ (2 ^ 13 + 1) * N := by linarith
  have hbκW : b * (κ + W) ≤ (1 + cA + 2 ^ 13) * N := by
    rw [mul_add, hbW]
    have := mul_le_mul_of_nonneg_left hLN (by linarith : (0 : ℝ) ≤ cA)
    nlinarith
  have hprod : (b * κ) * ((κ + W) * b) ≤ KN * (N : ℝ) ^ 2 := by
    calc (b * κ) * ((κ + W) * b) = (b * κ) * (b * (κ + W)) := by ring
      _ ≤ ((2 ^ 13 + 1) * N) * ((1 + cA + 2 ^ 13) * N) :=
          mul_le_mul hbκ hbκW (by positivity) (by positivity)
      _ = KN * (N : ℝ) ^ 2 := by rw [hKN]; ring
  have hsq : Real.sqrt (b * κ) * Real.sqrt (κ + W) ≤ Real.sqrt KN * N / Real.sqrt b := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hb0), mul_assoc,
      ← Real.sqrt_mul (by positivity : 0 ≤ κ + W) b, ← Real.sqrt_mul (by positivity)]
    calc Real.sqrt (b * κ * ((κ + W) * b)) ≤ Real.sqrt (KN * (N : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt hprod
      _ = Real.sqrt KN * N := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg N)]
  set Y := C' * E * Real.sqrt (Real.sqrt KN) * Real.sqrt N * b ^ (-alpha I.θ) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hY2 : Y ^ 2 = C' ^ 2 * E ^ 2 * b ^ I.θ * (Real.sqrt KN * N / Real.sqrt b) := by
    rw [hY, mul_pow, mul_pow, mul_pow, mul_pow, rpow_neg_alpha_sq hb0,
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hA : posFactor I (Nat.two_pow_pos i) σ * (negFactor I (2 ^ i) * Real.sqrt (κ + W)) ≤
      Y ^ 2 := by
    rw [hY2]
    have e : posFactor I (Nat.two_pow_pos i) σ * (negFactor I (2 ^ i) * Real.sqrt (κ + W)) =
        C' ^ 2 * E ^ 2 * b ^ I.θ * (Real.sqrt (b * κ) * Real.sqrt (κ + W)) := by
      unfold posFactor negFactor
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  unfold detectorScale
  have hs : Real.sqrt (posFactor I (Nat.two_pow_pos i) σ *
      (negFactor I (2 ^ i) * Real.sqrt (κ + W))) ≤ Y := by
    calc _ ≤ Real.sqrt (Y ^ 2) := Real.sqrt_le_sqrt hA
      _ = Y := Real.sqrt_sq hY0
  have h7 : ((errExp + 1 : ℕ) : ℝ) = 7 := by
    unfold errExp
    norm_num
  rw [h7]
  calc 32768 * 7 * Real.sqrt (posFactor I (Nat.two_pow_pos i) σ *
        (negFactor I (2 ^ i) * Real.sqrt (κ + W))) ≤ 32768 * 7 * Y := by linarith
    _ = detConst I.C t * Real.sqrt N * b ^ (-alpha I.θ) * E := by
        rw [hY, detConst]
        ring

/-- The geometric caps of the stage detectors. -/
private theorem stage_cap {N i : ℕ} (hN : 0 < N) (hi : i < stages N)
    (x : Fin N → Option (Fin (k + 1))) (σ : Mask (denseBase N) (2 ^ i)) {h : ℕ}
    (hh : h < thresholds N) :
    (Preparation.ofTrial ((detectors I N i σ).trial h)).cost x ≤
      detConst I.C t * Real.sqrt N * ((2 : ℝ) ^ i) ^ (-alpha I.θ) * ellog ((2 : ℝ) ^ i) ^ I.c *
        ((h : ℝ) + 1) * ((2 : ℝ) ^ (-(saving I / 2))) ^ h := by
  have hb := (detectors I N i σ).budget_geometric h (detectors_hone I hN σ hh)
  have hd := detectorScale_le I hN hi σ
  change (((detectors I N i σ).trial h).q : ℝ) ≤ _
  have h0 : 0 ≤ ((h : ℝ) + 1) * ((2 : ℝ) ^ (-(saving I / 2))) ^ h := by positivity
  calc _ ≤ _ := hb
    _ ≤ _ := by
        rw [mul_assoc, mul_assoc (detConst I.C t * _ * _ * _)]
        exact mul_le_mul_of_nonneg_right hd h0

/-! ### Count-scale estimation -/

/-- The expected work of stage `i`: the cap `K √N (2^i)^{-α} ellog (2^i)^c / (1 - q)^2` times
the density bound at mean `s / 2^i ≥ 2`, and the cap itself below mean two. -/
private theorem stage_cost_bound {N i : ℕ} (hN : 0 < N) (hi : i < stages N)
    (x : Fin N → Option (Fin (k + 1))) (hRN : ((denseNode N).sources x t).card ≤ N - 1)
    {Ks : ℝ} (hKs : ∀ μ η : ℝ, 2 ≤ μ → 0 ≤ η → η ≤ 1 →
      Real.exp (-(μ / 8)) +
          ((Nat.log 2 ⌊μ / 2⌋₊ : ℝ) + 1) * ((2 : ℝ) ^ (-(saving I / 2))) ^ Nat.log 2 ⌊μ / 2⌋₊ +
          η / ((2 : ℝ) ^ Nat.log 2 ⌊μ / 2⌋₊ + 1) ^ 1 ≤
        Ks * ellog μ * μ ^ (-(saving I / 2))) :
    (stage (denseBase N) (Nat.two_pow_pos i) (thresholds N)
        (fun σ h => Preparation.ofTrial ((detectors I N i σ).trial h))).cost x ≤
      detConst I.C t * Real.sqrt N * ((2 : ℝ) ^ i) ^ (-alpha I.θ) * ellog ((2 : ℝ) ^ i) ^ I.c /
        (1 - (2 : ℝ) ^ (-(saving I / 2))) ^ 2 *
          (max Ks 2 * prof (saving I) (max (((denseNode N).sources x t).card : ℝ) 1) i) := by
  set R := (denseNode N).sources x t with hR
  set K := detConst I.C t * Real.sqrt N * ((2 : ℝ) ^ i) ^ (-alpha I.θ) *
    ellog ((2 : ℝ) ^ i) ^ I.c with hK
  set q : ℝ := (2 : ℝ) ^ (-(saving I / 2)) with hq
  set s : ℝ := max (R.card : ℝ) 1 with hs
  have hδ0 : 0 < saving I := lt_min I.δ_pos (by norm_num)
  have hδ2 : saving I ≤ 1 / 2 := min_le_right _ _
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hK0 : 0 ≤ K := by
    have := ellog_pow_pos I.c (by positivity : (0 : ℝ) ≤ 2 ^ i)
    have : 0 ≤ detConst I.C t := by
      unfold detConst
      have : (0 : ℝ) ≤ max I.C 1 := le_trans zero_le_one (le_max_right _ _)
      positivity
    positivity
  have h1q : 0 < (1 - q) ^ 2 := by
    have : 0 < 1 - q := by linarith
    positivity
  have hKq : 0 ≤ K / (1 - q) ^ 2 := div_nonneg hK0 h1q.le
  have hcap : ∀ σ, ∀ h < thresholds N,
      (Preparation.ofTrial ((detectors I N i σ).trial h)).cost x ≤ K * ((h : ℝ) + 1) * q ^ h :=
    fun σ h hh => stage_cap I hN hi x σ hh
  have hs0 : 0 ≤ s := le_trans zero_le_one (le_max_right _ _)
  have hfac := stageFactor_le_prof (Ks := Ks) (by linarith : saving I ≤ 2) hs0 i
  have hb1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hb0 : (0 : ℝ) < 2 ^ i := by positivity
  by_cases hμ : 2 ≤ s / 2 ^ i
  · rw [ite_eq_left hμ] at hfac
    have h2s : 2 * (2 : ℝ) ^ i ≤ s := by rwa [le_div_iff₀ hb0] at hμ
    have hsR : s = R.card := max_one_eq_of_le hb1 h2s
    rw [hsR] at hμ hfac
    set μ : ℝ := (R.card : ℝ) / 2 ^ i with hμdef
    set j := Nat.log 2 ⌊μ / 2⌋₊ with hjdef
    have hjμ : (2 : ℝ) ^ j ≤ μ / 2 := two_pow_log_floor_le hμ
    have hRN' : (R.card : ℝ) ≤ N - 1 := by
      have : ((R.card : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hRN
      rwa [Nat.cast_sub hN, Nat.cast_one] at this
    have hμR : μ ≤ R.card := div_le_self (Nat.cast_nonneg _) hb1
    have hj : j < thresholds N := by
      have h2j : (2 : ℝ) ^ j ≤ N := by linarith
      have h2j' : 2 ^ j ≤ N := by exact_mod_cast h2j
      have := Nat.le_log_of_pow_le (by norm_num) h2j'
      unfold thresholds
      omega
    have hRP : ∀ e ∈ R, e.start ∈ denseBase N :=
      sources_start_mem x t (denseNode N) (denseNode_valid N)
    have hη0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ errExp := by positivity
    have hη1 : (1 / 2 : ℝ) ^ errExp ≤ 1 := by
      unfold errExp
      norm_num
    have hst := stage_cost_le (denseBase N) (Nat.two_pow_pos i) (thresholds N)
      (fun σ h => Preparation.ofTrial ((detectors I N i σ).trial h)) x R hRP
      (sources_start_inj x t (denseNode N)) hK0 hq0 hq1 hη0 1 hcap
      (fun σ h _ hh => detectors_false_no I N i σ x h hh) hj
      (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact hjμ)
    rw [Nat.cast_pow, Nat.cast_ofNat] at hst
    have hd := hKs μ ((1 / 2 : ℝ) ^ errExp) hμ hη0 hη1
    calc _ ≤ _ := hst
      _ = K / (1 - q) ^ 2 * (Real.exp (-(μ / 8)) + ((j : ℝ) + 1) * q ^ j +
            (1 / 2 : ℝ) ^ errExp / ((2 : ℝ) ^ j + 1) ^ 1) := by ring
      _ ≤ K / (1 - q) ^ 2 * (Ks * ellog μ * μ ^ (-(saving I / 2))) :=
          mul_le_mul_of_nonneg_left hd hKq
      _ ≤ _ := by
          rw [hsR]
          exact mul_le_mul_of_nonneg_left hfac hKq
  · rw [ite_eq_right hμ] at hfac
    have hst := stage_cost_uniform (denseBase N) (Nat.two_pow_pos i) (thresholds N)
      (fun σ h => Preparation.ofTrial ((detectors I N i σ).trial h)) x hK0 hq0 hq1 hcap
    calc _ ≤ _ := hst
      _ ≤ _ := le_mul_of_one_le_right hKq hfac

/-- A stop at stage `i`: at most the premature bound when `2 · 2^i ≤ max s 1`, at most one
otherwise. -/
private theorem stop_le {N i : ℕ} (hi : i < stages N) (x : Fin N → Option (Fin (k + 1)))
    (hRN : ((denseNode N).sources x t).card ≤ N - 1) :
    (scale I N).prob x (⟨i, hi⟩ : Fin (stages N)).castSucc ≤
      stopBound (max (((denseNode N).sources x t).card : ℝ) 1) i := by
  unfold stopBound
  set R := (denseNode N).sources x t with hR
  unfold scale scaleEstimator
  refine (firstNoPreparation_stop_le (stages N) _ x ⟨i, hi⟩).trans ?_
  split_ifs with h
  · have hb1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hsR := max_one_eq_of_le hb1 h
    rw [hsR] at h ⊢
    have hR1 : (1 : ℝ) ≤ R.card := by linarith
    have hRpos : 0 < R.card := by exact_mod_cast (lt_of_lt_of_le one_pos hR1)
    have hRlt : R.card < 2 ^ thresholds N :=
      lt_of_le_of_lt (hRN.trans (Nat.sub_le N 1)) (Nat.lt_pow_succ_log_self (by norm_num) N)
    have hst := stage_prob_none_le (denseBase N) (Nat.two_pow_pos i) (thresholds N)
      (fun σ h => Preparation.ofTrial ((detectors I N i σ).trial h)) x R
      (sources_start_mem x t (denseNode N) (denseNode_valid N))
      (sources_start_inj x t (denseNode N)) hRpos hRlt (by positivity) 1
      (fun σ h _ hh => detectors_false_no I N i σ x h hh)
    rw [Nat.cast_pow, Nat.cast_ofNat] at hst
    exact hst
  · exact Preparation.prob_le_one _ x _

/-- EMPTY has probability at most `2 (1/2)^6 / (m + 1)` on inputs with `m ≥ 1` events, hence at
most `2 decay D ζ_t m` on every input. -/
private theorem empty_le {N : ℕ} (x : Fin N → Option (Fin (k + 1)))
    (hRN : ((denseNode N).sources x t).card ≤ N - 1) (D : ℕ) :
    (scale I N).prob x 0 ≤ 2 * decay D (zeta I) (((denseNode N).sources x t).card : ℝ) := by
  set R := (denseNode N).sources x t with hR
  have hζ1 : zeta I ≤ 1 := by
    have := alpha_le_quarter I.θ_nonneg
    have : zeta I ≤ alpha I.θ := min_le_left _ _
    linarith
  have hm1 : (1 : ℝ) ≤ (R.card : ℝ) + 1 := by linarith [(Nat.cast_nonneg R.card : (0 : ℝ) ≤ _)]
  have hp : ((R.card : ℝ) + 1) ^ zeta I ≤ (R.card : ℝ) + 1 := by
    calc ((R.card : ℝ) + 1) ^ zeta I ≤ ((R.card : ℝ) + 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hm1 hζ1
      _ = _ := Real.rpow_one _
  have hdec : 1 / ((R.card : ℝ) + 1) ≤ decay D (zeta I) R.card := by
    unfold decay
    calc 1 / ((R.card : ℝ) + 1) ≤ 1 / ((R.card : ℝ) + 1) ^ zeta I :=
          one_div_le_one_div_of_le (by positivity) hp
      _ ≤ ellog R.card ^ D / ((R.card : ℝ) + 1) ^ zeta I :=
          div_le_div_of_nonneg_right (one_le_pow₀ (one_le_ellog (Nat.cast_nonneg _)))
            (by positivity)
  rcases Nat.eq_zero_or_pos R.card with h0 | hpos
  · have h1 := Preparation.prob_le_one (scale I N) x 0
    rw [h0, Nat.cast_zero, zero_add, div_one] at hdec
    rw [h0, Nat.cast_zero]
    linarith
  · have hM : 0 < stages N := by
      unfold stages
      omega
    have hRlt : R.card < 2 ^ thresholds N :=
      lt_of_le_of_lt (hRN.trans (Nat.sub_le N 1)) (Nat.lt_pow_succ_log_self (by norm_num) N)
    have hst := scaleEstimator_empty_le (denseBase N) (stages N) (thresholds N) hM
      (fun i σ h => Preparation.ofTrial ((detectors I N i.val σ).trial h)) x R
      (sources_start_mem x t (denseNode N) (denseNode_valid N)) hpos hRlt
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ errExp) 1
      (fun σ h _ hh => detectors_false_no I N 0 σ x h hh)
    have hη1 : (1 / 2 : ℝ) ^ errExp ≤ 1 := by
      unfold errExp
      norm_num
    calc (scale I N).prob x 0 ≤ 2 ^ 1 * (1 / 2 : ℝ) ^ errExp / ((R.card : ℝ) + 1) ^ 1 := hst
      _ ≤ 2 * (1 / ((R.card : ℝ) + 1)) := by
          rw [pow_one, pow_one, mul_one_div]
          gcongr
          linarith
      _ ≤ _ := by linarith

end Charges

/-! ### The load -/

/-- **The load** (`js:one-guess-load` on the dense base). -/
theorem load_bound (ht1 : 1 ≤ t) (ht : 2 * (t + 1) + k % 2 ≤ k) (I : LevelDual k t)
    (L : Ladder k t) (F : EligibleFinder k t I.θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ (N : ℕ) (_ : 0 < N) (x : Fin N → Option (Fin (k + 1))),
      rawCharge (densePrep I L F N).P (densePrep I L F N).vload x ≤
        C * Real.sqrt N * decay d (zeta I) (eventCount (ψ k t ∘ letter k) x) := by
  -- the exponents
  have hα : 0 < alpha I.θ := alpha_pos I.θ_lt
  have hα4 : alpha I.θ ≤ 1 / 4 := alpha_le_quarter I.θ_nonneg
  have hδ0 : 0 < saving I := lt_min I.δ_pos (by norm_num)
  have hδ2 : saving I ≤ 1 / 2 := min_le_right _ _
  have hζ : min (alpha I.θ) (saving I / 2) = zeta I := by
    unfold saving zeta
    rcases le_total I.δ (1 / 2) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, min_eq_left (by linarith), min_eq_left (by linarith)]
  have hζ0 : 0 < zeta I := zeta_pos I
  have hζα : zeta I ≤ alpha I.θ := min_le_left _ _
  have hζ2 : zeta I ≤ 1 / 2 := by linarith
  -- the constants of the dyadic sums
  obtain ⟨Ks, -, hKs⟩ := stage_density_bound hδ0 (a := 1) (by push_cast; linarith)
  obtain ⟨Kw1, hKw10, hKw1⟩ := scale_work_sum_le hα hδ0 I.c 1
  obtain ⟨Kw2, hKw20, hKw2⟩ := scale_work_sum_le hα hδ0 F.d 1
  obtain ⟨Kp, hKp0, hKp⟩ := premature_sum_le hα F.d 1 (by push_cast; linarith)
  have hCR0 : 0 ≤ (family L).coefficient := (family L).nonneg
  have hq1 : (2 : ℝ) ^ (-(saving I / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1q : 0 < (1 - (2 : ℝ) ^ (-(saving I / 2))) ^ 2 := by
    have : 0 < 1 - (2 : ℝ) ^ (-(saving I / 2)) := by linarith
    positivity
  have hE1 : 1 ≤ ellog 1 := one_le_ellog zero_le_one
  have hE128 : 1 ≤ ellog 128 := one_le_ellog (by norm_num)
  have hKD0 : 0 ≤ detConst I.C t := by
    unfold detConst
    have : (0 : ℝ) ≤ max I.C 1 := le_trans zero_le_one (le_max_right _ _)
    positivity
  have hK10 : 0 ≤ isoConst (F.A (1 / 4)) I.θ (family L).coefficient t := by
    unfold isoConst
    have := one_le_volume t
    have : (0 : ℝ) ≤ max (F.A (1 / 4)) 0 := le_max_right _ _
    positivity
  have hmaxKs : 0 ≤ max Ks 2 := le_trans (by norm_num) (le_max_right _ _)
  have hE1c : 0 ≤ ellog 1 ^ I.c := pow_nonneg (by linarith) _
  have hE128d : 0 ≤ ellog 128 ^ F.d := pow_nonneg (by linarith) _
  obtain ⟨A1, hA1, hA1def⟩ : ∃ A1 : ℝ, 0 ≤ A1 ∧ A1 = detConst I.C t /
      (1 - (2 : ℝ) ^ (-(saving I / 2))) ^ 2 * max Ks 2 * Kw1 * ellog 1 ^ I.c :=
    ⟨_, mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hKD0 h1q.le) hmaxKs) hKw10.le) hE1c,
      rfl⟩
  set D := I.c + F.d + 2 with hD
  have hE1D : 1 ≤ ellog 1 ^ D := one_le_pow₀ hE1
  refine ⟨2 * A1 * ellog 1 ^ D + 40 * (family L).coefficient +
      (68 * (family L).coefficient + 10) +
      isoConst (F.A (1 / 4)) I.θ (family L).coefficient t *
        (Kp * ellog 128 ^ F.d + 2 * (Kw2 * ellog 128 ^ F.d)) * ellog 1 ^ D, ?_, D,
      fun N hN x => ?_⟩
  · have : 0 ≤ isoConst (F.A (1 / 4)) I.θ (family L).coefficient t *
        (Kp * ellog 128 ^ F.d + 2 * (Kw2 * ellog 128 ^ F.d)) * ellog 1 ^ D := by
      have := mul_nonneg hKp0.le hE128d
      have := mul_nonneg hKw20.le hE128d
      exact mul_nonneg (mul_nonneg hK10 (by linarith)) (by linarith)
    have := mul_nonneg hA1 (by linarith : (0 : ℝ) ≤ ellog 1 ^ D)
    linarith
  -- the input
  have hRN : ((denseNode N).sources x t).card ≤ N - 1 := sourceCount_dense_le t x
  have hm : ((denseNode N).sources x t).card = eventCount (ψ k t ∘ letter k) x :=
    sourceCount_dense ht1 (by omega) x
  rw [← hm]
  set R := (denseNode N).sources x t with hR
  set s : ℝ := max (R.card : ℝ) 1 with hs
  have hs1 : 1 ≤ s := le_max_right _ _
  set Δ := decay D (zeta I) (R.card : ℝ) with hΔ
  have hZ : 1 ≤ Real.sqrt N * Δ := one_le_sqrt_mul_decay D hζ2 (by omega)
  have hsΔ : decay D (zeta I) s ≤ ellog 1 ^ D * Δ := decay_max_one_le D hζ0.le R.card
  have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hdec : ∀ d : ℕ, d ≤ D → ∀ γ : ℝ, zeta I ≤ γ → decay d γ s ≤ ellog 1 ^ D * Δ :=
    fun d hd γ hγ => (decay_mono (by linarith) hd hγ).trans hsΔ
  -- the decomposition of the load
  change rawCharge (sampler I L F N) (fun o _ => vcost (family L).coefficient o) x ≤ _
  unfold sampler
  rw [rawCharge_bind]
  -- count-scale estimation
  have hcost : (scale I N).cost x ≤ A1 * Real.sqrt N * decay (I.c + 1 + 1) (zeta I) s := by
    have hsum := hKw1 1 s (stages N) zero_le_one hs1
    rw [hζ] at hsum
    have hterm : ∀ i : Fin (stages N),
        (stage (denseBase N) (Nat.two_pow_pos i.val) (thresholds N)
          (fun σ h => Preparation.ofTrial ((detectors I N i.val σ).trial h))).cost x ≤
        detConst I.C t * Real.sqrt N / (1 - (2 : ℝ) ^ (-(saving I / 2))) ^ 2 * max Ks 2 *
          (((2 : ℝ) ^ i.val) ^ (-alpha I.θ) * ellog (1 * 2 ^ i.val) ^ I.c *
            prof (saving I) s i.val) := by
      intro i
      have h := stage_cost_bound I hN i.isLt x hRN hKs
      rw [← hR, ← hs] at h
      rw [one_mul]
      calc _ ≤ _ := h
        _ = _ := by ring
    have hK : 0 ≤ detConst I.C t * Real.sqrt N / (1 - (2 : ℝ) ^ (-(saving I / 2))) ^ 2 *
        max Ks 2 := mul_nonneg (div_nonneg (mul_nonneg hKD0 hsN) h1q.le) hmaxKs
    unfold scale
    calc _ ≤ _ := scaleEstimator_cost_le _ _ _ _ x
      _ ≤ ∑ i : Fin (stages N), detConst I.C t * Real.sqrt N /
            (1 - (2 : ℝ) ^ (-(saving I / 2))) ^ 2 * max Ks 2 *
          (((2 : ℝ) ^ i.val) ^ (-alpha I.θ) * ellog (1 * 2 ^ i.val) ^ I.c *
            prof (saving I) s i.val) := Finset.sum_le_sum fun i _ => hterm i
      _ = detConst I.C t * Real.sqrt N / (1 - (2 : ℝ) ^ (-(saving I / 2))) ^ 2 * max Ks 2 *
          ∑ i ∈ Finset.range (stages N), ((2 : ℝ) ^ i) ^ (-alpha I.θ) *
            ellog (1 * 2 ^ i) ^ I.c * prof (saving I) s i := by
          rw [← Finset.mul_sum]
          congr 1
          exact Fin.sum_univ_eq_sum_range (fun i => ((2 : ℝ) ^ i) ^ (-alpha I.θ) *
            ellog (1 * 2 ^ i) ^ I.c * prof (saving I) s i) (stages N)
      _ ≤ detConst I.C t * Real.sqrt N / (1 - (2 : ℝ) ^ (-(saving I / 2))) ^ 2 * max Ks 2 *
          (Kw1 * ellog 1 ^ I.c * decay (I.c + 1 + 1) (zeta I) s) := by
          apply mul_le_mul_of_nonneg_left _ hK
          unfold prof
          exact hsum
      _ = _ := by
          rw [hA1def]
          ring
  -- the branches
  have hbranch : ∑ o, (scale I N).prob x o *
      rawCharge (branch I L F N o) (fun o _ => vcost (family L).coefficient o) x ≤
      20 * (family L).coefficient * Real.sqrt N * (scale I N).prob x 0 +
        (68 * (family L).coefficient + 10) +
        isoConst (F.A (1 / 4)) I.θ (family L).coefficient t * Real.sqrt N *
          ∑ i ∈ Finset.range (stages N), stopBound s i * isoScale (alpha I.θ) F.d i := by
    have hstep : ∀ o : Fin (stages N + 1), (scale I N).prob x o *
        rawCharge (branch I L F N o) (fun o _ => vcost (family L).coefficient o) x ≤
        (if o = 0 then 20 * (family L).coefficient * Real.sqrt N * (scale I N).prob x o
          else 0) + (68 * (family L).coefficient + 10) * (scale I N).prob x o +
        isoConst (F.A (1 / 4)) I.θ (family L).coefficient t * Real.sqrt N *
          ((scale I N).prob x o *
            (if o.val < stages N then isoScale (alpha I.θ) F.d o.val else 0)) := by
      intro o
      have hb := mul_le_mul_of_nonneg_left (branch_charge I L F N x o)
        ((scale I N).prob_nonneg x o)
      by_cases h0 : o = 0
      · rw [ite_eq_left h0] at hb ⊢
        linarith
      · rw [ite_eq_right h0] at hb ⊢
        linarith
    have hG : ∑ o : Fin (stages N + 1), (scale I N).prob x o *
        (if o.val < stages N then isoScale (alpha I.θ) F.d o.val else 0) ≤
        ∑ i ∈ Finset.range (stages N), stopBound s i * isoScale (alpha I.θ) F.d i := by
      rw [Fin.sum_univ_castSucc, Fin.val_last, ite_eq_right (lt_irrefl _), mul_zero, add_zero]
      calc ∑ i : Fin (stages N), (scale I N).prob x i.castSucc *
            (if i.castSucc.val < stages N then isoScale (alpha I.θ) F.d i.castSucc.val else 0)
          ≤ ∑ i : Fin (stages N), stopBound s i.val * isoScale (alpha I.θ) F.d i.val := by
            apply Finset.sum_le_sum
            intro i _
            rw [Fin.val_castSucc, ite_eq_left i.isLt]
            have h := stop_le I i.isLt x hRN
            rw [← hR, ← hs] at h
            exact mul_le_mul_of_nonneg_right h (isoScale_nonneg _ _ _)
        _ = _ := Fin.sum_univ_eq_sum_range
            (fun i => stopBound s i * isoScale (alpha I.θ) F.d i) (stages N)
    calc _ ≤ ∑ o : Fin (stages N + 1),
          ((if o = 0 then 20 * (family L).coefficient * Real.sqrt N * (scale I N).prob x o
            else 0) + (68 * (family L).coefficient + 10) * (scale I N).prob x o +
          isoConst (F.A (1 / 4)) I.θ (family L).coefficient t * Real.sqrt N *
            ((scale I N).prob x o *
              (if o.val < stages N then isoScale (alpha I.θ) F.d o.val else 0))) :=
          Finset.sum_le_sum fun o _ => hstep o
      _ = 20 * (family L).coefficient * Real.sqrt N * (scale I N).prob x 0 +
          (68 * (family L).coefficient + 10) +
          isoConst (F.A (1 / 4)) I.θ (family L).coefficient t * Real.sqrt N *
            ∑ o : Fin (stages N + 1), (scale I N).prob x o *
              (if o.val < stages N then isoScale (alpha I.θ) F.d o.val else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_univ _), ← Finset.mul_sum, ← Finset.mul_sum,
            Preparation.sum_prob, mul_one]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hG (mul_nonneg hK10 hsN)
          linarith
  -- the stops
  have hstops := stops_le (by linarith : saving I ≤ 2) F.d hKp hKw2 hs1 (stages N)
  rw [hζ] at hstops
  -- EMPTY
  have hP0 := empty_le I x hRN D
  rw [← hR, ← hΔ] at hP0
  -- combining
  have hd1 := hdec (I.c + 1 + 1) (by omega) (zeta I) le_rfl
  have hd2 := hdec F.d (by omega) (alpha I.θ) hζα
  have hd3 := hdec (F.d + 1 + 1) (by omega) (zeta I) le_rfl
  have f1 := mul_le_mul_of_nonneg_left hd1 (mul_nonneg hA1 hsN)
  have f2 := mul_le_mul_of_nonneg_left hP0
    (by positivity : 0 ≤ 20 * (family L).coefficient * Real.sqrt N)
  have f3 := mul_le_mul_of_nonneg_left hZ (by linarith : (0 : ℝ) ≤ 68 * (family L).coefficient + 10)
  have f4 := mul_le_mul_of_nonneg_left hstops (mul_nonneg hK10 hsN)
  have f5 := mul_le_mul_of_nonneg_left hd2
    (mul_nonneg (mul_nonneg (mul_nonneg hK10 hsN) hKp0.le) hE128d)
  have f6 := mul_le_mul_of_nonneg_left hd3
    (mul_nonneg (mul_nonneg (mul_nonneg hK10 hsN) hKw20.le) hE128d)
  nlinarith

end MonoidProduct.Jones.DenseSampler
