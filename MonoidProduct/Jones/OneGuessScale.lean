/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.OneGuess

/-!
# Count-scale estimation of the source sampler: work and stopping probabilities

`square-root-products-and-optimization.tex`, proof of `js:one-guess` ("Estimating the count
scale"), on a sub-host of a thinned dense host with base of `κ ≥ 1` addresses, scale `B`,
allowance `W` and `s` eligible level-`t` sources.  Write `A_W = B^β (κ (κ + W))^{1/4}`
(`SamplerBudget.allowanceCost`), `α = 1/4 - θ/2`, `γ = min (α, δ/2)`.

* `scale_cost_le`: the expected work of count-scale estimation is at most
  `K A_W (1 + log (B + 2))^c h(s)`, `h(s) = (1 + log (s + 2))^d / (s + 1)^γ`, on every input.
  The detectors of stage `i` act on the sub-host at block size `B 2^i`, whose base has at most
  `C κ / 2^i` addresses (`2^i ≤ 2^{14} κ`), with negative allowance `C_F (κ + W) / 2^i`; their
  balanced scale is `O(A_W (2^i)^{-α} (1 + log (B 2^i + 2))^c)` times the error exponent
  `⌊log₂ B⌋ + 8`.  A stage costs this cap times the density bound at mean `s / 2^i ≥ 2`
  (`SamplerBudget.stage_density_bound`), and `SamplerBudget.scale_work_sum_le` sums the stages.
* `scale_stop_le`: a stop at stage `i` has probability at most `stopBound s i`: the premature
  bound `exp (-μ/8) + 4 (1/2)^7 / μ`, `μ = s / 2^i`, when `2 · 2^i ≤ s` (`js:early-stop`), and
  `1` otherwise.
* `scale_empty_le`: on an input with `s ≥ 1`, the stop at block size one (EMPTY) has probability
  at most `1 / (B (s + 1))`: every source is selected, and the detector errors are at most
  `2^{-6} / (B (R + 1))`.
-/

set_option linter.unusedSectionVars false

namespace MonoidProduct.Jones.SourceSampling

open Finset QuantumQueryComplexity MonoidProduct.M2 MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.Infix.CappedQueryStopped
open Continuation SourceDetector ThresholdDetector SamplerBudget ScaleEstimation SourceIsolation
open DenseHost EligibleFinding RecordRecovery Lifting Transfer
open scoped BigOperators

variable {k t : ℕ}

/-- The bound on a stop at stage `i` with `s` sources: the premature bound when `2 · 2^i ≤ s`,
one otherwise. -/
noncomputable def stopBound (s : ℝ) (i : ℕ) : ℝ :=
  if 2 * (2 : ℝ) ^ i ≤ s then
    Real.exp (-((s / 2 ^ i) / 8)) + 4 * (1 / 2 : ℝ) ^ 7 / (s / 2 ^ i)
  else 1

/-! ### The sources of the sub-host -/

/-- The sources of the sub-host start in the whole thinned base. -/
private theorem scSources_start_mem {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (lo hi : ℕ) (E : Finset ℕ) (hE : E ⊆ pieceBase hB σ lo hi)
    (w : Fin N → Option (Fin (k + 1))) :
    ∀ e ∈ (subHost hB σ lo hi E).sources w t, e.start ∈ fullBase N hB σ := by
  intro e he
  have h1 : e.start ∈ E := (Finset.mem_filter.mp he).2
  exact pieceBase_subset hB σ lo hi (hE h1)

/-- There are at most `κ` sources: their starts are distinct eligible addresses. -/
private theorem scSources_card_le {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (lo hi : ℕ) (E : Finset ℕ) (hE : E ⊆ pieceBase hB σ lo hi)
    (w : Fin N → Option (Fin (k + 1))) :
    ((subHost hB σ lo hi E).sources w t).card ≤ baseCard hB σ lo hi := by
  rw [← starts_card (sources_start_inj w t (subHost hB σ lo hi E))]
  refine (Finset.card_le_card ?_).trans (Finset.card_le_card hE)
  intro z hz
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
  exact (Finset.mem_filter.mp he).2

/-- Fewer sources than `2 ^ thresholdsAt κ`. -/
private theorem scSources_lt {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (lo hi : ℕ) (E : Finset ℕ) (hE : E ⊆ pieceBase hB σ lo hi)
    (w : Fin N → Option (Fin (k + 1))) :
    ((subHost hB σ lo hi E).sources w t).card < 2 ^ thresholdsAt (baseCard hB σ lo hi) :=
  lt_of_le_of_lt (scSources_card_le hB σ lo hi E hE w)
    (Nat.lt_pow_succ_log_self (by norm_num) _)

/-! ### Stopping probabilities -/

/-- **A stop at stage `i`** has probability at most `stopBound s i`. -/
theorem scale_stop_le (ht1 : 1 ≤ t) (D : NodeDuals k t) {N B : ℕ} (hB : 0 < B)
    (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (W : ℕ) (w : Fin N → Option (Fin (k + 1))) (i : ℕ)
    (hiM : i < stagesAt (baseCard hB σ lo hi)) :
    (scale D ht1 hB σ lo hi E hlh hhi hE W).prob w
        (⟨i, hiM⟩ : Fin (stagesAt (baseCard hB σ lo hi))).castSucc ≤
      stopBound (sourceCount t (subHost hB σ lo hi E) w) i := by
  unfold stopBound sourceCount
  set R := (subHost hB σ lo hi E).sources w t with hR
  unfold scale scaleEstimator
  refine (firstNoPreparation_stop_le _ _ w ⟨i, hiM⟩).trans ?_
  split_ifs with h
  · have hb1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hR1 : (1 : ℝ) ≤ R.card := by linarith
    have hRpos : 0 < R.card := by exact_mod_cast (lt_of_lt_of_le one_pos hR1)
    have hst := stage_prob_none_le (fullBase N hB σ) (Nat.two_pow_pos i)
      (thresholdsAt (baseCard hB σ lo hi))
      (fun τ h => Preparation.ofTrial ((detectors D ht1 hB σ lo hi E hlh hhi hE W i τ).trial h))
      w R (scSources_start_mem hB σ lo hi E hE w) (sources_start_inj w t _) hRpos
      (scSources_lt hB σ lo hi E hE w) (by positivity) 1
      (fun τ h _ hh => detectors_false_no D ht1 hB σ lo hi E hlh hhi hE W i τ w h hh)
    rw [Nat.cast_pow, Nat.cast_ofNat] at hst
    refine hst.trans ?_
    have hμ : 0 < (R.card : ℝ) / 2 ^ i := by positivity
    have hη : (1 / 2 : ℝ) ^ errExpAt B ≤ (1 / 2) ^ 7 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold errExpAt; omega)
    rw [pow_one, pow_one]
    gcongr
  · exact Preparation.prob_le_one _ w _

/-- **EMPTY on an input with a source** has probability at most `1 / (B (s + 1))`. -/
theorem scale_empty_le (ht1 : 1 ≤ t) (D : NodeDuals k t) {N B : ℕ} (hB : 0 < B)
    (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (W : ℕ) (w : Fin N → Option (Fin (k + 1)))
    (hs : 1 ≤ sourceCount t (subHost hB σ lo hi E) w) :
    (scale D ht1 hB σ lo hi E hlh hhi hE W).prob w 0 ≤
      1 / ((B : ℝ) * ((sourceCount t (subHost hB σ lo hi E) w : ℝ) + 1)) := by
  unfold sourceCount at hs ⊢
  set R := (subHost hB σ lo hi E).sources w t with hR
  have hM : 0 < stagesAt (baseCard hB σ lo hi) := by
    unfold stagesAt
    omega
  have hst := scaleEstimator_empty_le (fullBase N hB σ) (stagesAt (baseCard hB σ lo hi))
    (thresholdsAt (baseCard hB σ lo hi)) hM
    (fun i τ h => Preparation.ofTrial ((detectors D ht1 hB σ lo hi E hlh hhi hE W i.val τ).trial h))
    w R (scSources_start_mem hB σ lo hi E hE w) hs (scSources_lt hB σ lo hi E hE w)
    (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ errExpAt B) 1
    (fun τ h _ hh => detectors_false_no D ht1 hB σ lo hi E hlh hhi hE W 0 τ w h hh)
  unfold scale
  refine hst.trans ?_
  have hη := errExpAt_le hB
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hR0 : (0 : ℝ) < (R.card : ℝ) + 1 := by positivity
  rw [pow_one, pow_one, div_le_div_iff₀ hR0 (by positivity)]
  have h2 : 2 * (1 / 2 : ℝ) ^ errExpAt B * B ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hη (by positivity : (0 : ℝ) ≤ 2 * B)
    rw [show 1 / (64 * (B : ℝ)) * (2 * B) = 1 / 32 by field_simp; norm_num] at this
    linarith
  nlinarith

/-! ### Real-number estimates -/

private theorem scEllog_pow_pos (d : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 < ellog s ^ d :=
  pow_pos (lt_of_lt_of_le one_pos (one_le_ellog hs)) d

private theorem scDecay_pos (d : ℕ) (γ : ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 < decay d γ s := by
  unfold decay
  have := scEllog_pow_pos d hs
  positivity

/-- Replacing `s` by `max s 1` costs at most the factor `ellog 1 ^ d`. -/
private theorem scDecay_max_one_le (d : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (m : ℕ) :
    decay d γ (max (m : ℝ) 1) ≤ ellog 1 ^ d * decay d γ m := by
  have hE1 : 1 ≤ ellog 1 ^ d := one_le_pow₀ (one_le_ellog zero_le_one)
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have h0 : 1 ≤ decay d γ ((0 : ℕ) : ℝ) := by
      unfold decay
      rw [Nat.cast_zero, zero_add, Real.one_rpow, div_one]
      exact one_le_pow₀ (one_le_ellog le_rfl)
    have h1 : decay d γ (max ((0 : ℕ) : ℝ) 1) ≤ ellog 1 ^ d := by
      rw [Nat.cast_zero, max_eq_right zero_le_one]
      unfold decay
      exact div_le_self (scEllog_pow_pos d zero_le_one).le (Real.one_le_rpow (by norm_num) hγ)
    nlinarith
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [max_eq_left hm1]
    have := scDecay_pos d γ (Nat.cast_nonneg m)
    nlinarith

/-- The dyadic profile factor of `scale_work_sum_le` with one logarithm. -/
private noncomputable def scProf (δ s : ℝ) (j : ℕ) : ℝ :=
  if (2 : ℝ) ^ j ≤ s then ellog (s / 2 ^ j) ^ 1 * (s / 2 ^ j) ^ (-(δ / 2)) else 1

private theorem scProf_nonneg (δ : ℝ) {s : ℝ} (hs : 0 ≤ s) (j : ℕ) : 0 ≤ scProf δ s j := by
  unfold scProf
  split_ifs
  · have := scEllog_pow_pos 1 (by positivity : 0 ≤ s / 2 ^ j)
    positivity
  · exact zero_le_one

/-- Below mean two, the profile factor is at least `1/2`. -/
private theorem scOne_le_two_prof {δ s : ℝ} (hδ : δ ≤ 2) (j : ℕ)
    (hμ : ¬ 2 ≤ s / 2 ^ j) : 1 ≤ 2 * scProf δ s j := by
  unfold scProf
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

/-- The stage factor (density bound above mean two, the cap below) against the profile. -/
private theorem scStageFactor_le_prof {δ s Ks : ℝ} (hδ : δ ≤ 2) (hs : 0 ≤ s) (j : ℕ) :
    (if 2 ≤ s / 2 ^ j then Ks * ellog (s / 2 ^ j) * (s / 2 ^ j) ^ (-(δ / 2)) else 1) ≤
      max Ks 2 * scProf δ s j := by
  split_ifs with h
  · have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have hj : (2 : ℝ) ^ j ≤ s := by rw [le_div_iff₀ h2j] at h; linarith
    unfold scProf
    rw [ite_eq_left hj, pow_one]
    have := scEllog_pow_pos 1 (by positivity : 0 ≤ s / 2 ^ j)
    rw [pow_one] at this
    have hp : 0 ≤ ellog (s / 2 ^ j) * (s / 2 ^ j) ^ (-(δ / 2)) := by positivity
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hp
  · have h1 := scOne_le_two_prof hδ j h
    have h2 := scProf_nonneg δ hs j
    nlinarith [le_max_right Ks 2]

/-- If `2 b ≤ max s 1` with `b ≥ 1`, then `max s 1 = s`. -/
private theorem scMax_one_eq_of_le {s : ℕ} {b : ℝ} (hb : 1 ≤ b) (h : 2 * b ≤ max (s : ℝ) 1) :
    max (s : ℝ) 1 = s := by
  apply max_eq_left
  by_contra hs
  rw [max_eq_right (le_of_lt (lt_of_not_ge hs))] at h
  linarith

/-- The error exponent costs a logarithm: `⌊log₂ B⌋ + 8 ≤ 10 (1 + log (B + 2))`. -/
private theorem scErrExp_le (B : ℕ) : ((errExpAt B + 1 : ℕ) : ℝ) ≤ 10 * ellog B := by
  have hE : 1 ≤ ellog B := one_le_ellog (Nat.cast_nonneg B)
  have hlog : (Nat.log 2 B : ℝ) ≤ 2 * ellog B := by
    rcases Nat.eq_zero_or_pos B with h0 | hpos
    · have hl0 : Nat.log 2 B = 0 := by rw [h0, Nat.log_zero_right]
      rw [hl0, Nat.cast_zero]
      linarith
    · have h2 : (2 : ℝ) ^ Nat.log 2 B ≤ B := by
        exact_mod_cast Nat.pow_log_le_self 2 hpos.ne'
      have hl := Real.log_le_log (by positivity) h2
      rw [Real.log_pow] at hl
      have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have hB0 : (0 : ℝ) < B := by exact_mod_cast hpos
      have hl3 : Real.log B ≤ Real.log ((B : ℝ) + 2) := Real.log_le_log hB0 (by linarith)
      have hn : (0 : ℝ) ≤ Nat.log 2 B := Nat.cast_nonneg _
      unfold ellog
      nlinarith
  unfold errExpAt
  push_cast
  linarith

/-- The balanced product of a stage: `√(√(B b k) (B b)^θ √(k + C_F (κ + W) / b))` is at most
`2^11 A_W b^{-α}` when `b k ≤ 2^15 κ`. -/
private theorem scBalanced_le (θ : ℝ) {B b k κ W : ℝ} (hB : 1 ≤ B) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (hκ : 1 ≤ κ) (hW : 0 ≤ W) (hbk : b * k ≤ 2 ^ 15 * κ) :
    Real.sqrt (Real.sqrt (B * b * k) * ((B * b) ^ θ * Real.sqrt (k + volFactor * (κ + W) / b)))
      ≤ 2 ^ 11 * allowanceCost θ B κ W * b ^ (-alpha θ) := by
  have hB0 : 0 < B := by linarith
  have hb0 : 0 < b := by linarith
  have hκ0 : 0 < κ := by linarith
  have key := threshold_cost_eq (θ := θ) (δ := 0) (b := B) (B := b) (k := κ) (W := W) (R := 1)
    hB0 hb0 hκ0 hW one_pos
  rw [Real.rpow_zero, div_one, zero_div, neg_zero, Real.rpow_zero, mul_one] at key
  have h1 : Real.sqrt (B * b * k) ≤ 2 ^ 8 * Real.sqrt (B * κ) := by
    have e : (2 : ℝ) ^ 8 * Real.sqrt (B * κ) = Real.sqrt ((2 ^ 8) ^ 2 * (B * κ)) := by
      rw [Real.sqrt_mul (sq_nonneg ((2 : ℝ) ^ 8)) (B * κ), Real.sqrt_sq (by positivity)]
    rw [e]
    apply Real.sqrt_le_sqrt
    have := mul_le_mul_of_nonneg_left hbk hB0.le
    nlinarith
  have h2 : Real.sqrt (k + volFactor * (κ + W) / b) ≤ 2 ^ 14 * Real.sqrt ((κ + W) / b) := by
    have e : (2 : ℝ) ^ 14 * Real.sqrt ((κ + W) / b) =
        Real.sqrt ((2 ^ 14) ^ 2 * ((κ + W) / b)) := by
      rw [Real.sqrt_mul (sq_nonneg ((2 : ℝ) ^ 14)) ((κ + W) / b), Real.sqrt_sq (by positivity)]
    rw [e]
    apply Real.sqrt_le_sqrt
    have hk' : k ≤ 2 ^ 15 * (κ + W) / b := by
      rw [le_div_iff₀ hb0]
      nlinarith
    unfold volFactor
    rw [show ((2 : ℝ) ^ 14) ^ 2 * ((κ + W) / b) =
      2 ^ 15 * (κ + W) / b + 2 ^ 24 * (κ + W) / b + (2 ^ 28 - 2 ^ 15 - 2 ^ 24) * ((κ + W) / b)
      by ring]
    have : 0 ≤ (2 ^ 28 - 2 ^ 15 - 2 ^ 24 : ℝ) * ((κ + W) / b) := by
      apply mul_nonneg (by norm_num) (by positivity)
    rw [mul_div_assoc] at hk' ⊢
    rw [mul_div_assoc]
    linarith
  have hP : 0 ≤ (B * b) ^ θ := by positivity
  have hprod : Real.sqrt (B * b * k) * ((B * b) ^ θ * Real.sqrt (k + volFactor * (κ + W) / b))
      ≤ (2 ^ 11) ^ 2 * ((B * b) ^ θ * Real.sqrt ((κ + W) / b) * Real.sqrt (B * κ)) := by
    calc _ ≤ (2 ^ 8 * Real.sqrt (B * κ)) * ((B * b) ^ θ * (2 ^ 14 * Real.sqrt ((κ + W) / b))) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hP) (by positivity) (by positivity)
      _ = _ := by ring
  calc _ ≤ Real.sqrt ((2 ^ 11) ^ 2 * ((B * b) ^ θ * Real.sqrt ((κ + W) / b) *
        Real.sqrt (B * κ))) := Real.sqrt_le_sqrt hprod
    _ = 2 ^ 11 * Real.sqrt ((B * b) ^ θ * Real.sqrt ((κ + W) / b) * Real.sqrt (B * κ)) := by
        rw [Real.sqrt_mul (sq_nonneg ((2 : ℝ) ^ 11)), Real.sqrt_sq (by positivity)]
    _ = _ := by rw [key]; ring

/-! ### The stage detectors -/

/-- The cap constant of the stage detectors. -/
private noncomputable def scDetConst (C : ℝ) : ℝ := 32768 * 10 * 2 ^ 11 * max C 1

private theorem scDetConst_nonneg (C : ℝ) : 0 ≤ scDetConst C := by
  unfold scDetConst
  have : (0 : ℝ) ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  positivity

/-- Stage block sizes are at most `2^13 κ`. -/
private theorem scTwo_pow_le {κ i : ℕ} (hκ : 1 ≤ κ) (hi : i < stagesAt κ) :
    2 ^ i ≤ 2 ^ 13 * κ := by
  have h1 : i ≤ Nat.log 2 κ + 13 := by
    unfold stagesAt at hi
    omega
  calc 2 ^ i ≤ 2 ^ (Nat.log 2 κ + 13) := Nat.pow_le_pow_right (by norm_num) h1
    _ = 2 ^ 13 * 2 ^ Nat.log 2 κ := by ring
    _ ≤ 2 ^ 13 * κ := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))

/-- The thinned base at stage `i` has at most `2^15 κ / 2^i` addresses. -/
private theorem scKappa_le {N B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) {lo hi : ℕ}
    (hhi : hi ≤ N - 1) {i : ℕ} (hiM : i < stagesAt (baseCard hB σ lo hi))
    (hκ : 1 ≤ baseCard hB σ lo hi) (τ : Mask (fullBase N hB σ) (2 ^ i)) :
    (2 : ℝ) ^ i * kappa (Nat.mul_pos hB (Nat.two_pow_pos i))
      (compMask hB σ (Nat.two_pow_pos i) τ) lo hi ≤ 2 ^ 15 * (baseCard hB σ lo hi : ℝ) := by
  set κ := baseCard hB σ lo hi with hκdef
  set c := (pieceBase (Nat.mul_pos hB (Nat.two_pow_pos i))
    (compMask hB σ (Nat.two_pow_pos i) τ) lo hi).card with hc
  set p := 2 ^ i with hp
  set m := (hi - lo) / (B * p) with hm
  have h1 : c ≤ m + 2 := pieceBase_card_le _ _ lo hi
  have h2 : hi - lo < B * (κ + 2) := length_lt_pieceBase hB σ hhi
  have h3 : p ≤ 2 ^ 13 * κ := scTwo_pow_le hκ hiM
  have h4 : p * m ≤ κ + 1 := by
    have ha : m * (B * p) ≤ hi - lo := Nat.div_mul_le_self _ _
    have hb : B * (p * m) < B * (κ + 2) := by
      calc B * (p * m) = m * (B * p) := by ring
        _ ≤ hi - lo := ha
        _ < B * (κ + 2) := h2
    have := Nat.lt_of_mul_lt_mul_left hb
    omega
  have h5 : p * c ≤ 2 ^ 15 * κ := by
    have := Nat.mul_le_mul_left p h1
    nlinarith
  have h6 : p ≤ 2 ^ 15 * κ := by omega
  have r5 : (2 : ℝ) ^ i * c ≤ 2 ^ 15 * κ := by exact_mod_cast h5
  have r6 : (2 : ℝ) ^ i ≤ 2 ^ 15 * κ := by exact_mod_cast h6
  unfold kappa
  rcases max_cases (c : ℝ) 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

/-- Every threshold below `thresholdsAt κ` has balanced cost at least one. -/
private theorem scStage_hone (D : NodeDuals k t) {N B : ℕ} (hB : 0 < B)
    (σ : Mask (denseBase N) B) (lo hi W i : ℕ) (τ : Mask (fullBase N hB σ) (2 ^ i))
    (hκ : 1 ≤ baseCard hB σ lo hi) {h : ℕ} (hh : h < thresholdsAt (baseCard hB σ lo hi)) :
    1 ≤ posFactor D (Nat.mul_pos hB (Nat.two_pow_pos i)) (compMask hB σ (Nat.two_pow_pos i) τ)
        lo hi / ((2 : ℝ) ^ h) ^ saving D *
      (negFactor D (B * 2 ^ i) * Real.sqrt (kappa (Nat.mul_pos hB (Nat.two_pow_pos i))
        (compMask hB σ (Nat.two_pow_pos i) τ) lo hi + stageAllow (baseCard hB σ lo hi) W i)) := by
  unfold posFactor negFactor
  set κ := baseCard hB σ lo hi with hκdef
  set k' := kappa (Nat.mul_pos hB (Nat.two_pow_pos i)) (compMask hB σ (Nat.two_pow_pos i) τ)
    lo hi with hk'
  have hk1 : 1 ≤ k' := le_max_right _ _
  set Wi := stageAllow κ W i with hWi
  have hW0 : 0 ≤ Wi := stageAllow_nonneg _ _ _
  have hb : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hXe : ((B * 2 ^ i : ℕ) : ℝ) = B * 2 ^ i := by push_cast; ring
  rw [hXe]
  set X : ℝ := (B : ℝ) * 2 ^ i with hX
  have hX1 : 1 ≤ X := by rw [hX]; nlinarith
  have hbW : 2 ^ i * Wi = volFactor * ((κ : ℝ) + W) := by
    rw [hWi]
    unfold stageAllow allowance
    field_simp
  have hκr : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hκW : (κ : ℝ) ≤ 2 ^ i * Wi := by
    rw [hbW]
    unfold volFactor
    have : (0 : ℝ) ≤ W := Nat.cast_nonneg W
    nlinarith
  have h2h : (2 : ℝ) ^ h ≤ κ := by
    have : 2 ^ h ≤ κ := (Nat.pow_le_pow_right (by norm_num)
      (by unfold thresholdsAt at hh; omega)).trans (Nat.pow_log_le_self 2 (by omega))
    exact_mod_cast this
  have hprod : (κ : ℝ) ≤ X * k' * (k' + Wi) := by
    have e1 : 2 ^ i * Wi ≤ X * (k' + Wi) := by
      rw [hX]
      nlinarith
    nlinarith
  have hδ : saving D ≤ 1 / 2 := min_le_right _ _
  have hpow : ((2 : ℝ) ^ h) ^ saving D ≤ Real.sqrt κ := by
    rw [Real.sqrt_eq_rpow]
    calc ((2 : ℝ) ^ h) ^ saving D ≤ ((2 : ℝ) ^ h) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hδ
      _ ≤ (κ : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h2h (by norm_num)
  have hpos : 0 < ((2 : ℝ) ^ h) ^ saving D := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, one_mul]
  have hE : 1 ≤ ellog X ^ D.c := one_le_pow₀ (one_le_ellog (by positivity))
  have hC : 1 ≤ max D.C 1 := le_max_right _ _
  have hXθ : 1 ≤ X ^ D.θ := Real.one_le_rpow hX1 D.θ_nonneg
  have ha : 1 ≤ max D.C 1 * ellog X ^ D.c := one_le_mul_of_one_le_of_one_le hC hE
  have hc : 1 ≤ max D.C 1 * X ^ D.θ * ellog X ^ D.c :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hXθ) hE
  have hXY : 0 ≤ Real.sqrt (X * k') * Real.sqrt (k' + Wi) := by positivity
  calc ((2 : ℝ) ^ h) ^ saving D ≤ Real.sqrt κ := hpow
    _ ≤ Real.sqrt (X * k' * (k' + Wi)) := Real.sqrt_le_sqrt hprod
    _ = Real.sqrt (X * k') * Real.sqrt (k' + Wi) := Real.sqrt_mul (by positivity) _
    _ = 1 * (Real.sqrt (X * k') * Real.sqrt (k' + Wi)) := (one_mul _).symm
    _ ≤ (max D.C 1 * ellog X ^ D.c) * (max D.C 1 * X ^ D.θ * ellog X ^ D.c) *
          (Real.sqrt (X * k') * Real.sqrt (k' + Wi)) :=
        mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le ha hc) hXY
    _ = _ := by ring

/-- The detector scale of stage `i` is at most `K A_W (1 + log (B + 2)) (2^i)^{-α}
(1 + log (B 2^i + 2))^c`, uniformly in the mask. -/
private theorem scDetectorScale_le (D : NodeDuals k t) {N B : ℕ} (hB : 0 < B)
    (σ : Mask (denseBase N) B) {lo hi : ℕ} (hhi : hi ≤ N - 1) (W : ℕ) {i : ℕ}
    (hiM : i < stagesAt (baseCard hB σ lo hi)) (hκ : 1 ≤ baseCard hB σ lo hi)
    (τ : Mask (fullBase N hB σ) (2 ^ i)) :
    detectorScale (negFactor D (B * 2 ^ i))
        (posFactor D (Nat.mul_pos hB (Nat.two_pow_pos i)) (compMask hB σ (Nat.two_pow_pos i) τ)
          lo hi)
        (kappa (Nat.mul_pos hB (Nat.two_pow_pos i)) (compMask hB σ (Nat.two_pow_pos i) τ) lo hi)
        (stageAllow (baseCard hB σ lo hi) W i) (errExpAt B) 1 ≤
      scDetConst D.C * allowanceCost D.θ B (baseCard hB σ lo hi) W * ellog B *
        ((2 : ℝ) ^ i) ^ (-alpha D.θ) * ellog ((B : ℝ) * 2 ^ i) ^ D.c := by
  have hkb := scKappa_le hB σ hhi hiM hκ τ
  unfold detectorScale posFactor negFactor
  set κ := baseCard hB σ lo hi with hκdef
  set k' := kappa (Nat.mul_pos hB (Nat.two_pow_pos i)) (compMask hB σ (Nat.two_pow_pos i) τ)
    lo hi with hk'
  have hk1 : 1 ≤ k' := le_max_right _ _
  have hXe : ((B * 2 ^ i : ℕ) : ℝ) = B * 2 ^ i := by push_cast; ring
  rw [hXe]
  have hb : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hκr : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hsA : stageAllow κ W i = volFactor * ((κ : ℝ) + W) / 2 ^ i := rfl
  rw [hsA]
  set C' := max D.C 1 with hC'
  set Ev := ellog ((B : ℝ) * 2 ^ i) ^ D.c with hEv
  have hC0 : 0 ≤ C' := le_trans zero_le_one (le_max_right _ _)
  have hE0 : 0 ≤ Ev := (scEllog_pow_pos D.c (by positivity)).le
  have hEB : 1 ≤ ellog B := one_le_ellog (Nat.cast_nonneg B)
  have hbal := scBalanced_le D.θ hBr hb hk1 hκr (Nat.cast_nonneg W) hkb
  have e : C' * Ev * Real.sqrt (B * 2 ^ i * k') *
      (C' * ((B : ℝ) * 2 ^ i) ^ D.θ * Ev *
        Real.sqrt (k' + volFactor * ((κ : ℝ) + W) / 2 ^ i)) =
      (C' * Ev) ^ 2 * (Real.sqrt (B * 2 ^ i * k') *
        (((B : ℝ) * 2 ^ i) ^ D.θ * Real.sqrt (k' + volFactor * ((κ : ℝ) + W) / 2 ^ i))) := by
    ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hC0 hE0)]
  have hErr := scErrExp_le B
  have hS := mul_le_mul_of_nonneg_left hbal (mul_nonneg hC0 hE0)
  have hS0 : 0 ≤ C' * Ev * Real.sqrt (Real.sqrt (B * 2 ^ i * k') *
      (((B : ℝ) * 2 ^ i) ^ D.θ * Real.sqrt (k' + volFactor * ((κ : ℝ) + W) / 2 ^ i))) :=
    mul_nonneg (mul_nonneg hC0 hE0) (Real.sqrt_nonneg _)
  calc _ ≤ 32768 * (10 * ellog B) * (C' * Ev * Real.sqrt (Real.sqrt (B * 2 ^ i * k') *
        (((B : ℝ) * 2 ^ i) ^ D.θ * Real.sqrt (k' + volFactor * ((κ : ℝ) + W) / 2 ^ i)))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hErr (by norm_num)) hS0
    _ ≤ 32768 * (10 * ellog B) * (C' * Ev * (2 ^ 11 * allowanceCost D.θ B κ W *
          ((2 : ℝ) ^ i) ^ (-alpha D.θ))) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by
        unfold scDetConst
        ring

/-- The geometric caps of the stage detectors. -/
private theorem scStage_cap (D : NodeDuals k t) (ht1 : 1 ≤ t) {N B : ℕ} (hB : 0 < B)
    (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (W : ℕ) (w : Fin N → Option (Fin (k + 1))) {i : ℕ}
    (hiM : i < stagesAt (baseCard hB σ lo hi)) (hκ : 1 ≤ baseCard hB σ lo hi)
    (τ : Mask (fullBase N hB σ) (2 ^ i)) {h : ℕ}
    (hh : h < thresholdsAt (baseCard hB σ lo hi)) :
    (Preparation.ofTrial ((detectors D ht1 hB σ lo hi E hlh hhi hE W i τ).trial h)).cost w ≤
      scDetConst D.C * allowanceCost D.θ B (baseCard hB σ lo hi) W * ellog B *
        ((2 : ℝ) ^ i) ^ (-alpha D.θ) * ellog ((B : ℝ) * 2 ^ i) ^ D.c *
          ((h : ℝ) + 1) * ((2 : ℝ) ^ (-(saving D / 2))) ^ h := by
  have hb := (detectors D ht1 hB σ lo hi E hlh hhi hE W i τ).budget_geometric h
    (scStage_hone D hB σ lo hi W i τ hκ hh)
  have hd := scDetectorScale_le D hB σ hhi W hiM hκ τ
  change (((detectors D ht1 hB σ lo hi E hlh hhi hE W i τ).trial h).q : ℝ) ≤ _
  have h0 : 0 ≤ ((h : ℝ) + 1) * ((2 : ℝ) ^ (-(saving D / 2))) ^ h := by positivity
  calc _ ≤ _ := hb
    _ ≤ _ := by
        rw [mul_assoc, mul_assoc (scDetConst D.C * _ * _ * _ * _)]
        exact mul_le_mul_of_nonneg_right hd h0

/-! ### Count-scale estimation -/

/-- The expected work of stage `i`: the cap over `(1 - q)^2` times the density bound at mean
`s / 2^i ≥ 2`, and the cap itself below mean two. -/
private theorem scStage_cost_bound (D : NodeDuals k t) (ht1 : 1 ≤ t) {N B : ℕ} (hB : 0 < B)
    (σ : Mask (denseBase N) B) (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
    (hE : E ⊆ pieceBase hB σ lo hi) (W : ℕ) (w : Fin N → Option (Fin (k + 1))) {i : ℕ}
    (hiM : i < stagesAt (baseCard hB σ lo hi)) (hκ : 1 ≤ baseCard hB σ lo hi)
    {Ks : ℝ} (hKs : ∀ μ η : ℝ, 2 ≤ μ → 0 ≤ η → η ≤ 1 →
      Real.exp (-(μ / 8)) +
          ((Nat.log 2 ⌊μ / 2⌋₊ : ℝ) + 1) * ((2 : ℝ) ^ (-(saving D / 2))) ^ Nat.log 2 ⌊μ / 2⌋₊ +
          η / ((2 : ℝ) ^ Nat.log 2 ⌊μ / 2⌋₊ + 1) ^ 1 ≤
        Ks * ellog μ * μ ^ (-(saving D / 2))) :
    (stage (fullBase N hB σ) (Nat.two_pow_pos i) (thresholdsAt (baseCard hB σ lo hi))
        (fun τ h => Preparation.ofTrial
          ((detectors D ht1 hB σ lo hi E hlh hhi hE W i τ).trial h))).cost w ≤
      scDetConst D.C * allowanceCost D.θ B (baseCard hB σ lo hi) W * ellog B *
          ((2 : ℝ) ^ i) ^ (-alpha D.θ) * ellog ((B : ℝ) * 2 ^ i) ^ D.c /
        (1 - (2 : ℝ) ^ (-(saving D / 2))) ^ 2 *
          (max Ks 2 * scProf (saving D)
            (max (((subHost hB σ lo hi E).sources w t).card : ℝ) 1) i) := by
  set R := (subHost hB σ lo hi E).sources w t with hR
  have hAW : 0 ≤ allowanceCost D.θ B (baseCard hB σ lo hi) W := by
    unfold allowanceCost
    positivity
  have hEB : 0 < ellog B := lt_of_lt_of_le one_pos (one_le_ellog (Nat.cast_nonneg B))
  have hEv := scEllog_pow_pos D.c (by positivity : (0 : ℝ) ≤ (B : ℝ) * 2 ^ i)
  have hKD := scDetConst_nonneg D.C
  set K := scDetConst D.C * allowanceCost D.θ B (baseCard hB σ lo hi) W * ellog B *
    ((2 : ℝ) ^ i) ^ (-alpha D.θ) * ellog ((B : ℝ) * 2 ^ i) ^ D.c with hK
  set q : ℝ := (2 : ℝ) ^ (-(saving D / 2)) with hq
  set s : ℝ := max (R.card : ℝ) 1 with hs
  have hδ0 : 0 < saving D := lt_min D.δ_pos (by norm_num)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hK0 : 0 ≤ K := by positivity
  have h1q : 0 < (1 - q) ^ 2 := by
    have : 0 < 1 - q := by linarith
    positivity
  have hKq : 0 ≤ K / (1 - q) ^ 2 := div_nonneg hK0 h1q.le
  have hcap : ∀ τ, ∀ h < thresholdsAt (baseCard hB σ lo hi),
      (Preparation.ofTrial ((detectors D ht1 hB σ lo hi E hlh hhi hE W i τ).trial h)).cost w ≤
        K * ((h : ℝ) + 1) * q ^ h :=
    fun τ h hh => scStage_cap D ht1 hB σ lo hi E hlh hhi hE W w hiM hκ τ hh
  have hs0 : 0 ≤ s := le_trans zero_le_one (le_max_right _ _)
  have hδ2 : saving D ≤ 1 / 2 := min_le_right _ _
  have hfac := scStageFactor_le_prof (Ks := Ks) (by linarith : saving D ≤ 2) hs0 i
  have hb1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hb0 : (0 : ℝ) < 2 ^ i := by positivity
  by_cases hμ : 2 ≤ s / 2 ^ i
  · rw [ite_eq_left hμ] at hfac
    have h2s : 2 * (2 : ℝ) ^ i ≤ s := by rwa [le_div_iff₀ hb0] at hμ
    have hsR : s = R.card := scMax_one_eq_of_le hb1 h2s
    rw [hsR] at hμ hfac
    set μ : ℝ := (R.card : ℝ) / 2 ^ i with hμdef
    set j := Nat.log 2 ⌊μ / 2⌋₊ with hjdef
    have hjμ : (2 : ℝ) ^ j ≤ μ / 2 := two_pow_log_floor_le hμ
    have hRκ : (R.card : ℝ) ≤ baseCard hB σ lo hi := by
      exact_mod_cast scSources_card_le hB σ lo hi E hE w
    have hμR : μ ≤ R.card := div_le_self (Nat.cast_nonneg _) hb1
    have hj : j < thresholdsAt (baseCard hB σ lo hi) := by
      have h2j : (2 : ℝ) ^ j ≤ baseCard hB σ lo hi := by linarith
      have h2j' : 2 ^ j ≤ baseCard hB σ lo hi := by exact_mod_cast h2j
      have := Nat.le_log_of_pow_le (by norm_num) h2j'
      unfold thresholdsAt
      omega
    have hη0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ errExpAt B := by positivity
    have hη1 : (1 / 2 : ℝ) ^ errExpAt B ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hst := stage_cost_le (fullBase N hB σ) (Nat.two_pow_pos i)
      (thresholdsAt (baseCard hB σ lo hi))
      (fun τ h => Preparation.ofTrial ((detectors D ht1 hB σ lo hi E hlh hhi hE W i τ).trial h))
      w R (scSources_start_mem hB σ lo hi E hE w) (sources_start_inj w t _) hK0 hq0 hq1 hη0 1
      hcap (fun τ h _ hh => detectors_false_no D ht1 hB σ lo hi E hlh hhi hE W i τ w h hh) hj
      (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact hjμ)
    rw [Nat.cast_pow, Nat.cast_ofNat] at hst
    have hd := hKs μ ((1 / 2 : ℝ) ^ errExpAt B) hμ hη0 hη1
    calc _ ≤ _ := hst
      _ = K / (1 - q) ^ 2 * (Real.exp (-(μ / 8)) + ((j : ℝ) + 1) * q ^ j +
            (1 / 2 : ℝ) ^ errExpAt B / ((2 : ℝ) ^ j + 1) ^ 1) := by ring
      _ ≤ K / (1 - q) ^ 2 * (Ks * ellog μ * μ ^ (-(saving D / 2))) :=
          mul_le_mul_of_nonneg_left hd hKq
      _ ≤ _ := by
          rw [hsR]
          exact mul_le_mul_of_nonneg_left hfac hKq
  · rw [ite_eq_right hμ] at hfac
    have hst := stage_cost_uniform (fullBase N hB σ) (Nat.two_pow_pos i)
      (thresholdsAt (baseCard hB σ lo hi))
      (fun τ h => Preparation.ofTrial ((detectors D ht1 hB σ lo hi E hlh hhi hE W i τ).trial h))
      w hK0 hq0 hq1 hcap
    calc _ ≤ _ := hst
      _ ≤ _ := le_mul_of_one_le_right hKq hfac

/-- **The work of count-scale estimation**, on every input. -/
theorem scale_cost_le (ht1 : 1 ≤ t) (D : NodeDuals k t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ c d : ℕ, ∀ (N B : ℕ) (hB : 0 < B) (σ : Mask (denseBase N) B)
      (lo hi : ℕ) (E : Finset ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ N - 1)
      (hE : E ⊆ pieceBase hB σ lo hi) (W : ℕ) (w : Fin N → Option (Fin (k + 1))),
      1 ≤ baseCard hB σ lo hi →
      (scale D ht1 hB σ lo hi E hlh hhi hE W).cost w ≤
        K * allowanceCost D.θ B (baseCard hB σ lo hi) W * ellog B ^ c *
          decay d (gamma D.θ D.δ) (sourceCount t (subHost hB σ lo hi E) w) := by
  have hα : 0 < alpha D.θ := alpha_pos D.θ_lt
  have hδ0 : 0 < saving D := lt_min D.δ_pos (by norm_num)
  have hδ2 : saving D ≤ 1 / 2 := min_le_right _ _
  have hγ : min (alpha D.θ) (saving D / 2) = gamma D.θ D.δ := by
    have hα4 : alpha D.θ ≤ 1 / 4 := alpha_le_quarter D.θ_nonneg
    unfold saving gamma
    rcases le_total D.δ (1 / 2) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, min_eq_left (by linarith), min_eq_left (by linarith)]
  have hγ0 : 0 < gamma D.θ D.δ := SamplerBudget.gamma_pos D.θ_lt D.δ_pos
  obtain ⟨Ks, -, hKs⟩ := stage_density_bound hδ0 (a := 1) (by push_cast; linarith)
  obtain ⟨Kw, hKw0, hKw⟩ := scale_work_sum_le hα hδ0 D.c 1
  have hq1 : (2 : ℝ) ^ (-(saving D / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1q : 0 < (1 - (2 : ℝ) ^ (-(saving D / 2))) ^ 2 := by
    have : 0 < 1 - (2 : ℝ) ^ (-(saving D / 2)) := by linarith
    positivity
  have hKD0 := scDetConst_nonneg D.C
  have hmaxKs : 0 ≤ max Ks 2 := le_trans (by norm_num) (le_max_right _ _)
  have hE1 : 1 ≤ ellog 1 := one_le_ellog zero_le_one
  have hE1d : 0 ≤ ellog 1 ^ (D.c + 1 + 1) := pow_nonneg (by linarith) _
  refine ⟨scDetConst D.C / (1 - (2 : ℝ) ^ (-(saving D / 2))) ^ 2 * max Ks 2 * Kw *
      ellog 1 ^ (D.c + 1 + 1), ?_, D.c + 1, D.c + 1 + 1,
    fun N B hB σ lo hi E hlh hhi hE W w hκ => ?_⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hKD0 h1q.le) hmaxKs) hKw0.le) hE1d
  unfold sourceCount
  set R := (subHost hB σ lo hi E).sources w t with hR
  set s : ℝ := max (R.card : ℝ) 1 with hs
  have hs1 : 1 ≤ s := le_max_right _ _
  have hAW0 : 0 ≤ allowanceCost D.θ B (baseCard hB σ lo hi) W := by
    unfold allowanceCost
    positivity
  have hEB : 1 ≤ ellog B := one_le_ellog (Nat.cast_nonneg B)
  set Kc := scDetConst D.C * allowanceCost D.θ B (baseCard hB σ lo hi) W * ellog B /
    (1 - (2 : ℝ) ^ (-(saving D / 2))) ^ 2 * max Ks 2 with hKc
  have hKc0 : 0 ≤ Kc :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hKD0 hAW0) (by linarith)) h1q.le) hmaxKs
  have hsum := hKw B s (stagesAt (baseCard hB σ lo hi)) (Nat.cast_nonneg B) hs1
  rw [hγ] at hsum
  have hterm : ∀ i : Fin (stagesAt (baseCard hB σ lo hi)),
      (stage (fullBase N hB σ) (Nat.two_pow_pos i.val) (thresholdsAt (baseCard hB σ lo hi))
        (fun τ h => Preparation.ofTrial
          ((detectors D ht1 hB σ lo hi E hlh hhi hE W i.val τ).trial h))).cost w ≤
      Kc * (((2 : ℝ) ^ i.val) ^ (-alpha D.θ) * ellog ((B : ℝ) * 2 ^ i.val) ^ D.c *
        scProf (saving D) s i.val) := by
    intro i
    have h := scStage_cost_bound D ht1 hB σ lo hi E hlh hhi hE W w i.isLt hκ hKs
    rw [← hR, ← hs] at h
    calc _ ≤ _ := h
      _ = _ := by rw [hKc]; ring
  have hdec := scDecay_max_one_le (D.c + 1 + 1) hγ0.le R.card
  rw [← hs] at hdec
  unfold scale
  calc _ ≤ _ := scaleEstimator_cost_le _ _ _ _ w
    _ ≤ ∑ i : Fin (stagesAt (baseCard hB σ lo hi)),
          Kc * (((2 : ℝ) ^ i.val) ^ (-alpha D.θ) * ellog ((B : ℝ) * 2 ^ i.val) ^ D.c *
            scProf (saving D) s i.val) := Finset.sum_le_sum fun i _ => hterm i
    _ = Kc * ∑ i ∈ Finset.range (stagesAt (baseCard hB σ lo hi)),
          ((2 : ℝ) ^ i) ^ (-alpha D.θ) * ellog ((B : ℝ) * 2 ^ i) ^ D.c *
            scProf (saving D) s i := by
        rw [← Finset.mul_sum]
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun i => ((2 : ℝ) ^ i) ^ (-alpha D.θ) *
          ellog ((B : ℝ) * 2 ^ i) ^ D.c * scProf (saving D) s i) _
    _ ≤ Kc * (Kw * ellog B ^ D.c * decay (D.c + 1 + 1) (gamma D.θ D.δ) s) := by
        apply mul_le_mul_of_nonneg_left _ hKc0
        unfold scProf
        exact hsum
    _ ≤ Kc * (Kw * ellog B ^ D.c *
          (ellog 1 ^ (D.c + 1 + 1) * decay (D.c + 1 + 1) (gamma D.θ D.δ) R.card)) := by
        apply mul_le_mul_of_nonneg_left _ hKc0
        apply mul_le_mul_of_nonneg_left hdec
        have : 0 ≤ ellog B ^ D.c := pow_nonneg (by linarith) _
        positivity
    _ = _ := by
        rw [hKc]
        ring

end MonoidProduct.Jones.SourceSampling
