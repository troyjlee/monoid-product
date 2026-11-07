import MonoidProduct.Dyck.FixedHeight.EligibleBaseDetectorConcrete

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Count-sensitive costs and NO tails of actual carrier-preserving detectors -/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- The stopped preparation pays at most the actual native public cap on every input. -/
theorem EligibleDyadicSystem.preparation_cost_cap {n b : ℕ} {J : Window} {S : PublicMask}
    {K : ℝ} {W e a : ℕ} (D : EligibleDyadicSystem n b J S K W e a)
    (hK : 1 ≤ K) (hb : 1 ≤ b) (hk : 0 < carrierSize J S) (x : M2Word n) :
    D.preparation.cost x ≤ eligibleScheduleConstant K b (carrierSize J S) W e a /
      (1 - thresholdRatio) ^ 2 := by
  have hc := eligibleThresholdPreparation_cost_cap D.circuit
    (eligibleThresholdDepth (carrierSize J S)) x
  have hn := D.native_cap hK hb hk
  rw [EligibleDyadicSystem.native, eligibleThresholdCircuit_cap, Nat.cast_sum] at hn
  exact hc.trans hn

/-- The balanced dual cap is exactly a reciprocal fourth-root threshold bound. -/
theorem eligibleDetectorDualCap_fourthRoot (K : ℝ) (hK : 0 ≤ K) (b k R W : ℕ) :
    eligibleDetectorDualCap K b k R W =
      K * Real.sqrt (Real.sqrt (((b : ℝ) * k) * ((k : ℝ) + W))) /
        Real.sqrt (Real.sqrt (R : ℝ)) := by
  rw [eligibleDetectorDualCap_factor]
  congr 1
  unfold eligibleDetectorScale
  rw [show K * Real.sqrt ((b : ℝ) * k) * (K * Real.sqrt ((k : ℝ) + W)) =
    (K * K) * (Real.sqrt ((b : ℝ) * k) * Real.sqrt ((k : ℝ) + W)) by ring]
  rw [Real.sqrt_mul (mul_self_nonneg K), Real.sqrt_mul_self hK,
    ← Real.sqrt_mul (show 0 ≤ (b : ℝ) * k by positivity)]

/-- Physical reset starts are eligible and therefore belong to the public carrier. -/
theorem localResetCount_le_carrierSize {n : ℕ} (x : M2Word n) (J : Window) (S : PublicMask) :
    localResetCount x J S ≤ carrierSize J S := by
  have h := reset_active_public_bounds (extendWord x) J S.starts
  exact h.1.trans (h.2.trans (startsSize_le J S))

/-- The dyadic floor of a positive actual count is a useful tested threshold;
no positive-input volume assumption enters this choice. -/
theorem eligible_count_threshold {n : ℕ} (x : M2Word n) (J : Window) (S : PublicMask)
    (hr : 0 < localResetCount x J S) :
    Nat.log 2 (localResetCount x J S) < eligibleThresholdDepth (carrierSize J S) ∧
      2 ^ Nat.log 2 (localResetCount x J S) ≤ localResetCount x J S := by
  refine ⟨?_, Nat.pow_log_le_self 2 hr.ne'⟩
  have hm := Nat.log_mono_right (b := 2) (localResetCount_le_carrierSize x J S)
  unfold eligibleThresholdDepth
  omega

/-- The exact schedule's NO error, explicitly indexed by the actual positive count. -/
theorem EligibleDyadicSystem.positive_failure_count {n b : ℕ} {J : Window} {S : PublicMask}
    {K : ℝ} {W e a : ℕ} (D : EligibleDyadicSystem n b J S K W e a)
    (x : M2Word n) (hr : 0 < localResetCount x J S) :
    D.preparation.prob x none ≤
      eligibleTargetError e a (2 ^ Nat.log 2 (localResetCount x J S)) := by
  have ht := eligible_count_threshold x J S hr
  exact D.positive_failure _ ht.1 x ht.2

/-- The full stopped expected cost depends on the actual count through its dyadic
floor, while all larger-threshold tests may behave arbitrarily off promise. -/
theorem EligibleDyadicSystem.positive_cost_count {n b : ℕ} {J : Window} {S : PublicMask}
    {K : ℝ} {W e a : ℕ} (D : EligibleDyadicSystem n b J S K W e a)
    (hK : 1 ≤ K) (hb : 1 ≤ b) (x : M2Word n) (hr : 0 < localResetCount x J S) :
    D.preparation.cost x ≤ eligibleScheduleConstant K b (carrierSize J S) W e a *
      (((Nat.log 2 (localResetCount x J S) : ℝ) + 1) *
          thresholdRatio ^ Nat.log 2 (localResetCount x J S) +
        eligibleTargetError e a (2 ^ Nat.log 2 (localResetCount x J S))) /
      (1 - thresholdRatio) ^ 2 := by
  have ht := eligible_count_threshold x J S hr
  exact D.positive_cost hK hb (hr.trans_le (localResetCount_le_carrierSize x J S))
    _ ht.1 x ht.2

/-- A fixed input's YES probability is bounded by its count plus its closed-volume
tail and the public summable negative error. This can be averaged before any conditioning. -/
theorem EligibleDyadicSystem.yes_le_count_volume {n b : ℕ} {J : Window} {S : PublicMask}
    {K : ℝ} {W e a : ℕ} (D : EligibleDyadicSystem n b J S K W e a)
    (hW : 0 < W) (ha : 0 < a) (x : M2Word n) :
    D.preparation.prob x (some ()) ≤ (localResetCount x J S : ℝ) +
      (localClosedVolume x J S : ℝ) / W + 2 * (1 / 2 : ℝ) ^ e := by
  have hv : 0 ≤ (localClosedVolume x J S : ℝ) / W := by positivity
  have he : 0 ≤ 2 * (1 / 2 : ℝ) ^ e := by positivity
  by_cases hr : localResetCount x J S = 0
  · by_cases hvol : localClosedVolume x J S ≤ W
    · have h := D.negative_error ha x hr hvol
      simp only [hr, Nat.cast_zero, zero_add]
      linarith
    · have hlarge : (1 : ℝ) ≤ (localClosedVolume x J S : ℝ) / W := by
        apply (one_le_div (by exact_mod_cast hW)).mpr
        exact_mod_cast (le_of_lt (Nat.lt_of_not_ge hvol))
      have hn : (0 : ℝ) ≤ localResetCount x J S := by positivity
      linarith [D.preparation.prob_le_one x (some ())]
  · have hn : (1 : ℝ) ≤ localResetCount x J S := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    linarith [D.preparation.prob_le_one x (some ())]

/-- The useful dyadic floor loses at most a factor `2ᵃ` in the public
inverse-polynomial count error. -/
theorem eligibleTargetError_log_le (e a r : ℕ) :
    eligibleTargetError e a (2 ^ Nat.log 2 r) ≤
      (2 : ℝ) ^ a * eligibleTargetError e a r := by
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r
  rw [pow_succ] at ht
  have hn : r + 1 ≤ 2 * (2 ^ Nat.log 2 r + 1) := by omega
  have hc : (r : ℝ) + 1 ≤ 2 * (((2 ^ Nat.log 2 r : ℕ) : ℝ) + 1) := by
    exact_mod_cast hn
  have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ r + 1) hc a
  rw [mul_pow] at hp
  unfold eligibleTargetError
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ e by positivity)
  nlinarith

/-- The useful geometric cap factor is at most twice the reciprocal fourth root
of the actual positive count. -/
theorem thresholdRatio_log_le {r : ℕ} (hr : 0 < r) :
    thresholdRatio ^ Nat.log 2 r ≤ 2 / Real.sqrt (Real.sqrt (r : ℝ)) := by
  let j := Nat.log 2 r
  have he : thresholdRatio ^ j = 1 / Real.sqrt (Real.sqrt ((2 ^ j : ℕ) : ℝ)) := by
    have h := eligibleDetectorDualCap_dyadic 1 1 1 0 j
    rw [eligibleDetectorDualCap_factor] at h
    norm_num [eligibleDetectorScale] at h
    simpa only [one_div, Nat.cast_pow, Nat.cast_ofNat] using h.symm
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r
  change r < 2 ^ (j + 1) at ht
  rw [pow_succ] at ht
  have hn : r ≤ 16 * 2 ^ j := by omega
  have hc : (r : ℝ) ≤ 16 * ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast hn
  have hs := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hc)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
    show Real.sqrt 16 = 4 by norm_num,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at hs
  change thresholdRatio ^ j ≤ _
  rw [he]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa only [one_mul] using hs

/-- The actual schedule has the explicit inverse-polynomial NO tail in its
positive count, with no volume restriction. -/
theorem EligibleDyadicSystem.positive_failure_polynomial {n b : ℕ}
    {J : Window} {S : PublicMask} {K : ℝ} {W e a : ℕ}
    (D : EligibleDyadicSystem n b J S K W e a) (x : M2Word n)
    (hr : 0 < localResetCount x J S) :
    D.preparation.prob x none ≤ (2 : ℝ) ^ a * eligibleTargetError e a (localResetCount x J S) :=
  (D.positive_failure_count x hr).trans (eligibleTargetError_log_le e a _)

/-- Explicit reciprocal-fourth-root expected query cost, up to the public
logarithmic amplification factor, for every positive input without a volume promise. -/
theorem EligibleDyadicSystem.positive_cost_fourthRoot {n b : ℕ}
    {J : Window} {S : PublicMask} {K : ℝ} {W e a : ℕ}
    (D : EligibleDyadicSystem n b J S K W e a) (hK : 1 ≤ K) (hb : 1 ≤ b)
    (x : M2Word n) (hr : 0 < localResetCount x J S) :
    D.preparation.cost x ≤ eligibleScheduleConstant K b (carrierSize J S) W e a *
      (2 * ((Nat.log 2 (localResetCount x J S) : ℝ) + 1) /
          Real.sqrt (Real.sqrt (localResetCount x J S : ℝ)) +
        (2 : ℝ) ^ a * eligibleTargetError e a (localResetCount x J S)) /
      (1 - thresholdRatio) ^ 2 := by
  apply (D.positive_cost_count hK hb x hr).trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _
    (by unfold eligibleScheduleConstant eligibleDetectorScale; positivity)
  apply add_le_add _ (eligibleTargetError_log_le e a _)
  have h := mul_le_mul_of_nonneg_left (thresholdRatio_log_le hr)
    (show 0 ≤ (Nat.log 2 (localResetCount x J S) : ℝ) + 1 by positivity)
  convert h using 1; ring

end MonoidProduct.FixedHeight.CarrierBase
