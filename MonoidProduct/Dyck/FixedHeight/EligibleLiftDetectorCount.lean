import MonoidProduct.Dyck.FixedHeight.EligibleLiftDetectorSchedule
import MonoidProduct.Dyck.FixedHeight.EligibleBaseDetectorCount

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Input-sensitive count tails for actual arbitrary-height physical detectors -/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- The stopped preparation pays at most the actual native public cap on every input. -/
theorem EligibleLiftDyadicSystem.preparation_cost_cap {n q b : ℕ} {J : Window} {S : PublicMask}
    {N P ε : ℝ} {W e a : ℕ} (D : EligibleLiftDyadicSystem n q b J S N P ε W e a)
    (hN : 1 ≤ N) (hP : 1 ≤ P) (hε : 0 < ε) (hεmax : ε ≤ 1 / 2) (hb : 1 ≤ b) (hk : 0 < carrierSize J S) (x : M2Word n) :
    D.preparation.cost x ≤ liftScheduleConstant N P b (carrierSize J S) W e a /
      (1 - liftThresholdRatio ε) ^ 2 := by
  have hc := eligibleThresholdPreparation_cost_cap D.circuit
    (eligibleThresholdDepth (carrierSize J S)) x
  have hn := D.native_cap hN hP hε hεmax hb hk
  rw [EligibleLiftDyadicSystem.native, eligibleThresholdCircuit_cap, Nat.cast_sum] at hn
  exact hc.trans hn

/-- The dyadic floor of a positive actual count is a useful tested threshold;
no positive-input volume assumption enters this choice. -/
theorem lift_count_threshold {n q : ℕ} (x : M2Word n) (J : Window) (S : PublicMask)
    (hr : 0 < liftCount q J S x) :
    Nat.log 2 (liftCount q J S x) < eligibleThresholdDepth (carrierSize J S) ∧
      2 ^ Nat.log 2 (liftCount q J S x) ≤ liftCount q J S x := by
  refine ⟨?_, Nat.pow_log_le_self 2 hr.ne'⟩
  have hm := Nat.log_mono_right (b := 2) (liftCount_le_carrierSize (q := q) J S x)
  unfold eligibleThresholdDepth
  omega

/-- The exact schedule's NO error, explicitly indexed by the actual positive count. -/
theorem EligibleLiftDyadicSystem.positive_failure_count {n q b : ℕ} {J : Window} {S : PublicMask}
    {N P ε : ℝ} {W e a : ℕ} (D : EligibleLiftDyadicSystem n q b J S N P ε W e a)
    (x : M2Word n) (hr : 0 < liftCount q J S x) :
    D.preparation.prob x none ≤
      eligibleTargetError e a (2 ^ Nat.log 2 (liftCount q J S x)) := by
  have ht := lift_count_threshold x J S hr
  exact D.positive_failure _ ht.1 x ht.2

/-- The full stopped expected cost depends on the actual count through its dyadic
floor, while all larger-threshold tests may behave arbitrarily off promise. -/
theorem EligibleLiftDyadicSystem.positive_cost_count {n q b : ℕ} {J : Window} {S : PublicMask}
    {N P ε : ℝ} {W e a : ℕ} (D : EligibleLiftDyadicSystem n q b J S N P ε W e a)
    (hN : 1 ≤ N) (hP : 1 ≤ P) (hε : 0 < ε) (hεmax : ε ≤ 1 / 2) (hb : 1 ≤ b) (x : M2Word n) (hr : 0 < liftCount q J S x) :
    D.preparation.cost x ≤ liftScheduleConstant N P b (carrierSize J S) W e a *
      (((Nat.log 2 (liftCount q J S x) : ℝ) + 1) *
          liftThresholdRatio ε ^ Nat.log 2 (liftCount q J S x) +
        eligibleTargetError e a (2 ^ Nat.log 2 (liftCount q J S x))) /
      (1 - liftThresholdRatio ε) ^ 2 := by
  have ht := lift_count_threshold x J S hr
  exact D.positive_cost hN hP hε hεmax hb (hr.trans_le (liftCount_le_carrierSize (q := q) J S x))
    _ ht.1 x ht.2

/-- A fixed input's YES probability is bounded by its count plus its closed-volume
tail and the public summable negative error. This can be averaged before any conditioning. -/
theorem EligibleLiftDyadicSystem.yes_le_count_volume {n q b : ℕ} {J : Window} {S : PublicMask}
    {N P ε : ℝ} {W e a : ℕ} (D : EligibleLiftDyadicSystem n q b J S N P ε W e a)
    (hW : 0 < W) (ha : 0 < a) (x : M2Word n) :
    D.preparation.prob x (some ()) ≤ (liftCount q J S x : ℝ) +
      (liftVolume q J S x : ℝ) / W + 2 * (1 / 2 : ℝ) ^ e := by
  have hv : 0 ≤ (liftVolume q J S x : ℝ) / W := by positivity
  have he : 0 ≤ 2 * (1 / 2 : ℝ) ^ e := by positivity
  by_cases hr : liftCount q J S x = 0
  · by_cases hvol : liftVolume q J S x ≤ W
    · have h := D.negative_error ha x hr hvol
      simp only [hr, Nat.cast_zero, zero_add]
      linarith
    · have hlarge : (1 : ℝ) ≤ (liftVolume q J S x : ℝ) / W := by
        apply (one_le_div (by exact_mod_cast hW)).mpr
        exact_mod_cast (le_of_lt (Nat.lt_of_not_ge hvol))
      have hn : (0 : ℝ) ≤ liftCount q J S x := by positivity
      linarith [D.preparation.prob_le_one x (some ())]
  · have hn : (1 : ℝ) ≤ liftCount q J S x := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    linarith [D.preparation.prob_le_one x (some ())]

/-- The actual schedule has the explicit inverse-polynomial NO tail in its
positive count, with no volume restriction. -/
theorem EligibleLiftDyadicSystem.positive_failure_polynomial {n q b : ℕ}
    {J : Window} {S : PublicMask} {N P ε : ℝ} {W e a : ℕ}
    (D : EligibleLiftDyadicSystem n q b J S N P ε W e a) (x : M2Word n)
    (hr : 0 < liftCount q J S x) :
    D.preparation.prob x none ≤ (2 : ℝ) ^ a * eligibleTargetError e a (liftCount q J S x) :=
  (D.positive_failure_count x hr).trans (CarrierBase.eligibleTargetError_log_le e a _)


end MonoidProduct.FixedHeight
