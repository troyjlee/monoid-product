import MonoidProduct.Dyck.FixedHeight.EligibleOneDenseFallbackSampler
import MonoidProduct.Dyck.FixedHeight.EligibleOneSamplerChargeTransfer

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Dense fallback with the unchanged original EMPTY verifier

Dense random preparation never changes the original carrier's asymmetric
EMPTY charge. Public accuracy may depend on that original density scale.
-/
namespace MonoidProduct.FixedHeight.EligibleOneDenseFallback
open MonoidProduct.M2 CarrierBase
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped CarrierDetectorStage

/-- Only the actual first scale test can emit EMPTY in the dense fallback. -/
theorem sampler_empty_probability {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (hJ : J.lo ≤ J.hi) (e a : ℕ) (x : M2Word n) :
    (sampler J S hhi hJ e a).prob x .empty =
      (boundedScalePreparation concreteFamily (parameters J S hhi e a) 1024).prob x 0 :=
  EligibleOneIsolation.sampler_empty_probability _ _ _ _

/-- Logarithmic accuracy may use the original scale `b`, rather than dense
scale one. The resulting false-EMPTY bound still saves an inverse factor `b`. -/
theorem sampler_falseEmpty_probability {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (hJ : J.lo ≤ J.hi) (b z a : ℕ) (hb : 0 < b) (x : M2Word n)
    (hs : 0 < CarrierBase.localResetCount x J S) :
    (sampler J S hhi hJ (Nat.log 2 b + z) a).prob x .empty ≤
      (2 : ℝ) ^ (a + 1) * (1 / 2 : ℝ) ^ z /
        ((b : ℝ) * ((CarrierBase.localResetCount x J S : ℝ) + 1) ^ a) := by
  rw [sampler_empty_probability, boundedScalePreparation_first_prob]
  let p := parameters J S hhi (Nat.log 2 b + z) a
  have hs' : 0 < CarrierBase.localResetCount x J (mask J S) := by
    rwa [localResetCount_mask]
  have h := first_stage_no concreteFamily p x hs'
  have he := log_accuracy_error hb z
  change _ ≤ (2 : ℝ) ^ a * eligibleTargetError (Nat.log 2 b + z) a
    (CarrierBase.localResetCount x J (mask J S)) at h
  rw [localResetCount_mask] at h
  apply h.trans
  unfold eligibleTargetError
  have hh := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right he
      (by positivity : (0 : ℝ) ≤ ((CarrierBase.localResetCount x J S : ℝ) + 1) ^ a))
    (show (0 : ℝ) ≤ (2 : ℝ) ^ a by positivity)
  convert hh using 1 <;> rw [pow_succ] <;> ring

/-- The false EMPTY branch pays the original carrier's verifier, not a dense
surrogate. This is an all-input bound whenever the original source count is positive. -/
theorem sampler_falseEmpty_charge {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (hJ : J.lo ≤ J.hi) (b z a : ℕ) (hb : 1 ≤ b) (ha : 0 < a)
    {K : ℝ} (hK : 0 ≤ K) (x : M2Word n) (hs : 0 < CarrierBase.localResetCount x J S) :
    (sampler J S hhi hJ (Nat.log 2 b + z) a).prob x .empty *
        emptyOneValidityCost K b J S x ≤
      ((2 : ℝ) ^ (a + 1) * (1 / 2 : ℝ) ^ z) * K * Real.sqrt (carrierSize J S) *
        countEnvelope (1 / 8) (CarrierBase.localResetCount x J S) := by
  apply falseEmpty_charge_scalar ((sampler J S hhi hJ _ a).prob_nonneg x .empty)
    hK (by positivity) (by exact_mod_cast hb) (by positivity) hs
    (by
      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
      linarith)
    (sampler_falseEmpty_probability J S hhi hJ b z a hb x hs)
  have hs' : 0 < liftCount 1 J S x := by simpa only [liftCount, eventCount_one] using hs
  rw [emptyOneValidityCost, if_neg (ne_of_gt hs')]
  simp only [liftCount, eventCount_one]
  exact le_rfl

/-- All dense preparation and nonempty verification work is `O(√L)` with the
source-count saving; the original EMPTY charge remains separately and exactly weighted. -/
theorem sampler_charge_separated {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (hJ : J.lo ≤ J.hi) (e a b : ℕ) (ha : 0 < a)
    (hL : 0 < J.length) (K : ℝ) (x : M2Word n) :
    preparationCharge (sampler J S hhi hJ e a) x
      (EligibleOneIsolation.finalValidityCost K b J S x) ≤
      6 * EligibleOneIsolation.samplerCoefficient 64 1024 e a * Real.sqrt J.length *
        rootEnvelope (CarrierBase.localResetCount x J S) +
      (sampler J S hhi hJ e a).prob x .empty * emptyOneValidityCost K b J S x := by
  have hk : 0 < (parameters J S hhi e a).k := by rwa [parameters_k]
  have h := EligibleOneIsolation.sampler_charge_with_original_empty
    (parameters J S hhi e a) hJ (density J S) 1024 (by norm_num) hk ha K b S x
  simp only [parameters, localResetCount_mask] at h
  change _ ≤ EligibleOneIsolation.samplerCoefficient 64 1024 e a *
    volumeScale 1 (parameters J S hhi e a).k (5 * J.length) *
    rootEnvelope (CarrierBase.localResetCount x J S) + _ at h
  rw [parameters_k] at h
  apply h.trans
  apply add_le_add _ le_rfl
  have hc := EligibleOneIsolation.samplerCoefficient_nonneg 64 1024 e a
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (volumeScale_dense J.length) hc)
    (rootEnvelope_pos (CarrierBase.localResetCount x J S)).le
  convert hh using 1 <;> ring

/-- On a length-zero host the preparation emits EMPTY without query cost and
pays precisely the original verifier. No positive dense reciprocal scale is used. -/
theorem sampler_charge_length_zero {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (hJ : J.lo ≤ J.hi) (e a b : ℕ) (hL : J.length = 0)
    (K : ℝ) (x : M2Word n) :
    preparationCharge (sampler J S hhi hJ e a) x
      (EligibleOneIsolation.finalValidityCost K b J S x) = emptyOneValidityCost K b J S x := by
  apply EligibleOneIsolation.sampler_charge_empty_carrier_original
    (parameters J S hhi e a) hJ 1024
  rwa [parameters_k]

/-- Genuinely empty source sets produce EMPTY with fixed mass without any
input-dependent volume promise, including a publicly length-zero host. -/
theorem sampler_trueEmpty_probability {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (hJ : J.lo ≤ J.hi) (e a : ℕ) (he : 8 ≤ e) (ha : 0 < a)
    (x : M2Word n) (hs : CarrierBase.localResetCount x J S = 0) :
    (1 / 2 : ℝ) ≤ (sampler J S hhi hJ e a).prob x .empty := by
  rw [sampler_empty_probability]
  by_cases hL : J.length = 0
  · rw [EligibleOneIsolation.firstNo_empty_carrier concreteFamily _ 1024
      (by rwa [parameters_k])]
    norm_num
  · have hkW : 0 < (parameters J S hhi e a).k + (parameters J S hhi e a).W := by
      rw [parameters_k]
      omega
    have hs' : CarrierBase.localResetCount x J (mask J S) = 0 := by
      rwa [localResetCount_mask]
    have hbase : localClosedVolume x J (mask J S) ≤ 5 * J.length := by
      change closedVolume (extendWord x) J (mask J S).starts ≤ _
      rw [← eventVolume_zero]
      have h := eventVolume_le_length (extendWord x) J (mask J S).starts 0
      omega
    have h := boundedScalePreparation_empty concreteFamily (parameters J S hhi e a)
      1024 ha (by norm_num [parameters]) hkW x hs' hbase
    have hee : (1 / 2 : ℝ) ^ e ≤ (1 / 2 : ℝ) ^ 8 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) he
    change 1 - 1 / (64 : ℝ) - 2 * (1 / 2 : ℝ) ^ e ≤ _ at h
    norm_num at hee
    linarith

/-- The actual dense fallback has fixed valid-progress mass on every input,
using original validity and original retained-child counts. -/
theorem sampler_progress_probability_all {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (hJ : J.lo ≤ J.hi) (e a M : ℕ)
    (he : 8 ≤ e) (ha : 0 < a) (hM : 4 ≤ M) (x : M2Word n) :
    (1 / 10000000 : ℝ) ≤ prepEventMass (sampler J S hhi hJ e a) x
      (fun o => o.Valid 1 J S x ∧ EligibleLiftProgress 1 M J S x o) := by
  by_cases hs : CarrierBase.localResetCount x J S = 0
  · have hv : (EligibleLiftOutput.empty (n := n)).Valid 1 J S x := by
      simpa only [EligibleLiftOutput.Valid, eventCount_one] using hs
    have hp : EligibleLiftProgress 1 M J S x (.empty : EligibleLiftOutput n) := by
      intro i
      exact Fin.elim0 i
    have h := prepEventMass_ge_label (sampler J S hhi hJ e a) x
      (fun o => o.Valid 1 J S x ∧ EligibleLiftProgress 1 M J S x o) .empty ⟨hv, hp⟩
    have he := sampler_trueEmpty_probability J S hhi hJ e a he ha x hs
    linarith
  · exact sampler_progress_probability J S hhi hJ e a M he ha hM x (Nat.pos_of_ne_zero hs)

end MonoidProduct.FixedHeight.EligibleOneDenseFallback
