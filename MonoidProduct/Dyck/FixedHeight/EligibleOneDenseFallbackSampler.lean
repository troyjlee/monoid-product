import MonoidProduct.Dyck.FixedHeight.EligibleOneDenseFallback

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual unconditional dense fallback for level-two eligible sampling

The fallback uses the same physical oracle and eligible starts. Its public
carrier is the whole host, its scale is one, and its volume allowance is `5L`.
The output is still checked against the original carrier's validity predicate.
-/
namespace MonoidProduct.FixedHeight.EligibleOneDenseFallback
open MonoidProduct.M2 CarrierBase
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped CarrierDetectorStage

/-- Public dense stage parameters. Accuracy remains a caller choice so the
same original-carrier EMPTY verifier can be funded by logarithmic repetition. -/
def parameters {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (e a : ℕ) :
    Parameters n where
  J := J
  S := mask J S
  b := 1
  B := 1
  C := 64
  W := 5 * J.length
  e := e
  a := a
  hi_le := hhi
  density := (density J S).lower
  thinning_pos := by norm_num

/-- The dense scale's public local carrier count is exactly the host length. -/
theorem parameters_k {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (e a : ℕ) :
    (parameters J S hhi e a).k = J.length :=
  carrierSize_mask S ⟨le_rfl, le_rfl⟩

/-- The fallback is the fully constructed scale-selection, fresh-isolation,
physical finder, and true-successor sampler, with public final scale cap 1024.
No dense-carrier validity verifier is installed by this construction. -/
noncomputable def sampler {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (hJ : J.lo ≤ J.hi) (e a : ℕ) :
    Preparation (Fin n) LazyLetter (EligibleLiftOutput n) :=
  EligibleOneIsolation.sampler (parameters J S hhi e a) hJ 1024

/-- Every physical input satisfies the dense sampler's public volume promise;
its budget is independent of the hidden source count and outgoing spans. -/
theorem parameters_volume {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (e a : ℕ) (x : M2Word n) :
    lowerEventVolume (extendWord x) J (parameters J S hhi e a).S.starts 2 ≤
      (parameters J S hhi e a).W :=
  volume_two_le (extendWord x) J (mask J S).starts

/-- A positive original source count gives a fixed valid-progress probability
without any original density or volume promise. Eligibility outside the host
is allowed, and the resulting validity predicate uses the original carrier. -/
theorem sampler_progress_probability {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (hJ : J.lo ≤ J.hi) (e a M : ℕ)
    (he : 8 ≤ e) (ha : 0 < a) (hM : 4 ≤ M) (x : M2Word n)
    (hs : 0 < CarrierBase.localResetCount x J S) :
    (1 / 10000000 : ℝ) ≤ prepEventMass (sampler J S hhi hJ e a) x
      (fun o => o.Valid 1 J S x ∧ EligibleLiftProgress 1 M J S x o) := by
  have hs' : 0 < CarrierBase.localResetCount x J (mask J S) := by
    rwa [localResetCount_mask]
  have h := EligibleOneIsolation.sampler_progress_probability (parameters J S hhi e a)
    hJ (density J S) (by norm_num : 1024 ≤ 1024) ha (by norm_num [parameters]) he M hM x hs'
    (parameters_volume J S hhi e a x)
  apply h.trans
  apply prepEventMass_mono
  intro o ho
  exact ⟨valid_original ho.1, progress_original ho.1 ho.2⟩

/-- The original predicate can be supplied directly through its physical
level-one event count instead of the equivalent base reset-count notation. -/
theorem sampler_progress_probability_eventCount {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (hJ : J.lo ≤ J.hi) (e a M : ℕ)
    (he : 8 ≤ e) (ha : 0 < a) (hM : 4 ≤ M) (x : M2Word n)
    (hs : 0 < liftCount 1 J S x) :
    (1 / 10000000 : ℝ) ≤ prepEventMass (sampler J S hhi hJ e a) x
      (fun o => o.Valid 1 J S x ∧ EligibleLiftProgress 1 M J S x o) := by
  apply sampler_progress_probability J S hhi hJ e a M he ha hM x
  simpa only [liftCount, eventCount_one] using hs

/-- At dense scale one and allowance `5L`, the public fourth-root work scale
is at most a fixed multiple of the square root of the physical host length. -/
theorem volumeScale_dense (L : ℕ) : volumeScale 1 L (5 * L) ≤ 6 * Real.sqrt L := by
  have hf : volumeScale 1 L (5 * L) = (6 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt L := by
    unfold volumeScale
    norm_num only [Nat.cast_one, Real.one_rpow, one_mul, Nat.cast_mul, Nat.cast_ofNat]
    rw [show (L : ℝ) * (L + 5 * L) = 6 * (L : ℝ) ^ 2 by ring,
      Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ L)]
    norm_num [Real.sqrt_eq_rpow]
  rw [hf]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  calc
    (6 : ℝ) ^ (1 / 4 : ℝ) ≤ (6 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 6 := Real.rpow_one _

end MonoidProduct.FixedHeight.EligibleOneDenseFallback
