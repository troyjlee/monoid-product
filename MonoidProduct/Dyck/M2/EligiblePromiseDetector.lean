import MonoidProduct.Dyck.M2.EligiblePromiseDetectorDual

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Native capped and amplified eligible promise detectors

These are actual finite quantum circuits over the original lazy-word oracle.
Their cap holds on every word, including words outside the promise. Accuracy
is proved only on the explicit high-reset / bounded-volume-zero promise.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- A finite native Boolean circuit with an explicit deterministic query cap. -/
structure EligibleBooleanCircuit (n : ℕ) where
  workspace : Type
  fintypeWorkspace : Fintype workspace
  decidableWorkspace : DecidableEq workspace
  queries : ℕ
  algorithm : QAlg (Fin n) LazyLetter Bool workspace

attribute [instance] EligibleBooleanCircuit.fintypeWorkspace
  EligibleBooleanCircuit.decidableWorkspace

/-- Retain the entire native circuit history, paying its deterministic cap. -/
def EligibleBooleanCircuit.preparation {n : ℕ} (D : EligibleBooleanCircuit n) :
    Preparation (Fin n) LazyLetter Bool := Preparation.ofQAlg D.algorithm D.queries

/-- The physical query cap is fixed even on every off-promise input. -/
theorem EligibleBooleanCircuit.cost {n : ℕ} (D : EligibleBooleanCircuit n) (x : M2Word n) :
    D.preparation.cost x = D.queries := rfl

/-- Two copies per accuracy bit give error exactly `4⁻ᵗ` in the majority estimate. -/
theorem eligible_amplification_error (t : ℕ) :
    (2 : ℝ) ^ (2 * t) * (1 / 16 : ℝ) ^ ((2 * t + 1) / 2) = (1 / 4 : ℝ) ^ t := by
  have ht : (2 * t + 1) / 2 = t := by omega
  rw [ht, pow_mul, ← mul_pow]
  norm_num

/-- Extract and amplify the checked balanced promise dual into a real capped circuit. -/
theorem exists_eligiblePromiseCircuit {n b R W : ℕ} {J : Window} {S : Finset ℕ}
    (F : EligibleFamily n J S) (hF : F.Feasible) (K : ℝ)
    (hK : 0 < K) (hb : 0 < b) (hk : 0 < eligibleSize J S) (hR : 0 < R)
    (hneg : ∀ x, eligiblePredicate J S x = false →
      F.load x ≤ K * Real.sqrt ((eligibleSize J S : ℝ) + localVolume x J S))
    (hpos : ∀ x, eligiblePredicate J S x = true →
      F.load x ≤ K * Real.sqrt ((b : ℝ) * eligibleSize J S) /
        Real.sqrt (localResetCount x J S : ℝ)) (t : ℕ) :
    ∃ D : EligibleBooleanCircuit n,
      (D.queries : ℝ) ≤ 16384 * t *
        (1 + eligibleDetectorDualCap K b (eligibleSize J S) R W) ∧
      ∀ x, EligibleDetectorPromise J S R W x →
        1 - (1 / 4 : ℝ) ^ t ≤ D.preparation.prob x (eligiblePredicate J S x) := by
  classical
  obtain ⟨L, hL, P, hP⟩ := eligibleDetector_hasDualOn F hF K hK hb hk hR hneg hpos
  let := hL
  obtain ⟨q, hq, hcost⟩ := exists_algorithm_of_dualPairOn_uniform P hP
    (Real.sqrt_nonneg _)
  obtain ⟨Z, hZ, hdZ, A, hA⟩ := amplify (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (by norm_num : (1 / 16 : ℝ) ≤ 1) hq (2 * t)
  let := hZ
  let := hdZ
  let D : EligibleBooleanCircuit n := ⟨Z, hZ, hdZ, 2 * t * q, A⟩
  refine ⟨D, ?_, ?_⟩
  · change ((2 * t * q : ℕ) : ℝ) ≤ _
    push_cast
    have h := mul_le_mul_of_nonneg_left hcost (show (0 : ℝ) ≤ 2 * t by positivity)
    dsimp [uniformExtractionConstant] at h
    nlinarith
  · intro x hx
    have h := hA (⟨x, hx⟩ : EligibleDetectorInput n J S R W)
    rw [eligible_amplification_error] at h
    change 1 - (1 / 4 : ℝ) ^ t ≤ (Preparation.ofQAlg A (2 * t * q)).prob x _
    rw [Preparation.ofQAlg_prob]
    exact h

/-- A native promise detector has a false-negative bound on all high-reset inputs,
regardless of their volume. -/
theorem eligibleCircuit_positive {n R W : ℕ} {J : Window} {S : Finset ℕ}
    (D : EligibleBooleanCircuit n) (δ : ℝ) (hR : 0 < R)
    (hD : ∀ x, EligibleDetectorPromise J S R W x →
      1 - δ ≤ D.preparation.prob x (eligiblePredicate J S x))
    (x : M2Word n) (hx : R ≤ localResetCount x J S) :
    D.preparation.prob x false ≤ δ := by
  have hp : eligiblePredicate J S x = true := eligiblePredicate_true.mpr (lt_of_lt_of_le hR hx)
  have h := hD x (Or.inl hx)
  rw [hp] at h
  have hs := D.preparation.sum_prob x
  rw [Fintype.sum_bool] at hs
  linarith

/-- Negative false positives are bounded under the stated negative-volume promise. -/
theorem eligibleCircuit_negative {n R W : ℕ} {J : Window} {S : Finset ℕ}
    (D : EligibleBooleanCircuit n) (δ : ℝ)
    (hD : ∀ x, EligibleDetectorPromise J S R W x →
      1 - δ ≤ D.preparation.prob x (eligiblePredicate J S x))
    (x : M2Word n) (hz : localResetCount x J S = 0) (hW : localVolume x J S ≤ W) :
    D.preparation.prob x true ≤ δ := by
  have h := hD x (Or.inr ⟨hz, hW⟩)
  rw [eligiblePredicate_false.mpr hz] at h
  have hs := D.preparation.sum_prob x
  rw [Fintype.sum_bool] at hs
  linarith

end MonoidProduct.M2
