import MonoidProduct.Dyck.FixedHeight.EligibleLiftDetectorDual
import MonoidProduct.Dyck.M2.EligiblePromiseDetectorAccuracy

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Native finite capped promise circuits for arbitrary eligible-event height -/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- Uniform extraction and amplification produce an actual finite native circuit.
Its cap holds on every physical input, including off-promise inputs. -/
theorem exists_liftPromiseCircuit {n q b R W : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n q J S) (hF : F.Feasible) (N P ε : ℝ)
    (hN : 0 < N) (hP : 0 < P) (hε : 0 ≤ ε)
    (hb : 0 < b) (hk : 0 < carrierSize J S) (hR : 0 < R)
    (hneg : ∀ x, eventPredicate q J S x = false →
      F.load x ≤ N * Real.sqrt ((carrierSize J S : ℝ) + liftVolume q J S x))
    (hpos : ∀ x, eventPredicate q J S x = true →
      F.load x ≤ P * Real.sqrt ((b : ℝ) * carrierSize J S) *
        multiplicityEnvelope ε (liftCount q J S x)) (t : ℕ) :
    ∃ D : EligibleBooleanCircuit n,
      (D.queries : ℝ) ≤ 16384 * t *
        (1 + liftDetectorDualCap N P ε b (carrierSize J S) R W) ∧
      ∀ x, EligibleLiftDetectorPromise q J S R W x →
        1 - (1 / 4 : ℝ) ^ t ≤ D.preparation.prob x (eventPredicate q J S x) := by
  classical
  obtain ⟨L,hL,D,hD⟩ := liftDetector_hasDualOn F hF N P ε hN hP hε hb hk hR hneg hpos
  let := hL
  obtain ⟨queries,hqueries,hcost⟩ := exists_algorithm_of_dualPairOn_uniform D hD
    (Real.sqrt_nonneg _)
  obtain ⟨Z,hZ,hdZ,A,hA⟩ := amplify (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (by norm_num : (1 / 16 : ℝ) ≤ 1) hqueries (2 * t)
  let := hZ
  let := hdZ
  let circuit : EligibleBooleanCircuit n := ⟨Z,hZ,hdZ,2*t*queries,A⟩
  refine ⟨circuit,?_,?_⟩
  · change ((2 * t * queries : ℕ) : ℝ) ≤ _
    push_cast
    have h := mul_le_mul_of_nonneg_left hcost (show (0 : ℝ) ≤ 2*t by positivity)
    dsimp [uniformExtractionConstant] at h
    nlinarith
  · intro x hx
    have h := hA (⟨x,hx⟩ : EligibleLiftDetectorInput n q J S R W)
    rw [eligible_amplification_error] at h
    change 1 - (1 / 4 : ℝ) ^ t ≤ (Preparation.ofQAlg A (2*t*queries)).prob x _
    rw [Preparation.ofQAlg_prob]
    exact h

/-- High multiplicity gives the native detector's positive accuracy with no
bound whatsoever on the positive input's physical volume. -/
theorem liftCircuit_positive {n q R W : ℕ} {J : Window} {S : PublicMask}
    (D : EligibleBooleanCircuit n) (δ : ℝ) (hR : 0 < R)
    (hD : ∀ x, EligibleLiftDetectorPromise q J S R W x →
      1 - δ ≤ D.preparation.prob x (eventPredicate q J S x))
    (x : M2Word n) (hx : R ≤ liftCount q J S x) :
    D.preparation.prob x false ≤ δ := by
  have hp : eventPredicate q J S x = true := eventPredicate_true.mpr (hR.trans_le hx)
  have h := hD x (Or.inl hx)
  rw [hp] at h
  have hs := D.preparation.sum_prob x
  rw [Fintype.sum_bool] at hs
  linarith

/-- Zero-target false positives are controlled on the stated negative-volume promise. -/
theorem liftCircuit_negative {n q R W : ℕ} {J : Window} {S : PublicMask}
    (D : EligibleBooleanCircuit n) (δ : ℝ)
    (hD : ∀ x, EligibleLiftDetectorPromise q J S R W x →
      1 - δ ≤ D.preparation.prob x (eventPredicate q J S x))
    (x : M2Word n) (hz : liftCount q J S x = 0) (hW : liftVolume q J S x ≤ W) :
    D.preparation.prob x true ≤ δ := by
  have h := hD x (Or.inr ⟨hz,hW⟩)
  rw [eventPredicate_false.mpr hz] at h
  have hs := D.preparation.sum_prob x
  rw [Fintype.sum_bool] at hs
  linarith

/-- An explicit logarithmic repetition schedule meets polynomially small target error. -/
theorem exists_liftTargetCircuit {n q b R W : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n q J S) (hF : F.Feasible) (N P ε : ℝ)
    (hN : 0 < N) (hP : 0 < P) (hε : 0 ≤ ε)
    (hb : 0 < b) (hk : 0 < carrierSize J S) (hR : 0 < R)
    (hneg : ∀ x, eventPredicate q J S x = false →
      F.load x ≤ N * Real.sqrt ((carrierSize J S : ℝ) + liftVolume q J S x))
    (hpos : ∀ x, eventPredicate q J S x = true →
      F.load x ≤ P * Real.sqrt ((b : ℝ) * carrierSize J S) *
        multiplicityEnvelope ε (liftCount q J S x)) (e a : ℕ) :
    ∃ D : EligibleBooleanCircuit n,
      (D.queries : ℝ) ≤ 16384 * eligibleAccuracyRounds e a R *
        (1 + liftDetectorDualCap N P ε b (carrierSize J S) R W) ∧
      ∀ x, EligibleLiftDetectorPromise q J S R W x →
        1 - eligibleTargetError e a R ≤ D.preparation.prob x (eventPredicate q J S x) := by
  obtain ⟨D,hcap,hD⟩ := exists_liftPromiseCircuit F hF N P ε hN hP hε hb hk hR hneg hpos
    (eligibleAccuracyRounds e a R)
  refine ⟨D,hcap,?_⟩
  intro x hx
  have he := eligibleAccuracyRounds_error e a R
  linarith [hD x hx]

end MonoidProduct.FixedHeight
