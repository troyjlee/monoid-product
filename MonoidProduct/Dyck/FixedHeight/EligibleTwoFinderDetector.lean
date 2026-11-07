import MonoidProduct.Dyck.FixedHeight.EligibleLiftDetectorNative
import MonoidProduct.Dyck.FixedHeight.EventOneSuccessorCorrect

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Explicit native level-two detector interface for physical finding

This is an intermediate interface populated from the proved level-two family.
It contains actual native circuits, their all-input caps, and their precise
positive/negative promises, not an event-rank or compressed-input oracle.
-/
namespace MonoidProduct.FixedHeight.EligibleTwoFinder
open MonoidProduct.M2 CarrierBase
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- A native E₂ threshold-one detector family, with public asymmetric scale
coefficients. Empty carriers are handled outside the circuit interface. -/
structure DetectorFamily where
  negative : ℕ → ℝ
  positive : ℕ → ℝ
  exponent : ℝ
  negative_pos : ∀ b, 0 < negative b
  positive_pos : ∀ b, 0 < positive b
  exponent_nonneg : 0 ≤ exponent
  circuit : ∀ (n b : ℕ) (J : Window) (S : PublicMask), J.hi ≤ n →
    CarrierDensity b J S → 0 < carrierSize J S → ∀ W t : ℕ, EligibleBooleanCircuit n
  cap : ∀ (n b : ℕ) (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (hD : CarrierDensity b J S) (hk : 0 < carrierSize J S) (W t : ℕ),
    ((circuit n b J S hhi hD hk W t).queries : ℝ) ≤ 16384 * t *
      (1 + liftDetectorDualCap (negative b) (positive b) exponent b (carrierSize J S) 1 W)
  accurate : ∀ (n b : ℕ) (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (hD : CarrierDensity b J S) (hk : 0 < carrierSize J S) (W t : ℕ) (x : M2Word n),
    EligibleLiftDetectorPromise 2 J S 1 W x → 1 - (1 / 4 : ℝ) ^ t ≤
      (circuit n b J S hhi hD hk W t).preparation.prob x (eventPredicate 2 J S x)

/-- Native extraction turns an explicit exact E₂ family and its proved loads
into this detector interface; no detector-existence axiom is introduced. -/
noncomputable def DetectorFamily.ofFamilies (N P : ℕ → ℝ) (ε : ℝ)
    (hN : ∀ b, 0 < N b) (hP : ∀ b, 0 < P b) (hε : 0 ≤ ε)
    (F : ∀ (n b : ℕ) (J : Window) (S : PublicMask), J.hi ≤ n →
      CarrierDensity b J S → EligibleLiftFamily n 2 J S)
    (hF : ∀ n b J S hhi hD, (F n b J S hhi hD).Feasible)
    (hneg : ∀ n b J S hhi hD x, eventPredicate 2 J S x = false →
      (F n b J S hhi hD).load x ≤ N b * Real.sqrt ((carrierSize J S : ℝ) + liftVolume 2 J S x))
    (hpos : ∀ n b J S hhi hD x, eventPredicate 2 J S x = true →
      (F n b J S hhi hD).load x ≤ P b * Real.sqrt ((b : ℝ) * carrierSize J S) *
        multiplicityEnvelope ε (liftCount 2 J S x)) : DetectorFamily := by
  have hex (n b : ℕ) (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
      (hD : CarrierDensity b J S) (hk : 0 < carrierSize J S) (W t : ℕ) :=
    exists_liftPromiseCircuit (q := 2) (R := 1) (W := W) (F n b J S hhi hD)
      (hF n b J S hhi hD) (N b) (P b) ε (hN b) (hP b) hε hD.lower.1 hk
      (by norm_num) (hneg n b J S hhi hD) (hpos n b J S hhi hD) t
  choose D hcap hacc using hex
  exact ⟨N, P, ε, hN, hP, hε, D, hcap, hacc⟩

/-- Exact public cap for the level-two native test at one physical host. -/
noncomputable def detectorCap (F : DetectorFamily) (b k W t : ℕ) : ℝ :=
  16384 * t * (1 + liftDetectorDualCap (F.negative b) (F.positive b) F.exponent b k 1 W)

/-- The native test cap is nonnegative even for an empty host. -/
theorem detectorCap_nonneg (F : DetectorFamily) (b k W t : ℕ) :
    0 ≤ detectorCap F b k W t := by
  unfold detectorCap liftDetectorDualCap
  positivity

/-- One actual native test, with a zero-query false result on an empty carrier. -/
noncomputable def detector (F : DetectorFamily) {n b : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (hD : CarrierDensity b J S) (W t : ℕ) :
    Preparation (Fin n) LazyLetter Bool :=
  if hk : 0 < carrierSize J S then (F.circuit n b J S hhi hD hk W t).preparation
  else Preparation.pure false

/-- The detector's public native cap applies to every input, including all
inputs outside its correctness promise. -/
theorem detector_cost (F : DetectorFamily) {n b : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (hD : CarrierDensity b J S) (W t : ℕ) (x : M2Word n) :
    (detector F J S hhi hD W t).cost x ≤ detectorCap F b (carrierSize J S) W t := by
  unfold detector
  split_ifs with hk
  · rw [EligibleBooleanCircuit.cost]
    exact F.cap n b J S hhi hD hk W t
  · exact detectorCap_nonneg F b _ W t

/-- Positive source count has no volume condition. Negative accuracy uses
only the public `U₂≤W` promise on the same original physical input. -/
theorem detector_correct (F : DetectorFamily) {n b : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (hD : CarrierDensity b J S) (W t : ℕ) (x : M2Word n)
    (hp : 0 < liftCount 2 J S x ∨ liftVolume 2 J S x ≤ W) :
    1 - (1 / 4 : ℝ) ^ t ≤ (detector F J S hhi hD W t).prob x (eventPredicate 2 J S x) := by
  unfold detector
  split_ifs with hk
  · apply F.accurate n b J S hhi hD hk W t x
    rcases hp with hs | hV
    · exact Or.inl hs
    · by_cases hs : liftCount 2 J S x = 0
      · exact Or.inr ⟨hs, hV⟩
      · exact Or.inl (Nat.pos_of_ne_zero hs)
  · have hz : eventCount (extendWord x) J S.starts 2 = 0 := by
      have h := eventCount_le_carrierSize (extendWord x) J S 2
      omega
    rw [eventPredicate_false.mpr hz, Preparation.pure_prob]
    simp only [ite_true]
    have hnon : 0 ≤ (1 / 4 : ℝ) ^ t := by positivity
    linarith

end MonoidProduct.FixedHeight.EligibleTwoFinder
