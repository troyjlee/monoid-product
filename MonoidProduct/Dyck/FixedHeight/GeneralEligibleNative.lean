import MonoidProduct.Dyck.FixedHeight.GeneralCarrier
import MonoidProduct.Dyck.FixedHeight.EligibleLiftDetectorNative

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Height-parametric same-dual native physical detectors

The public spacing constants and event level are explicit. The circuit
factory is proved from one exact asymmetric vector family; it does not
postulate a hidden event oracle or combine unrelated negative/positive duals.
-/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- One exact physical witness family on the whole stated public-spacing class. -/
structure GeneralEligibleWitness (q G D : ℕ) where
  negative : ℕ → ℝ
  positive : ℕ → ℝ
  exponent : ℝ
  negative_pos : ∀ b, 0 < negative b
  positive_pos : ∀ b, 0 < positive b
  exponent_nonneg : 0 ≤ exponent
  witness : ∀ (n b : ℕ) (J : Window) (S : PublicMask), J.hi ≤ n →
    GeneralCarrier G D b J S → EligibleLiftFamily n q J S
  feasible : ∀ n b J S hhi hD, (witness n b J S hhi hD).Feasible
  negative_load : ∀ n b J S hhi hD x, eventPredicate q J S x = false →
    (witness n b J S hhi hD).load x ≤
      negative b * Real.sqrt ((carrierSize J S:ℝ)+liftVolume q J S x)
  positive_load : ∀ n b J S hhi hD x, eventPredicate q J S x = true →
    (witness n b J S hhi hD).load x ≤
      positive b * Real.sqrt ((b:ℝ)*carrierSize J S) *
        multiplicityEnvelope exponent (liftCount q J S x)

/-- Actual finite native circuits, including their all-input caps and exact
positive-multiplicity/negative-volume promise. Empty carriers are omitted. -/
structure GeneralNativeDetector (q G D : ℕ) where
  negative : ℕ → ℝ
  positive : ℕ → ℝ
  exponent : ℝ
  negative_pos : ∀ b, 0 < negative b
  positive_pos : ∀ b, 0 < positive b
  exponent_nonneg : 0 ≤ exponent
  circuit : ∀ (n b : ℕ) (J : Window) (S : PublicMask), J.hi ≤ n →
    GeneralCarrier G D b J S → 0 < carrierSize J S →
    ∀ R W t : ℕ, 0 < R → EligibleBooleanCircuit n
  cap : ∀ n b J S hhi hD hk R W t hR,
    ((circuit n b J S hhi hD hk R W t hR).queries:ℝ) ≤
      16384*t*(1+liftDetectorDualCap (negative b) (positive b) exponent b (carrierSize J S) R W)
  accurate : ∀ n b J S hhi hD hk R W t hR x,
    EligibleLiftDetectorPromise q J S R W x →
      1-(1/4:ℝ)^t ≤ (circuit n b J S hhi hD hk R W t hR).preparation.prob x
        (eventPredicate q J S x)

/-- Exact same-family witnesses produce native circuits with explicit absolute
extraction/amplification overhead. No operational premise is added. -/
noncomputable def GeneralEligibleWitness.toNative {q G D : ℕ}
    (F : GeneralEligibleWitness q G D) : GeneralNativeDetector q G D := by
  have hex (n b : ℕ) (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
      (hD : GeneralCarrier G D b J S) (hk : 0 < carrierSize J S)
      (R W t : ℕ) (hR : 0 < R) :=
    exists_liftPromiseCircuit (q:=q) (R:=R) (W:=W) (F.witness n b J S hhi hD)
      (F.feasible n b J S hhi hD) (F.negative b) (F.positive b) F.exponent
      (F.negative_pos b) (F.positive_pos b) F.exponent_nonneg hD.scale_pos hk hR
      (F.negative_load n b J S hhi hD) (F.positive_load n b J S hhi hD) t
  choose Q hc ha using hex
  exact ⟨F.negative,F.positive,F.exponent,F.negative_pos,F.positive_pos,
    F.exponent_nonneg,Q,hc,ha⟩

/-- The native coefficient data is exactly the original same-family data. -/
@[simp] theorem GeneralEligibleWitness.toNative_parameters {q G D : ℕ}
    (F : GeneralEligibleWitness q G D) :
    F.toNative.negative = F.negative ∧ F.toNative.positive = F.positive ∧
      F.toNative.exponent = F.exponent := ⟨rfl,rfl,rfl⟩

/-- Threshold-one physical decision handles empty public carriers with zero queries. -/
noncomputable def GeneralNativeDetector.decision {q G D n b : ℕ}
    (F : GeneralNativeDetector q G D) (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (hD : GeneralCarrier G D b J S) (W t : ℕ) : Preparation (Fin n) LazyLetter Bool :=
  if hk : 0 < carrierSize J S then
    (F.circuit n b J S hhi hD hk 1 W t (by decide)).preparation
  else Preparation.pure false

/-- The native decision has the same fixed all-input query bound, whether or not
its input satisfies the negative volume promise. -/
theorem GeneralNativeDetector.decision_cost {q G D n b : ℕ}
    (F : GeneralNativeDetector q G D) (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (hD : GeneralCarrier G D b J S) (W t : ℕ) (x : M2Word n) :
    (F.decision J S hhi hD W t).cost x ≤
      16384*t*(1+liftDetectorDualCap (F.negative b) (F.positive b)
        F.exponent b (carrierSize J S) 1 W) := by
  unfold decision
  split_ifs with hk
  · rw [EligibleBooleanCircuit.cost]
    exact F.cap n b J S hhi hD hk 1 W t (by decide)
  · unfold liftDetectorDualCap
    change (0:ℝ) ≤ _
    positivity

/-- Every positive input is promised without a volume condition. Only negative
correctness requires the public allowance on the actual physical volume. -/
theorem GeneralNativeDetector.decision_correct {q G D n b : ℕ}
    (F : GeneralNativeDetector q G D) (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (hD : GeneralCarrier G D b J S) (W t : ℕ) (x : M2Word n)
    (hp : 0 < liftCount q J S x ∨ liftVolume q J S x ≤ W) :
    1-(1/4:ℝ)^t ≤ (F.decision J S hhi hD W t).prob x (eventPredicate q J S x) := by
  unfold decision
  split_ifs with hk
  · apply F.accurate n b J S hhi hD hk 1 W t (by decide) x
    rcases hp with hs | hv
    · exact Or.inl hs
    · by_cases hz : liftCount q J S x = 0
      · exact Or.inr ⟨hz,hv⟩
      · exact Or.inl (Nat.pos_of_ne_zero hz)
  · have hz : liftCount q J S x = 0 := by
      have h := liftCount_le_carrierSize J S x (q:=q)
      omega
    rw [eventPredicate_false.mpr hz,Preparation.pure_prob]
    simp only [ite_true]
    have hnon : 0 ≤ (1/4:ℝ)^t := by positivity
    linarith

end MonoidProduct.FixedHeight
