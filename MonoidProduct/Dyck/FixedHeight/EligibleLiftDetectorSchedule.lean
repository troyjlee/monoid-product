import MonoidProduct.Dyck.FixedHeight.EligibleLiftDetectorCaps

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual descending physical event detectors at arbitrary fixed height -/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- Actual native dyadic circuits, retaining both public asymmetric prefactors
and an arbitrary positive target multiplicity exponent. -/
structure EligibleLiftDyadicSystem (n q b : ℕ) (J : Window) (S : PublicMask)
    (N P ε : ℝ) (W e a : ℕ) where
  circuit : ℕ → EligibleBooleanCircuit n
  cap : ∀ h, ((circuit h).queries : ℝ) ≤
    16384 * eligibleAccuracyRounds e a (2 ^ h) *
      (1 + liftDetectorDualCap N P ε b (carrierSize J S) (2 ^ h) W)
  accurate : ∀ h x, EligibleLiftDetectorPromise q J S (2 ^ h) W x →
    1 - eligibleTargetError e a (2 ^ h) ≤
      (circuit h).preparation.prob x (eventPredicate q J S x)

/-- Uniform native extraction from one exact asymmetric family supplies all
thresholds. No off-promise correctness is asserted or required. -/
theorem exists_eligibleLiftDyadicSystem {n q b : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n q J S) (hF : F.Feasible) (N P ε : ℝ)
    (hN : 0 < N) (hP : 0 < P) (hε : 0 ≤ ε)
    (hb : 0 < b) (hk : 0 < carrierSize J S)
    (hneg : ∀ x, eventPredicate q J S x = false →
      F.load x ≤ N * Real.sqrt ((carrierSize J S : ℝ) + liftVolume q J S x))
    (hpos : ∀ x, eventPredicate q J S x = true →
      F.load x ≤ P * Real.sqrt ((b : ℝ) * carrierSize J S) *
        multiplicityEnvelope ε (liftCount q J S x)) (W e a : ℕ) :
    Nonempty (EligibleLiftDyadicSystem n q b J S N P ε W e a) := by
  classical
  have hex := fun h : ℕ => exists_liftTargetCircuit F hF N P ε hN hP hε hb hk
    (by positivity : 0 < 2 ^ h) hneg hpos e a (W := W)
  choose D hcap hacc using hex
  exact ⟨D, hcap, hacc⟩

/-- A public schedule coefficient, independent of the unknown event count. -/
noncomputable def liftScheduleConstant (N P : ℝ) (b k W e a : ℕ) : ℝ :=
  32768 * (e + a : ℕ) * liftDetectorScale N P b k W

namespace EligibleLiftDyadicSystem

variable {n q b : ℕ} {J : Window} {S : PublicMask} {N P ε : ℝ} {W e a : ℕ}
    (D : EligibleLiftDyadicSystem n q b J S N P ε W e a)

/-- The actual finite native circuit, with public threshold depth. -/
noncomputable def native : OTrial (Fin n) LazyLetter Unit :=
  eligibleThresholdCircuit D.circuit (eligibleThresholdDepth (carrierSize J S))

/-- The stopped-history preparation of exactly that circuit's outcome law. -/
def preparation : Preparation (Fin n) LazyLetter (Option Unit) :=
  eligibleThresholdPreparation D.circuit (eligibleThresholdDepth (carrierSize J S))

/-- The schedule preparation is realized by an actual finite capped native procedure. -/
theorem preparation_prob (x : M2Word n) (o : Option Unit) :
    D.preparation.prob x o = D.native.pr x o := eligibleThresholdPreparation_prob _ _ _ _

/-- Every threshold in the finite schedule is at most the public eligible size. -/
theorem threshold_le_size (hk : 0 < carrierSize J S) {h : ℕ}
    (hh : h < eligibleThresholdDepth (carrierSize J S)) : 2 ^ h ≤ carrierSize J S := by
  apply Nat.pow_le_of_le_log hk.ne'
  unfold eligibleThresholdDepth at hh
  omega

/-- The actual circuit caps have the required decreasing geometric profile. -/
theorem geometric_cap (hN : 1 ≤ N) (hP : 1 ≤ P) (hε : 0 < ε) (hεmax : ε ≤ 1 / 2) (hb : 1 ≤ b) (hk : 0 < carrierSize J S)
    (h : ℕ) (hh : h < eligibleThresholdDepth (carrierSize J S)) :
    ((D.circuit h).queries : ℝ) ≤
      liftScheduleConstant N P b (carrierSize J S) W e a *
        ((h : ℝ) + 1) * (liftThresholdRatio ε) ^ h :=
  liftTargetCircuit_dyadic_cap (D.circuit h) hN hP hεmax hb (threshold_le_size hk hh) (D.cap h)

/-- A deterministic finite cap holds on every input, promised or not. -/
theorem native_cap (hN : 1 ≤ N) (hP : 1 ≤ P) (hε : 0 < ε) (hεmax : ε ≤ 1 / 2) (hb : 1 ≤ b) (hk : 0 < carrierSize J S) :
    (D.native.q : ℝ) ≤ liftScheduleConstant N P b (carrierSize J S) W e a /
      (1 - liftThresholdRatio ε) ^ 2 := by
  apply eligibleThresholdCircuit_geometric_cap _ _ _ _
    (by unfold liftScheduleConstant liftDetectorScale; positivity)
    (liftThresholdRatio_mem hε).1.le (liftThresholdRatio_mem hε).2
  exact D.geometric_cap hN hP hε hεmax hb hk

/-- Any useful threshold supplies the complete procedure's false-negative tail.
There is no volume restriction on this positive input. -/
theorem positive_failure (j : ℕ) (hj : j < eligibleThresholdDepth (carrierSize J S))
    (x : M2Word n) (hr : 2 ^ j ≤ liftCount q J S x) :
    D.preparation.prob x none ≤ eligibleTargetError e a (2 ^ j) := by
  apply (eligibleThresholdPreparation_none_le D.circuit _ j hj x).trans
  exact liftCircuit_positive (D.circuit j) _ (by positivity) (D.accurate j) x hr

/-- The expected physical-query cost has a threshold-sensitive decreasing bound.
All circuits above the useful threshold may behave arbitrarily off promise. -/
theorem positive_cost (hN : 1 ≤ N) (hP : 1 ≤ P) (hε : 0 < ε) (hεmax : ε ≤ 1 / 2) (hb : 1 ≤ b) (hk : 0 < carrierSize J S)
    (j : ℕ) (hj : j < eligibleThresholdDepth (carrierSize J S))
    (x : M2Word n) (hr : 2 ^ j ≤ liftCount q J S x) :
    D.preparation.cost x ≤ liftScheduleConstant N P b (carrierSize J S) W e a *
      (((j : ℝ) + 1) * (liftThresholdRatio ε) ^ j + eligibleTargetError e a (2 ^ j)) /
        (1 - liftThresholdRatio ε) ^ 2 := by
  apply eligibleThresholdPreparation_geometric_cost D.circuit _ j hj
    _ _ _ (by unfold liftScheduleConstant liftDetectorScale; positivity)
    (liftThresholdRatio_mem hε).1.le (liftThresholdRatio_mem hε).2
    (by unfold eligibleTargetError; positivity) (D.geometric_cap hN hP hε hεmax hb hk) x
  exact liftCircuit_positive (D.circuit j) _ (by positivity) (D.accurate j) x hr

/-- Negative false positives have a uniform summable error budget. -/
theorem negative_error (ha : 0 < a) (x : M2Word n)
    (hz : liftCount q J S x = 0) (hW : liftVolume q J S x ≤ W) :
    D.preparation.prob x (some ()) ≤ 2 * (1 / 2 : ℝ) ^ e := by
  apply (eligibleThresholdPreparation_some_le D.circuit _ x).trans
  apply le_trans (Finset.sum_le_sum (fun h _ =>
    liftCircuit_negative (D.circuit h) _ (D.accurate h) x hz hW))
  exact eligibleTargetError_sum e a _ ha

end EligibleLiftDyadicSystem
end MonoidProduct.FixedHeight
