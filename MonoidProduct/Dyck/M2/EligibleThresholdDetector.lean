import MonoidProduct.Dyck.M2.EligibleThresholdDetectorBounds

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Concrete descending dyadic detectors from checked eligible families

A real asymmetric eligible family constructs every native circuit in this
system. The finite public schedule ends at threshold one. Both its native cap
and its smaller input-sensitive expected preparation cost are proved here.
The only conditional input is the genuine finite family and its checked loads,
not an assumed detector or an assumed query bound for the desired predicate.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- Concrete dyadic native circuits, with their public caps and promised accuracy. -/
structure EligibleDyadicSystem (n b : ℕ) (J : Window) (S : Finset ℕ)
    (K : ℝ) (W e a : ℕ) where
  circuit : ℕ → EligibleBooleanCircuit n
  cap : ∀ h, ((circuit h).queries : ℝ) ≤
    16384 * eligibleAccuracyRounds e a (2 ^ h) *
      (1 + eligibleDetectorDualCap K b (eligibleSize J S) (2 ^ h) W)
  accurate : ∀ h x, EligibleDetectorPromise J S (2 ^ h) W x →
    1 - eligibleTargetError e a (2 ^ h) ≤
      (circuit h).preparation.prob x (eligiblePredicate J S x)

/-- Actual circuits for every public threshold are extracted from the supplied family. -/
theorem exists_eligibleDyadicSystem {n b : ℕ} {J : Window} {S : Finset ℕ}
    (F : EligibleFamily n J S) (hF : F.Feasible) (K : ℝ)
    (hK : 0 < K) (hb : 0 < b) (hk : 0 < eligibleSize J S)
    (hneg : ∀ x, eligiblePredicate J S x = false →
      F.load x ≤ K * Real.sqrt ((eligibleSize J S : ℝ) + localVolume x J S))
    (hpos : ∀ x, eligiblePredicate J S x = true →
      F.load x ≤ K * Real.sqrt ((b : ℝ) * eligibleSize J S) /
        Real.sqrt (localResetCount x J S : ℝ)) (W e a : ℕ) :
    Nonempty (EligibleDyadicSystem n b J S K W e a) := by
  classical
  have hex := fun h : ℕ => exists_eligibleTargetCircuit F hF K hK hb hk
    (by positivity : 0 < 2 ^ h) hneg hpos e a (W := W)
  choose D hcap hacc using hex
  exact ⟨D, hcap, hacc⟩

/-- Number of public dyadic thresholds, including one. -/
def eligibleThresholdDepth (k : ℕ) : ℕ := Nat.log 2 k + 1

/-- A coefficient independent of physical input and reset count. -/
noncomputable def eligibleScheduleConstant (K : ℝ) (b k W e a : ℕ) : ℝ :=
  32768 * (e + a : ℕ) * eligibleDetectorScale K b k W

namespace EligibleDyadicSystem

variable {n b : ℕ} {J : Window} {S : Finset ℕ} {K : ℝ} {W e a : ℕ}
    (D : EligibleDyadicSystem n b J S K W e a)

/-- The actual finite native circuit, with public threshold depth. -/
noncomputable def native : OTrial (Fin n) LazyLetter Unit :=
  eligibleThresholdCircuit D.circuit (eligibleThresholdDepth (eligibleSize J S))

/-- The stopped-history preparation of exactly that circuit's outcome law. -/
def preparation : Preparation (Fin n) LazyLetter (Option Unit) :=
  eligibleThresholdPreparation D.circuit (eligibleThresholdDepth (eligibleSize J S))

/-- The schedule preparation is realized by an actual finite capped native procedure. -/
theorem preparation_prob (x : M2Word n) (o : Option Unit) :
    D.preparation.prob x o = D.native.pr x o := eligibleThresholdPreparation_prob _ _ _ _

/-- Every threshold in the finite schedule is at most the public eligible size. -/
theorem threshold_le_size (hk : 0 < eligibleSize J S) {h : ℕ}
    (hh : h < eligibleThresholdDepth (eligibleSize J S)) : 2 ^ h ≤ eligibleSize J S := by
  apply Nat.pow_le_of_le_log hk.ne'
  unfold eligibleThresholdDepth at hh
  omega

/-- The actual circuit caps have the required decreasing geometric profile. -/
theorem geometric_cap (hK : 1 ≤ K) (hb : 1 ≤ b) (hk : 0 < eligibleSize J S)
    (h : ℕ) (hh : h < eligibleThresholdDepth (eligibleSize J S)) :
    ((D.circuit h).queries : ℝ) ≤
      eligibleScheduleConstant K b (eligibleSize J S) W e a *
        ((h : ℝ) + 1) * thresholdRatio ^ h :=
  eligibleTargetCircuit_dyadic_cap (D.circuit h) hK hb (threshold_le_size hk hh) (D.cap h)

/-- A deterministic finite cap holds on every input, promised or not. -/
theorem native_cap (hK : 1 ≤ K) (hb : 1 ≤ b) (hk : 0 < eligibleSize J S) :
    (D.native.q : ℝ) ≤ eligibleScheduleConstant K b (eligibleSize J S) W e a /
      (1 - thresholdRatio) ^ 2 := by
  apply eligibleThresholdCircuit_geometric_cap _ _ _ _
    (by unfold eligibleScheduleConstant eligibleDetectorScale; positivity)
    thresholdRatio_mem.1.le thresholdRatio_mem.2
  exact D.geometric_cap hK hb hk

/-- Any useful threshold supplies the complete procedure's false-negative tail.
There is no volume restriction on this positive input. -/
theorem positive_failure (j : ℕ) (hj : j < eligibleThresholdDepth (eligibleSize J S))
    (x : M2Word n) (hr : 2 ^ j ≤ localResetCount x J S) :
    D.preparation.prob x none ≤ eligibleTargetError e a (2 ^ j) := by
  apply (eligibleThresholdPreparation_none_le D.circuit _ j hj x).trans
  exact eligibleCircuit_positive (D.circuit j) _ (by positivity) (D.accurate j) x hr

/-- The expected physical-query cost has a threshold-sensitive decreasing bound.
All circuits above the useful threshold may behave arbitrarily off promise. -/
theorem positive_cost (hK : 1 ≤ K) (hb : 1 ≤ b) (hk : 0 < eligibleSize J S)
    (j : ℕ) (hj : j < eligibleThresholdDepth (eligibleSize J S))
    (x : M2Word n) (hr : 2 ^ j ≤ localResetCount x J S) :
    D.preparation.cost x ≤ eligibleScheduleConstant K b (eligibleSize J S) W e a *
      (((j : ℝ) + 1) * thresholdRatio ^ j + eligibleTargetError e a (2 ^ j)) /
        (1 - thresholdRatio) ^ 2 := by
  apply eligibleThresholdPreparation_geometric_cost D.circuit _ j hj
    _ _ _ (by unfold eligibleScheduleConstant eligibleDetectorScale; positivity)
    thresholdRatio_mem.1.le thresholdRatio_mem.2
    (by unfold eligibleTargetError; positivity) (D.geometric_cap hK hb hk) x
  exact eligibleCircuit_positive (D.circuit j) _ (by positivity) (D.accurate j) x hr

/-- Negative false positives have a uniform summable error budget. -/
theorem negative_error (ha : 0 < a) (x : M2Word n)
    (hz : localResetCount x J S = 0) (hW : localVolume x J S ≤ W) :
    D.preparation.prob x (some ()) ≤ 2 * (1 / 2 : ℝ) ^ e := by
  apply (eligibleThresholdPreparation_some_le D.circuit _ x).trans
  apply le_trans (Finset.sum_le_sum (fun h _ =>
    eligibleCircuit_negative (D.circuit h) _ (D.accurate h) x hz hW))
  exact eligibleTargetError_sum e a _ ha

end EligibleDyadicSystem
end MonoidProduct.M2
