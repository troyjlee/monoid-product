import MonoidProduct.Dyck.M2.EligibleThresholdDetectorConcrete
import MonoidProduct.Dyck.M2.EligibleFinderGeometry

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Concrete amplified subinterval tests for the shrinking eligible finder -/
namespace MonoidProduct.M2
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

/-- One universal physical-query coefficient for the concrete family-derived detectors. -/
noncomputable def finderDetectorConstant : ℝ := exists_concreteEligibleDyadicSystems.choose

/-- The selected universal coefficient is positive and at least one. -/
theorem finderDetectorConstant_one_le : 1 ≤ finderDetectorConstant :=
  exists_concreteEligibleDyadicSystems.choose_spec.1

/-- The actual finite circuit system selected from the fully proved eligible family. -/
noncomputable def finderDetectorSystem {n b : ℕ} (J : Window) (S : Finset ℕ)
    (hhi : J.hi ≤ n) (hD : EligibleDensity b J S) (hk : 0 < eligibleSize J S) (W t : ℕ) :
    EligibleDyadicSystem n b J S finderDetectorConstant W (2 * (t + 1)) 0 :=
  Classical.choice (exists_concreteEligibleDyadicSystems.choose_spec.2 n b J S hhi hD hk
    W (2 * (t + 1)) 0)

/-- The actual threshold-one test on a physical subwindow, or a public false answer
when its eligible list is empty. -/
noncomputable def finderDetector {n b : ℕ} (J : Window) (S : Finset ℕ)
    (hhi : J.hi ≤ n) (hD : EligibleDensity b J S) (W t : ℕ) :
    Preparation (Fin n) LazyLetter Bool :=
  if hk : 0 < eligibleSize J S then
    ((finderDetectorSystem J S hhi hD hk W t).circuit 0).preparation
  else Preparation.pure false

/-- The fixed native circuit cap holds on every source input, including off-promise words. -/
theorem finderDetector_cost {n b : ℕ} (J : Window) (S : Finset ℕ)
    (hhi : J.hi ≤ n) (hD : EligibleDensity b J S) (W t : ℕ) (x : M2Word n) :
    (finderDetector J S hhi hD W t).cost x ≤
      32768 * (t + 1 : ℕ) *
        (1 + eligibleDetectorDualCap finderDetectorConstant b (eligibleSize J S) 1 W) := by
  unfold finderDetector
  split_ifs with hk
  · have h := (finderDetectorSystem J S hhi hD hk W t).cap 0
    rw [EligibleBooleanCircuit.cost]
    convert h using 1 <;> simp only [eligibleAccuracyRounds, pow_zero, zero_mul, add_zero, Nat.cast_mul]
    ring
  · change (0 : ℝ) ≤ _
    unfold eligibleDetectorDualCap
    positivity

/-- Under the one host-volume event, each current subinterval test is correct with
error at most `4⁻⁽ᵗ⁺¹⁾`; positive inputs need no volume bound. -/
theorem finderDetector_correct {n b : ℕ} (J : Window) (S : Finset ℕ)
    (hhi : J.hi ≤ n) (hD : EligibleDensity b J S) (W t : ℕ) (x : M2Word n)
    (hp : 0 < localResetCount x J S ∨ localVolume x J S ≤ W) :
    1 - (1 / 4 : ℝ) ^ (t + 1) ≤
      (finderDetector J S hhi hD W t).prob x (eligiblePredicate J S x) := by
  unfold finderDetector
  split_ifs with hk
  · have hx : EligibleDetectorPromise J S 1 W x := by
      rcases hp with hr | hV
      · exact Or.inl hr
      · by_cases hr : localResetCount x J S = 0
        · exact Or.inr ⟨hr, hV⟩
        · exact Or.inl (Nat.pos_of_ne_zero hr)
    have hh := (finderDetectorSystem J S hhi hD hk W t).accurate 0 x hx
    have he : eligibleTargetError (2 * (t + 1)) 0 (2 ^ 0) = (1 / 4 : ℝ) ^ (t + 1) := by
      simp only [eligibleTargetError, pow_zero, div_one, pow_mul]
      norm_num
    simpa only [he] using hh
  · rw [eligiblePredicate_of_size_zero J S (by omega), pure_prob]
    simp only [ite_true]
    have hnon : 0 ≤ (1 / 4 : ℝ) ^ (t + 1) := by positivity
    linarith

/-- Host-volume control automatically validates all negative subwindow detector promises. -/
theorem finderDetector_correct_of_host_volume {n b : ℕ} (J : Window) (S : Finset ℕ)
    (hhi : J.hi ≤ n) (hD : EligibleDensity b J S) (W t : ℕ) (x : M2Word n)
    (hV : localVolume x (hostWindow n) S ≤ W) :
    1 - (1 / 4 : ℝ) ^ (t + 1) ≤
      (finderDetector J S hhi hD W t).prob x (eligiblePredicate J S x) := by
  apply finderDetector_correct J S hhi hD W t x (Or.inr ?_)
  exact (eligibleVolume_restrict (x := extendWord x) (S := S)
    (H := J) (J := hostWindow n) ⟨Nat.zero_le _, hhi⟩).trans hV

end MonoidProduct.M2
