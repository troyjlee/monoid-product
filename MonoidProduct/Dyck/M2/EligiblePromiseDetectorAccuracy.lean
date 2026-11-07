import MonoidProduct.Dyck.M2.EligiblePromiseDetector
import MonoidProduct.Dyck.M2.ScalarThresholdSchedule

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Public polynomially small detector errors and dyadic query caps -/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- A public logarithmic repetition budget for error `2⁻ᵉ/(R+1)ᵃ`. -/
def eligibleAccuracyRounds (e a R : ℕ) : ℕ := e + a * Nat.clog 2 (R + 1)

/-- The requested polynomially decreasing error budget. -/
noncomputable def eligibleTargetError (e a R : ℕ) : ℝ := (1 / 2 : ℝ) ^ e / ((R : ℝ) + 1) ^ a

/-- The actual majority error is no larger than its public target. -/
theorem eligibleAccuracyRounds_error (e a R : ℕ) :
    (1 / 4 : ℝ) ^ eligibleAccuracyRounds e a R ≤ eligibleTargetError e a R := by
  have hp : R + 1 ≤ 2 ^ Nat.clog 2 (R + 1) := Nat.le_pow_clog (by norm_num) _
  have hreal : (R : ℝ) + 1 ≤ (2 : ℝ) ^ Nat.clog 2 (R + 1) := by exact_mod_cast hp
  calc
    _ ≤ (1 / 2 : ℝ) ^ eligibleAccuracyRounds e a R :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (1 / 2 : ℝ) ^ e / ((2 : ℝ) ^ Nat.clog 2 (R + 1)) ^ a := by
      simp only [eligibleAccuracyRounds, pow_add, one_div_pow, ← pow_mul]
      rw [Nat.mul_comm a]
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) hreal a

/-- At a dyadic threshold the repetition count grows only linearly in its exponent. -/
theorem eligibleAccuracyRounds_dyadic (e a h : ℕ) :
    eligibleAccuracyRounds e a (2 ^ h) ≤ e + a * (h + 1) := by
  unfold eligibleAccuracyRounds
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have : 0 < 2 ^ h := by positivity
  omega

/-- Public-query extraction can meet the exact polynomial error target. -/
theorem exists_eligibleTargetCircuit {n b R W : ℕ} {J : Window} {S : Finset ℕ}
    (F : EligibleFamily n J S) (hF : F.Feasible) (K : ℝ)
    (hK : 0 < K) (hb : 0 < b) (hk : 0 < eligibleSize J S) (hR : 0 < R)
    (hneg : ∀ x, eligiblePredicate J S x = false →
      F.load x ≤ K * Real.sqrt ((eligibleSize J S : ℝ) + localVolume x J S))
    (hpos : ∀ x, eligiblePredicate J S x = true →
      F.load x ≤ K * Real.sqrt ((b : ℝ) * eligibleSize J S) /
        Real.sqrt (localResetCount x J S : ℝ)) (e a : ℕ) :
    ∃ D : EligibleBooleanCircuit n,
      (D.queries : ℝ) ≤ 16384 * eligibleAccuracyRounds e a R *
        (1 + eligibleDetectorDualCap K b (eligibleSize J S) R W) ∧
      ∀ x, EligibleDetectorPromise J S R W x →
        1 - eligibleTargetError e a R ≤ D.preparation.prob x (eligiblePredicate J S x) := by
  obtain ⟨D, hcap, hD⟩ := exists_eligiblePromiseCircuit F hF K hK hb hk hR hneg hpos
    (eligibleAccuracyRounds e a R)
  refine ⟨D, hcap, ?_⟩
  intro x hx
  have he := eligibleAccuracyRounds_error e a R
  linarith [hD x hx]

end MonoidProduct.M2
