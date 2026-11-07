import MonoidProduct.Dyck.M2.EligibleThresholdDetector
import MonoidProduct.Dyck.M2.StratifiedMaskConcentration

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Chebyshev averaging for actual finite detector preparations

All averages use the original uniform finite mask law. A failed lower-tail
mask is charged probability one; on every other mask, a useful public dyadic
threshold supplies its proved native circuit error. No conditional-volume
expectation or multiplicative Chernoff premise is used.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- A physical preparation with a count-conditioned NO bound inherits the
unconditional Chebyshev lower tail under a fresh uniform stratified mask. -/
theorem stratifiedPreparation_average_no {k b n : ℕ} (hb : 0 < b)
    (R : Finset (StratifiedSite k b)) (hR : 0 < R.card)
    (P : StratifiedMask k b → Preparation (Fin n) LazyLetter (Option Unit))
    (x : M2Word n) (t : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (ht : (t : ℝ) ≤ ((R.card : ℝ) / b) / 2)
    (hgood : ∀ σ, t ≤ stratifiedResetCount R σ → (P σ).prob x none ≤ δ) :
    stratifiedAverage (fun σ => (P σ).prob x none) ≤ 4 / ((R.card : ℝ) / b) + δ := by
  classical
  have hp := stratifiedAverage_mono (fun σ : StratifiedMask k b => show
      (P σ).prob x none ≤
        (if (stratifiedResetCount R σ : ℝ) < ((R.card : ℝ) / b) / 2 then 1 else 0) + δ from by
    by_cases h : (stratifiedResetCount R σ : ℝ) < ((R.card : ℝ) / b) / 2
    · simp only [h, ite_true]
      linarith [(P σ).prob_le_one x none]
    · simp only [h, ite_false, zero_add]
      apply hgood σ
      have hc : (t : ℝ) ≤ stratifiedResetCount R σ := by linarith
      exact_mod_cast hc)
  rw [stratifiedAverage_add, stratifiedAverage_const hb] at hp
  exact hp.trans (add_le_add (stratified_reset_lower_tail hb R hR) le_rfl)

/-- Fixed-input expected cost pays a uniform cap only on the Chebyshev bad
masks, and the smaller useful-threshold cost on all remaining masks. -/
theorem stratifiedPreparation_average_cost {k b n : ℕ} (hb : 0 < b)
    (R : Finset (StratifiedSite k b)) (hR : 0 < R.card)
    (P : StratifiedMask k b → Preparation (Fin n) LazyLetter (Option Unit))
    (x : M2Word n) (t : ℕ) (C G : ℝ) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (ht : (t : ℝ) ≤ ((R.card : ℝ) / b) / 2)
    (hcap : ∀ σ, (P σ).cost x ≤ C)
    (hgood : ∀ σ, t ≤ stratifiedResetCount R σ → (P σ).cost x ≤ G) :
    stratifiedAverage (fun σ => (P σ).cost x) ≤ C * (4 / ((R.card : ℝ) / b)) + G := by
  classical
  have hp := stratifiedAverage_mono (fun σ : StratifiedMask k b => show
      (P σ).cost x ≤ C *
        (if (stratifiedResetCount R σ : ℝ) < ((R.card : ℝ) / b) / 2 then 1 else 0) + G from by
    by_cases h : (stratifiedResetCount R σ : ℝ) < ((R.card : ℝ) / b) / 2
    · simp only [h, ite_true, mul_one]
      linarith [hcap σ]
    · simp only [h, ite_false, mul_zero, zero_add]
      apply hgood σ
      have hc : (t : ℝ) ≤ stratifiedResetCount R σ := by linarith
      exact_mod_cast hc)
  rw [stratifiedAverage_add, stratifiedAverage_mul, stratifiedAverage_const hb] at hp
  exact hp.trans (add_le_add
    (mul_le_mul_of_nonneg_left (stratified_reset_lower_tail hb R hR) hC) le_rfl)

/-- For actual native dyadic systems, a single useful public threshold gives
the averaged NO tail. Positive masks need no outgoing-volume promise. -/
theorem stratifiedDyadicSystems_average_no {k b n : ℕ} {J : Window} {K : ℝ} {W e a : ℕ}
    (hb : 0 < b) (S : StratifiedMask k b → Finset ℕ)
    (D : ∀ σ, EligibleDyadicSystem n b J (S σ) K W e a)
    (x : M2Word n) (R : Finset (StratifiedSite k b)) (hR : 0 < R.card)
    (hcount : ∀ σ, stratifiedResetCount R σ = localResetCount x J (S σ))
    (j : ℕ) (hj : ∀ σ, j < eligibleThresholdDepth (eligibleSize J (S σ)))
    (ht : ((2 ^ j : ℕ) : ℝ) ≤ ((R.card : ℝ) / b) / 2) :
    stratifiedAverage (fun σ => (D σ).preparation.prob x none) ≤
      4 / ((R.card : ℝ) / b) + eligibleTargetError e a (2 ^ j) := by
  apply stratifiedPreparation_average_no hb R hR (fun σ => (D σ).preparation) x
    (2 ^ j) _ (by unfold eligibleTargetError; positivity) ht
  intro σ hr
  apply (D σ).positive_failure j (hj σ) x
  simpa only [hcount σ] using hr

end MonoidProduct.M2
