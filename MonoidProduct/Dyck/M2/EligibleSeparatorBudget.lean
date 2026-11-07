import MonoidProduct.Dyck.M2.EligibleVerifierCharge

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Complete inputwise preparation and validity budget

The verifier charge includes every output before exact purification. In
particular, erroneous pair/split spans and false ZERO labels are charged.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

/-- Split the exact validity load into physical spans and the rare ZERO load. -/
theorem eligibleValidityCost_decompose {n k : ℕ} (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) (p : EligibleLabel n) :
    eligibleValidityCost e x p = 64 * eligiblePairScale p +
      if p = .zero then 57990461440 * Real.sqrt ((k : ℝ) + activeListVolume e x) else 0 := by
  cases p <;> simp [eligibleValidityCost, eligiblePairScale]

/-- Exact decomposition of the original-distribution weighted validity load. -/
theorem eligibleValidity_expectation {n k : ℕ} (e : Fin k → Fin n)
    (P : Preparation (Fin n) LazyLetter (EligibleLabel n)) (x : Fin n → LazyLetter) :
    (∑ p, P.prob x p * eligibleValidityCost e x p) =
      64 * prepExpectation P x eligiblePairScale +
        P.prob x .zero * (57990461440 * Real.sqrt ((k : ℝ) + activeListVolume e x)) := by
  simp_rw [eligibleValidityCost_decompose, mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [prepExpectation, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  · simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- All original-distribution validity loads obey the exact inputwise scale. -/
theorem eligibleSeparator_validity_budget {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) :
    (∑ p, (eligibleSeparator hk e).prob x p * eligibleValidityCost e x p) ≤
      1000000000000 * Real.sqrt (((k : ℝ) + activeListVolume e x) /
        ((activeListCount e x : ℝ) + 1)) := by
  let R := Real.sqrt (((k : ℝ) + activeListVolume e x) / ((activeListCount e x : ℝ) + 1))
  let D := Real.sqrt ((k : ℝ) + activeListVolume e x)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hp := eligibleSeparator_pairScale hk e x
  have hz := eligibleSeparator_zero_mass hk e x
  have he := eligibleScale_mul_root e x
  change R * Real.sqrt ((activeListCount e x : ℝ) + 1) = D at he
  have hm := mul_le_mul_of_nonneg_left (eligibleLowMass_root hk e x) hR
  have hw : eligibleLowMass hk e x * D ≤ 16 * R := by
    calc
      _ = R * (eligibleLowMass hk e x * Real.sqrt ((activeListCount e x : ℝ) + 1)) := by
        rw [← he]; ring
      _ ≤ R * 16 := hm
      _ = _ := by ring
  have hzero := mul_le_mul_of_nonneg_right hz hD
  rw [eligibleValidity_expectation]
  change _ ≤ 1000000000000 * R
  change _ ≤ 41000 * R at hp
  nlinarith

/-- Full operational budget consumed by geometric validity purification.
This is proved for the concrete capped physical-query preparation. -/
theorem eligibleSeparator_budget {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (x : Fin n → LazyLetter) :
    2 * (eligibleSeparator hk e).cost x +
      ∑ p, (eligibleSeparator hk e).prob x p * eligibleValidityCost e x p ≤
        2000000000000 * Real.sqrt (((k : ℝ) + activeListVolume e x) /
          ((activeListCount e x : ℝ) + 1)) := by
  have hc := eligibleSeparator_cost hk e x
  have hv := eligibleSeparator_validity_budget hk e x
  have hr := Real.sqrt_nonneg (((k : ℝ) + activeListVolume e x) / ((activeListCount e x : ℝ) + 1))
  linarith

end MonoidProduct.M2
