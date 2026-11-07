import MonoidProduct.Dyck.M2.EligibleSampling
import MonoidProduct.Stock.ColoredPreparationTools

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Explicit correctness of capped verified eligible enumeration

An early no-return event may be an error. This module bounds the probability
of collecting fewer than the smaller of the true count and the round cap.
It does not confuse a failed search with a certificate of absence.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

/-- Indicator of an enumeration output containing fewer than the target count. -/
def enumerationDefect {k : ℕ} (t : ℕ) (o : Finset (Fin k) × Bool) : ℝ :=
  if o.1.card < t then 1 else 0

/-- At most one fixed search error per round, with no charge for legitimate
exhaustion after all remaining marks have been found. -/
theorem collect_defect_le {k : ℕ} (hk : 0 < k) (rounds : ℕ)
    (E : Finset (Fin k)) (x : Fin k → Fin 3) (hE : MarkedEnumeration.ValidSet x E) :
    prepExpectation (MarkedEnumeration.collect hk rounds E) x
      (enumerationDefect (min (twoCount x) (E.card + rounds))) ≤ (rounds : ℝ) / 6561 := by
  induction rounds generalizing E with
  | zero =>
    rw [MarkedEnumeration.collect, prepExpectation_pure]
    simp [enumerationDefect]
  | succ r ih =>
    rw [MarkedEnumeration.collect, prepExpectation_bind, Fintype.sum_option]
    let t := min (twoCount x) (E.card + (r + 1))
    have hnone : (MarkedEnumeration.step hk E).prob x none *
        prepExpectation (Preparation.pure (E, true)) x (enumerationDefect t) ≤ 1 / 6561 := by
      have he : prepExpectation (Preparation.pure (E, true)) x (enumerationDefect t) =
          if E.card < t then 1 else 0 := by
        rw [prepExpectation_pure]
        rfl
      rw [he]
      by_cases hc : E.card < t
      · rw [if_pos hc, mul_one]
        have hs : E.card < twoCount x := lt_of_lt_of_le hc (min_le_left _ _)
        have hr := MarkedEnumeration.remaining_add_card hE
        have h := MarkedEnumeration.step_failure_le hk E x 0 (by omega) (Nat.zero_le _)
        norm_num at h
        exact h
      · simp [hc]
    have htail : (∑ i, (MarkedEnumeration.step hk E).prob x (some i) *
        prepExpectation (MarkedEnumeration.collect hk r (insert i E)) x
          (enumerationDefect t)) ≤ (r : ℝ) / 6561 := by
      calc
        _ ≤ ∑ i, (MarkedEnumeration.step hk E).prob x (some i) * ((r : ℝ) / 6561) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hp : (MarkedEnumeration.step hk E).prob x (some i) = 0
          · simp [hp]
          · obtain ⟨ha, hnew⟩ := MarkedEnumeration.step_verified hk E x i hp
            have hc : (insert i E).card = E.card + 1 := Finset.card_insert_of_notMem hnew
            have h := ih (insert i E) (MarkedEnumeration.validSet_insert hE ha)
            have ht : min (twoCount x) ((insert i E).card + r) = t := by
              dsimp [t]; rw [hc]; congr 1 <;> omega
            rw [ht] at h
            exact mul_le_mul_of_nonneg_left h ((MarkedEnumeration.step hk E).prob_nonneg x _)
        _ ≤ (r : ℝ) / 6561 := by
          rw [← Finset.sum_mul]
          have hs := (MarkedEnumeration.step hk E).sum_prob x
          rw [Fintype.sum_option] at hs
          have hn := (MarkedEnumeration.step hk E).prob_nonneg x none
          have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
          nlinarith
    dsimp only [t] at hnone htail
    push_cast
    linarith

/-- The physically simulated eligible enumeration has at most `M/6561`
probability of missing its genuine completion target. -/
theorem eligibleCollect_defect_le {n k : ℕ} (hk : 0 < k) (e : Fin k → Fin n)
    (M : ℕ) (x : Fin n → LazyLetter) :
    prepExpectation (eligibleCollect hk e M) x
      (enumerationDefect (min (activeListCount e x) M)) ≤ (M : ℝ) / 6561 := by
  have h := collect_defect_le hk M ∅ (activeWord e x) (by simp [MarkedEnumeration.ValidSet])
  unfold prepExpectation
  simp_rw [eligibleCollect_prob]
  simpa only [prepExpectation, activeListCount, Finset.card_empty, zero_add] using h

end MonoidProduct.M2
