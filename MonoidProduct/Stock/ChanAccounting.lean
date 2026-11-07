import QuantumQueryComplexity.Scan.Record
import MonoidProduct.Infix.CappedQueryRestriction

/-!
# Finite probability accounting for randomized recursive optimization

The strict-record bound is imported from the proved permutation-counting lemma.
This file derives weighted expected-call costs, finite union bounds, and a global
Markov cap. It does not assert the existence of a recursive quantum optimizer:
the family of concrete preparations, its correctness, and its conditional cost
bounds remain explicit inputs to the preparation theorem.
-/

namespace MonoidProduct.Stock.Chan

open QuantumQueryComplexity
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {Ω : Type} [Fintype Ω]

/-- Probability mass of a finite event, for an explicitly supplied distribution. -/
noncomputable def eventMass (p : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  by classical exact ∑ ω, if E ω then p ω else 0

/-- Expected cost of a finite random experiment. -/
def expectedCost (p c : Ω → ℝ) : ℝ := ∑ ω, p ω * c ω

/-- An event has nonnegative mass when all point weights are nonnegative. -/
theorem eventMass_nonneg (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (E : Ω → Prop) :
    0 ≤ eventMass p E := by
  classical
  exact Finset.sum_nonneg fun ω _ => by
    split_ifs
    · exact hp ω
    · exact le_rfl

/-- Event inclusion can only increase probability mass. -/
theorem eventMass_mono (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) : eventMass p E ≤ eventMass p F := by
  classical
  apply Finset.sum_le_sum
  intro ω _
  by_cases he : E ω
  · simp [he, h ω he]
  · simp only [he, ite_false]
    split_ifs
    · exact hp ω
    · exact le_rfl

/-- The finite two-event union bound does not need independence. -/
theorem eventMass_or_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (E F : Ω → Prop) :
    eventMass p (fun ω => E ω ∨ F ω) ≤ eventMass p E + eventMass p F := by
  classical
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  by_cases he : E ω <;> by_cases hf : F ω <;> simp [he, hf, hp ω]

/-- Finite union bound for adaptively arising error events. The events need not
be independent, so first-error events can be used without conditioning on a
future successful run. -/
theorem eventMass_exists_le {J : Type} [Fintype J] (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (E : J → Ω → Prop) :
    eventMass p (fun ω => ∃ j, E j ω) ≤ ∑ j, eventMass p (E j) := by
  classical
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  by_cases he : ∃ j, E j ω
  · obtain ⟨j, hj⟩ := he
    rw [ite_eq_left ⟨j, hj⟩]
    exact (by simp [hj] : p ω = if E j ω then p ω else 0).trans_le
      (Finset.single_le_sum (f := fun k => if E k ω then p ω else 0) (fun k _ => by split_ifs <;> simp [hp ω])
        (Finset.mem_univ j))
  · simp only [ite_eq_right he]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hp ω]

/-- Markov's inequality for a finite nonnegative cost, at a positive global cap.
The event uses strict exceedance, so a run costing exactly the cap is retained. -/
theorem eventMass_cost_exceeds_le (p c : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hc : ∀ ω, 0 ≤ c ω) {B : ℝ} (hB : 0 < B) :
    eventMass p (fun ω => B < c ω) ≤ expectedCost p c / B := by
  classical
  apply (le_div_iff₀ hB).2
  unfold eventMass expectedCost
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ω _
  by_cases h : B < c ω
  · simp only [ite_eq_left h]
    exact mul_le_mul_of_nonneg_left h.le (hp ω)
  · simp only [ite_eq_right h, zero_mul]
    exact mul_nonneg (hp ω) (hc ω)

/-- Adding an honest global cap increases the failure mass by at most expected
cost divided by the cap; previous failure and expensive-run events may overlap. -/
theorem capped_error_le (p c : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hc : ∀ ω, 0 ≤ c ω) (bad : Ω → Prop) {B ε C : ℝ} (hB : 0 < B)
    (he : eventMass p bad ≤ ε) (hcost : expectedCost p c ≤ C) :
    eventMass p (fun ω => bad ω ∨ B < c ω) ≤ ε + C / B := by
  calc
    _ ≤ eventMass p bad + eventMass p (fun ω => B < c ω) := eventMass_or_le p hp _ _
    _ ≤ ε + C / B := add_le_add he
      ((eventMass_cost_exceeds_le p c hp hc hB).trans
        (div_le_div_of_nonneg_right hcost hB.le))

/-- A constant-error cap allocation: uncapped error at most `1/12`
and expected cost at most `C` give error at most `1/6` at global cap `12*C`. -/
theorem capped_error_one_sixth (p c : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hc : ∀ ω, 0 ≤ c ω) (bad : Ω → Prop) {C : ℝ} (hC : 0 < C)
    (he : eventMass p bad ≤ 1 / 12) (hcost : expectedCost p c ≤ C) :
    eventMass p (fun ω => bad ω ∨ 12 * C < c ω) ≤ 1 / 6 := by
  have h := capped_error_le p c hp hc bad (by positivity : 0 < 12 * C) he hcost
  have hdiv : C / (12 * C) = (1 / 12 : ℝ) := by field_simp
  rw [hdiv] at h
  norm_num at h ⊢
  exact h

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [LinearOrder A]

/-- Uniform distribution on all orders of the child problems. -/
noncomputable def orderWeight (_ : Order ι) : ℝ := (Fintype.card (Order ι) : ℝ)⁻¹

/-- There is always at least one scan order, including for the empty type. -/
theorem orderCard_pos : 0 < Fintype.card (Order ι) := by
  let : Nonempty (Order ι) := ⟨Fintype.equivFin ι⟩
  exact Fintype.card_pos

/-- Every uniformly sampled order has nonnegative probability. -/
theorem orderWeight_nonneg (e : Order ι) : 0 ≤ orderWeight e := by
  unfold orderWeight
  positivity

/-- The uniform random order has total mass one. -/
theorem sum_orderWeight : (∑ e : Order ι, orderWeight e) = 1 := by
  have hn : (Fintype.card (Order ι) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (orderCard_pos (ι := ι)))
  simp [orderWeight, hn]

/-- Strict records, not non-strict records, occur with probability at most
`1/(t+1)`. Equal child optima therefore do not trigger extra recursive calls. -/
theorem recordProbability_le (value : ι → A) (t : Fin (Fintype.card ι)) :
    eventMass orderWeight (fun e : Order ι => isRecord e value (e.symm t) = true)
      ≤ 1 / ((t : ℕ) + 1 : ℝ) := by
  classical
  have hn : (0 : ℝ) < Fintype.card (Order ι) := by
    exact_mod_cast (orderCard_pos (ι := ι))
  have ht : (0 : ℝ) < ((t : ℕ) + 1 : ℝ) := by positivity
  have hcount : (((t : ℕ) : ℝ) + 1) *
      ((Finset.univ.filter fun e : Order ι =>
        isRecord e value (e.symm t) = true).card : ℝ)
      ≤ (Fintype.card (Order ι) : ℝ) := by
    exact_mod_cast card_record_mul_le value t
  have heq : eventMass orderWeight
      (fun e : Order ι => isRecord e value (e.symm t) = true) =
      ∑ e : Order ι, if isRecord e value (e.symm t) = true then
        (Fintype.card (Order ι) : ℝ)⁻¹ else 0 := by
    unfold eventMass orderWeight
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : isRecord e value (e.symm t) = true <;> simp [h]
  rw [heq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [← div_eq_mul_inv, div_le_div_iff₀ hn ht]
  simpa only [one_mul, mul_one, mul_comm] using hcount

/-- Nonnegative per-position recursive charges paid only at strict records. -/
noncomputable def recordCharge (value : ι → A)
    (charge : Fin (Fintype.card ι) → ℝ) (e : Order ι) : ℝ :=
  ∑ t, if isRecord e value (e.symm t) then charge t else 0

/-- Weighted strict-record charging: expected recursive work is bounded by
`sum_t charge(t)/(t+1)`. This follows from actual uniform-order probabilities. -/
theorem expected_recordCharge_le (value : ι → A)
    (charge : Fin (Fintype.card ι) → ℝ) (hc : ∀ t, 0 ≤ charge t) :
    expectedCost orderWeight (recordCharge value charge)
      ≤ ∑ t, charge t / ((t : ℕ) + 1 : ℝ) := by
  classical
  unfold expectedCost recordCharge
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro t _
  have h := mul_le_mul_of_nonneg_right (recordProbability_le value t) (hc t)
  calc
    (∑ e : Order ι, orderWeight e *
        (if isRecord e value (e.symm t) then charge t else 0))
      = eventMass orderWeight
          (fun e : Order ι => isRecord e value (e.symm t) = true) * charge t := by
        unfold eventMass
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro e _
        cases h : isRecord e value (e.symm t) <;> simp [h]
    _ ≤ charge t / ((t : ℕ) + 1 : ℝ) := by simpa [div_eq_mul_inv, mul_comm] using h

/-- Expected number of recursive calls is at most the finite harmonic sum. -/
theorem expected_recordCalls_le (value : ι → A) :
    expectedCost orderWeight (recordCharge value (fun _ => 1))
      ≤ ∑ t : Fin (Fintype.card ι), 1 / ((t : ℕ) + 1 : ℝ) :=
  expected_recordCharge_le value (fun _ => 1) (fun _ => zero_le_one)

end MonoidProduct.Stock.Chan
