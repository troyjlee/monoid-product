import MonoidProduct.Infix.SeparatorBudget
import MonoidProduct.Infix.SeparatorPreparation
import MonoidProduct.Infix.SeparatorRanks
import MonoidProduct.Infix.ConcreteSeparator

/-!
# Constant valid and balanced-output mass of the concrete separator

Finite outcome-event bookkeeping combines verified uniform pivots, the exact
successor guarantee, and the enumeration stopping bound. All probabilities
refer to concrete retained-history preparations.
-/

namespace MonoidProduct.Infix.ConcreteSeparatorProgress

open QuantumQueryComplexity CappedQueryStopped CappedQueryStopped.Preparation
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-- Probability of a specified classical outcome event. -/
noncomputable def eventMass {I S O : Type} [Fintype I] [DecidableEq S] [Fintype O]
    [DecidableEq O] (P : Preparation I S O) (x : I → S) (A : O → Prop) [DecidablePred A] : ℝ :=
  ∑ o, if A o then P.prob x o else 0

/-- Outcome-event mass is nonnegative. -/
theorem eventMass_nonneg {I S O : Type} [Fintype I] [DecidableEq I] [Fintype S]
    [DecidableEq S] [Fintype O] [DecidableEq O] (P : Preparation I S O) (x : I → S)
    (A : O → Prop) [DecidablePred A] : 0 ≤ eventMass P x A := by
  apply Finset.sum_nonneg
  intro o _
  split_ifs
  · exact P.prob_nonneg x o
  · exact le_rfl

/-- A single outcome belonging to an event contributes no more than the whole event. -/
theorem prob_le_eventMass {I S O : Type} [Fintype I] [DecidableEq I] [Fintype S]
    [DecidableEq S] [Fintype O] [DecidableEq O] (P : Preparation I S O) (x : I → S)
    (A : O → Prop) [DecidablePred A] (o : O) (ho : A o) : P.prob x o ≤ eventMass P x A := by
  unfold eventMass
  simpa only [ite_eq_left ho] using Finset.single_le_sum
    (f := fun r => if A r then P.prob x r else 0)
    (fun r _ => by
      split_ifs
      · exact P.prob_nonneg x r
      · exact le_rfl) (Finset.mem_univ o)

/-- Exact law of total event probability for adaptive prepared continuations. -/
theorem eventMass_bind {I S O R : Type} [Fintype I] [DecidableEq I] [Fintype S]
    [DecidableEq S] [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R]
    (P : Preparation I S O) (Q : O → Preparation I S R) (x : I → S)
    (A : R → Prop) [DecidablePred A] :
    eventMass (P.bind Q) x A = ∑ o, P.prob x o * eventMass (Q o) x A := by
  unfold eventMass
  simp_rw [bind_prob]
  have he (r : R) : (if A r then ∑ o, P.prob x o * (Q o).prob x r else 0) =
      ∑ o, P.prob x o * (if A r then (Q o).prob x r else 0) := by
    by_cases h : A r <;> simp [h]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

/-- Deterministic preparations give a zero-one event law. -/
theorem eventMass_pure {I S O : Type} [Fintype I] [DecidableEq I] [Fintype S]
    [DecidableEq S] [Fintype O] [DecidableEq O] (o : O) (x : I → S)
    (A : O → Prop) [DecidablePred A] :
    eventMass (Preparation.pure o) x A = if A o then 1 else 0 := by
  unfold eventMass
  simp_rw [pure_prob]
  rw [Finset.sum_eq_single o]
  · simp
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

/-- The progress event requires both exact validity and actual count reduction
(or a terminal certificate). -/
def Good {n : ℕ} (x : Word n) (p : SeparatorLabel n) : Prop :=
  p.Valid 128 x ∧ ProgressLabel x p

instance {n : ℕ} (x : Word n) : DecidablePred (Good x) := by
  intro p
  unfold Good
  infer_instance

/-- Every good output is a valid output. -/
theorem goodMass_le_valid {n : ℕ}
    (P : Preparation (Fin n) (Fin 3) (SeparatorLabel n)) (x : Word n) :
    eventMass P x (Good x) ≤ validMass 128 P x := by
  apply Finset.sum_le_sum
  intro p _
  by_cases hg : Good x p
  · simp only [ite_eq_left hg, ite_eq_left hg.1]
    exact le_rfl
  · simp only [ite_eq_right hg]
    split_ifs
    · exact P.prob_nonneg x p
    · exact le_rfl

/-- Uniform verified pivots and a reliable continuation on the central half give
at least one-third good-output probability. The continuation is otherwise arbitrary. -/
theorem pivot_good_mass {n : ℕ} (hn : 0 < n) (x : Word n) (hm : 128 ≤ twoCount x)
    (Q : Fin n → Preparation (Fin n) (Fin 3) (SeparatorLabel n))
    (hgood : ∀ r ∈ SeparatorRanks.centralMarks x,
      1 - (1 / 6561 : ℝ) ≤ eventMass (Q r) x (Good x)) :
    (1 / 3 : ℝ) ≤ eventMass ((MarkedEnumeration.step hn ∅).bind
      (fun o => match o with | none => Preparation.pure .FAIL | some r => Q r)) x (Good x) := by
  let P := MarkedEnumeration.step hn ∅
  have hrem : MarkedEnumeration.remaining x ∅ = twoCount x := by
    have h := MarkedEnumeration.remaining_add_card (x := x) (E := ∅)
      (by simp [MarkedEnumeration.ValidSet])
    simpa using h
  have hnone : P.prob x none ≤ 1 / 6561 := by
    have h := MarkedEnumeration.step_failure_le hn ∅ x 0 (by rw [hrem]; omega) (Nat.zero_le _)
    simpa only [Nat.cast_zero, zero_add, one_pow, mul_one] using h
  have hcentral := SeparatorRanks.central_mass_le x (fun r => P.prob x (some r))
    (P.prob x none) (by omega) (P.prob_le_one x none) (by
      intro r hr
      have h := MarkedEnumeration.step_uniform hn ∅ x r hr (by simp)
      simpa only [hrem] using h)
  have hfail : eventMass (Preparation.pure (SeparatorLabel.FAIL : SeparatorLabel n))
      x (Good x) = 0 := by
    rw [eventMass_pure]
    simp [Good, SeparatorLabel.Valid]
  rw [eventMass_bind, Fintype.sum_option, hfail, mul_zero, zero_add]
  have hs : (1 - (1 / 6561 : ℝ)) *
      (∑ r ∈ SeparatorRanks.centralMarks x, P.prob x (some r)) ≤
      ∑ r, P.prob x (some r) * eventMass (Q r) x (Good x) := by
    calc
      _ = ∑ r ∈ SeparatorRanks.centralMarks x, P.prob x (some r) * (1 - (1 / 6561 : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ ≤ ∑ r ∈ SeparatorRanks.centralMarks x, P.prob x (some r) * eventMass (Q r) x (Good x) :=
        Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hgood r hr) (P.prob_nonneg x _)
      _ ≤ ∑ r, P.prob x (some r) * eventMass (Q r) x (Good x) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun r _ _ => mul_nonneg (P.prob_nonneg x _) (eventMass_nonneg _ _ _))
  dsimp only [P] at *
  nlinarith

/-- Passing the 128-mark enumeration preserves a quarter of unconditional good
mass, whenever the high branch has at least one-third good mass. -/
theorem enumeration_good_mass {n : ℕ} (hn : 0 < n) (x : Word n)
    (hm : 128 ≤ twoCount x)
    (L H : Preparation (Fin n) (Fin 3) (SeparatorLabel n))
    (hH : (1 / 3 : ℝ) ≤ eventMass H x (Good x)) :
    (1 / 4 : ℝ) ≤ eventMass ((MarkedEnumeration.collect hn 128 ∅).bind
      (fun o => if o.2 then L else H)) x (Good x) := by
  let E := MarkedEnumeration.collect hn 128 ∅
  have he : MarkedEnumeration.failureProbability hn 128 ∅ x ≤ 128 / 6561 := by
    have h := MarkedEnumeration.collect_failure_le hn 128 ∅ x
      (by simp [MarkedEnumeration.ValidSet]) 0 (by simpa using hm)
    norm_num at h ⊢
    exact h
  have hnorm := E.sum_prob x
  rw [Fintype.sum_prod_type] at hnorm
  simp only [Fintype.sum_bool] at hnorm
  rw [Finset.sum_add_distrib] at hnorm
  have hlow0 := eventMass_nonneg L x (Good x)
  rw [eventMass_bind, Fintype.sum_prod_type]
  have hsum : (∑ F, E.prob x (F, false) * (1 / 3 : ℝ)) ≤
      ∑ F, ∑ b : Bool, E.prob x (F, b) *
        eventMass (if b then L else H) x (Good x) := by
    apply Finset.sum_le_sum
    intro F _
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    have ha := mul_le_mul_of_nonneg_left hH (E.prob_nonneg x (F, false))
    have hb := mul_nonneg (E.prob_nonneg x (F, true)) hlow0
    linarith
  rw [← Finset.sum_mul] at hsum
  change (∑ F, E.prob x (F, true)) ≤ _ at he
  dsimp only [E] at *
  linarith

/-- The actual high branch has at least one-third valid balanced-or-terminal mass. -/
theorem high_progress {n : ℕ} (hn : 0 < n) (x : Word n) (hm : 128 ≤ twoCount x) :
    (1 / 3 : ℝ) ≤ eventMass (ConcreteSeparator.high hn) x (Good x) := by
  unfold ConcreteSeparator.high
  apply pivot_good_mass hn x hm
  intro r hr
  obtain ⟨p, hv, hg, hp⟩ := ConcreteSeparator.centralPivot_good x hm r hr
  exact hp.trans (prob_le_eventMass (ConcreteSeparator.afterPivot r) x (Good x) p ⟨hv, hg⟩)

/-- The complete concrete separator has unconditional valid progress probability
at least one-quarter on every high-count input, including the threshold itself. -/
theorem procedure_progress {n : ℕ} (hn : 0 < n) (x : Word n)
    (hm : 128 ≤ twoCount x) :
    (1 / 4 : ℝ) ≤ ∑ p, if p.Valid 128 x ∧ ProgressLabel x p then
      (ConcreteSeparator.procedure hn).prob x p else 0 := by
  change (1 / 4 : ℝ) ≤ eventMass (ConcreteSeparator.procedure hn) x (Good x)
  unfold ConcreteSeparator.procedure
  exact enumeration_good_mass hn x hm _ _ (high_progress hn x hm)

/-- Uniform exact-validity success probability for the actual separator. -/
theorem procedure_success {n : ℕ} (hn : 0 < n) (x : Word n) :
    (1 / 4 : ℝ) ≤ validMass 128 (ConcreteSeparator.procedure hn) x := by
  by_cases hm : 128 ≤ twoCount x
  · exact (procedure_progress hn x hm).trans (goodMass_le_valid _ x)
  · have hs := ConcreteSeparator.procedure_small_success hn x (by omega)
    linarith

end MonoidProduct.Infix.ConcreteSeparatorProgress
