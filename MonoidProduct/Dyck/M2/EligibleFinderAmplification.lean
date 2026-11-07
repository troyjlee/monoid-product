import MonoidProduct.Dyck.M2.PhysicalSuccessor
import MonoidProduct.Stock.ColoredPreparationTools

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Error amplification by retaining the earliest authenticated return -/
namespace MonoidProduct.M2
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion
open scoped BigOperators

/-- Keep the earlier of two returned coordinates, with no return acting as a right sentinel. -/
def earlierReturn {n : ℕ} : Option (Fin n) → Option (Fin n) → Option (Fin n)
  | none, b => b
  | a, none => a
  | some i, some j => some (min i j)

/-- The retained coordinate was returned by one of the two actual trials. -/
theorem earlierReturn_source {n : ℕ} (a b : Option (Fin n)) :
    earlierReturn a b = a ∨ earlierReturn a b = b := by
  cases a <;> cases b <;> simp only [earlierReturn]
  · exact Or.inl True.intro
  · exact Or.inr True.intro
  · exact Or.inl True.intro
  · exact (le_total _ _).elim (fun h => Or.inl (by rw [min_eq_left h]))
      (fun h => Or.inr (by rw [min_eq_right h]))

/-- Independent repetitions retain all histories and return their earliest authenticated candidate. -/
def minimumRepeat {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {n : ℕ} (P : Preparation I S (Option (Fin n))) : ℕ → Preparation I S (Option (Fin n))
  | 0 => Preparation.pure none
  | t + 1 => P.bind fun a => (minimumRepeat P t).relabel (earlierReturn a)

/-- Every returned candidate of the amplified routine was returned by an actual original trial. -/
theorem minimumRepeat_verified {I S : Type} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] {n : ℕ} (P : Preparation I S (Option (Fin n)))
    (t : ℕ) (x : I → S) (i : Fin n)
    (hi : 0 < (minimumRepeat P t).prob x (some i)) : 0 < P.prob x (some i) := by
  induction t with
  | zero => simp [minimumRepeat, pure_prob] at hi
  | succ t ih =>
      obtain ⟨a, ha, hb⟩ := bind_support P _ x (some i) hi
      obtain ⟨b, hb, he⟩ := relabel_support (minimumRepeat P t) _ x (some i) hb
      rcases earlierReturn_source a b with h | h
      · rw [h] at he
        simpa only [he] using ha
      · rw [h] at he
        exact ih (by simpa only [he] using hb)

/-- Repetition costs exactly the sum of the costs of its independent copies. -/
theorem minimumRepeat_cost {I S : Type} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] {n : ℕ} (P : Preparation I S (Option (Fin n)))
    (t : ℕ) (x : I → S) : (minimumRepeat P t).cost x = t * P.cost x := by
  induction t with
  | zero => simp [minimumRepeat, Preparation.pure]
  | succ t ih =>
      simp only [minimumRepeat, bind_cost, relabel, ih, ← Finset.sum_mul, P.sum_prob, one_mul]
      push_cast
      ring

/-- Finite expected failure indicator is exactly one minus the target probability. -/
theorem prepExpectation_failure {I S O : Type} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    (P : Preparation I S O) (x : I → S) (q : O) :
    prepExpectation P x (fun o => if o = q then 0 else 1) = 1 - P.prob x q := by
  have he : prepExpectation P x (fun o => if o = q then 0 else 1) =
      (∑ o, P.prob x o) - ∑ o, if o = q then P.prob x o else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro o _
    by_cases h : o = q <;> simp [h]
  simpa only [P.sum_prob, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using he

/-- No earlier authenticated candidate can invalidate an occurrence of the true minimum. -/
theorem earlierReturn_failure {n : ℕ} (j : Fin n) (a b : Option (Fin n))
    (ha : ∀ i, a = some i → j ≤ i) (hb : ∀ i, b = some i → j ≤ i) :
    (if earlierReturn a b = some j then (0 : ℝ) else 1) =
      (if a = some j then (0 : ℝ) else 1) * (if b = some j then (0 : ℝ) else 1) := by
  cases a with
  | none => by_cases h : b = some j <;> simp [earlierReturn, h]
  | some i =>
      cases b with
      | none => simp [earlierReturn]
      | some k =>
          have hi := ha i rfl
          have hk := hb k rfl
          have he : min i k = j ↔ i = j ∨ k = j := by
            constructor
            · intro h
              rcases le_total i k with hik | hki
              · exact Or.inl (by simpa only [min_eq_left hik] using h)
              · exact Or.inr (by simpa only [min_eq_right hki] using h)
            · rintro (rfl | rfl) <;> simp [min_eq_left, min_eq_right, hi, hk]
          by_cases hij : i = j <;> by_cases hkj : k = j <;> simp [earlierReturn, he, hij, hkj, hi, hk]

/-- Independent earliest-return repetition raises the true-minimum failure probability to a power. -/
theorem minimumRepeat_failure {I S : Type} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] {n : ℕ} (P : Preparation I S (Option (Fin n)))
    (t : ℕ) (x : I → S) (j : Fin n)
    (hmin : ∀ i, 0 < P.prob x (some i) → j ≤ i) :
    1 - (minimumRepeat P t).prob x (some j) = (1 - P.prob x (some j)) ^ t := by
  induction t with
  | zero => simp [minimumRepeat, pure_prob]
  | succ t ih =>
      let Q := minimumRepeat P t
      let bad : Option (Fin n) → ℝ := fun o => if o = some j then 0 else 1
      have he (a : Option (Fin n)) (ha : 0 < P.prob x a) :
          prepExpectation Q x (bad ∘ earlierReturn a) =
            bad a * (1 - Q.prob x (some j)) := by
        rw [← prepExpectation_failure Q x (some j)]
        unfold prepExpectation
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : Q.prob x b = 0
        · simp [hb]
        · have hb' : 0 < Q.prob x b := lt_of_le_of_ne (Q.prob_nonneg x b) (Ne.symm hb)
          have hf := earlierReturn_failure j a b
            (fun i hi => hmin i (by simpa only [← hi] using ha))
            (fun i hi => hmin i (minimumRepeat_verified P t x i (by simpa only [← hi] using hb')))
          change Q.prob x b * bad (earlierReturn a b) = _
          change bad (earlierReturn a b) = bad a * bad b at hf
          rw [hf]
          ring
      calc
        1 - (minimumRepeat P (t + 1)).prob x (some j) =
            prepExpectation (P.bind fun a => Q.relabel (earlierReturn a)) x bad :=
          (prepExpectation_failure _ x (some j)).symm
        _ = ∑ a, P.prob x a * prepExpectation Q x (bad ∘ earlierReturn a) := by
          rw [prepExpectation_bind]
          simp_rw [prepExpectation_relabel]
        _ = ∑ a, P.prob x a * (bad a * (1 - Q.prob x (some j))) := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : P.prob x a = 0
          · simp [ha]
          · rw [he a (lt_of_le_of_ne (P.prob_nonneg x a) (Ne.symm ha))]
        _ = prepExpectation P x bad * (1 - Q.prob x (some j)) := by
          unfold prepExpectation
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          ring
        _ = (1 - P.prob x (some j)) ^ (t + 1) := by
          rw [prepExpectation_failure, ih, pow_succ]
          ring

/-- Any nonnegative charge on returned pairs is at most the sum of the charges of all copies. -/
theorem minimumRepeat_reward {I S : Type} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] {n : ℕ} (P : Preparation I S (Option (Fin n)))
    (t : ℕ) (x : I → S) (f : Option (Fin n) → ℝ) (hf : ∀ o, 0 ≤ f o) (hn : f none = 0) :
    prepExpectation (minimumRepeat P t) x f ≤ t * prepExpectation P x f := by
  induction t with
  | zero => simp [minimumRepeat, prepExpectation_pure, hn]
  | succ t ih =>
      rw [minimumRepeat, prepExpectation_bind]
      have hh (a : Option (Fin n)) :
          prepExpectation ((minimumRepeat P t).relabel (earlierReturn a)) x f ≤
            f a + prepExpectation (minimumRepeat P t) x f := by
        rw [prepExpectation_relabel]
        calc
          _ ≤ ∑ b, (minimumRepeat P t).prob x b * (f a + f b) := by
            apply Finset.sum_le_sum
            intro b _
            apply mul_le_mul_of_nonneg_left _ ((minimumRepeat P t).prob_nonneg x b)
            rcases earlierReturn_source a b with h | h
            · simpa only [Function.comp_apply, h] using le_add_of_nonneg_right (hf b)
            · simpa only [Function.comp_apply, h] using le_add_of_nonneg_left (hf a)
          _ = _ := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
              (minimumRepeat P t).sum_prob, one_mul, prepExpectation]
      calc
        _ ≤ ∑ a, P.prob x a * (f a + prepExpectation (minimumRepeat P t) x f) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hh a) (P.prob_nonneg x a)
        _ = prepExpectation P x f + prepExpectation (minimumRepeat P t) x f := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_prob,
            one_mul, prepExpectation]
        _ ≤ (t + 1 : ℕ) * prepExpectation P x f := by
          push_cast
          linarith

end MonoidProduct.M2
