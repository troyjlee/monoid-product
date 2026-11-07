import MonoidProduct.Stock.ChanPreparation

/-!
# First-error coupling for honestly capped adaptive preparations

A normalized ideal transition law can be compared to concrete prepared quantum
calls. The comparison is weighted by visits in the ideal process, never by the
possibly much larger erroneous execution. A separate Markov argument accounts
for the shared physical-query budget.
-/

namespace MonoidProduct.Stock.Chan

open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {I S C O : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype C] [DecidableEq C] [Fintype O] [DecidableEq O]

/-- The ideal transition law of a finite adaptive optimizer. Random permutation
steps keep their true distribution; error-free extrema and threshold calls can
be point masses at their uniquely specified exact answers. -/
structure Reference (I S C : Type) [Fintype C] where
  /-- Conditional law of the next ideal control state. -/
  kernel : (I → S) → C → C → ℝ
  /-- Every transition weight is nonnegative. -/
  nonneg : ∀ x c c', 0 ≤ kernel x c c'
  /-- The next ideal state has total probability one. -/
  total : ∀ x c, ∑ c', kernel x c c' = 1

namespace Reference

/-- The one-step loss under any payoff in `[0,1]`. For an ideal deterministic
answer this is exactly the actual call's error probability. -/
noncomputable def stepLoss (R : Reference I S C) (M : Machine I S C O)
    (x : I → S) (c : C) : ℝ :=
  ∑ c', max (R.kernel x c c' - (M.call c).prob x c') 0

/-- Local loss is nonnegative, including on states reached only after an error. -/
theorem stepLoss_nonneg (R : Reference I S C) (M : Machine I S C O)
    (x : I → S) (c : C) : 0 ≤ R.stepLoss M x c :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

/-- One bounded payoff differs by at most the one-sided transition deficit. -/
theorem step_score_le (R : Reference I S C) (M : Machine I S C O)
    (x : I → S) (c : C) (a : C → ℝ) (ha0 : ∀ c', 0 ≤ a c') (ha1 : ∀ c', a c' ≤ 1) :
    (∑ c', R.kernel x c c' * a c') ≤
      (∑ c', (M.call c).prob x c' * a c') + R.stepLoss M x c := by
  unfold stepLoss
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c' _
  have h1 := mul_le_mul_of_nonneg_right
    (le_max_left (R.kernel x c c' - (M.call c).prob x c') 0) (ha0 c')
  have h2 := mul_le_mul_of_nonneg_left (ha1 c')
    (le_max_right (R.kernel x c c' - (M.call c).prob x c') 0)
  nlinarith

/-- Ideal expected payoff when a shared query budget is checked before every call. -/
noncomputable def cappedScore (R : Reference I S C) (M : Machine I S C O)
    (x : I → S) (score : Option O → ℝ) : ℕ → ℕ → C → ℝ
  | 0, _, c => score (M.terminal c)
  | fuel + 1, budget, c =>
      match M.terminal c with
      | some o => score (some o)
      | none => if M.cap c ≤ budget then
          ∑ c', R.kernel x c c' * R.cappedScore M x score fuel (budget - M.cap c) c'
        else score none

/-- Accumulated first-error allowance along ideal budget-respecting visits. -/
noncomputable def cappedLoss (R : Reference I S C) (M : Machine I S C O)
    (x : I → S) : ℕ → ℕ → C → ℝ
  | 0, _, _ => 0
  | fuel + 1, budget, c =>
      match M.terminal c with
      | some _ => 0
      | none => if M.cap c ≤ budget then R.stepLoss M x c +
          ∑ c', R.kernel x c c' * R.cappedLoss M x fuel (budget - M.cap c) c'
        else 0

/-- The ideal payoff is at most the actual payoff plus first-error loss, charged
only under ideal transitions. There is no assumption on post-error branching. -/
theorem cappedScore_le_actual_add_loss (R : Reference I S C) (M : Machine I S C O)
    (x : I → S) (score : Option O → ℝ) (hs0 : ∀ o, 0 ≤ score o)
    (hs1 : ∀ o, score o ≤ 1) (fuel budget : ℕ) (c : C) :
    R.cappedScore M x score fuel budget c ≤
      preparationScore (M.run fuel budget c) x score + R.cappedLoss M x fuel budget c := by
  induction fuel generalizing budget c with
  | zero => simp [cappedScore, cappedLoss, Machine.run, preparationScore_pure]
  | succ fuel ih =>
      cases ht : M.terminal c with
      | some o => simp [cappedScore, cappedLoss, Machine.run, ht, preparationScore_pure]
      | none =>
          by_cases hb : M.cap c ≤ budget
          · simp only [cappedScore, cappedLoss, Machine.run, ht, ite_eq_left hb,
              preparationScore_bind]
            have hstep := R.step_score_le M x c
              (fun c' => preparationScore (M.run fuel (budget - M.cap c) c') x score)
              (fun c' => preparationScore_nonneg _ x score hs0)
              (fun c' => preparationScore_le_one _ x score hs1)
            calc
              _ ≤ ∑ c', R.kernel x c c' *
                  (preparationScore (M.run fuel (budget - M.cap c) c') x score +
                    R.cappedLoss M x fuel (budget - M.cap c) c') :=
                Finset.sum_le_sum fun c' _ =>
                  mul_le_mul_of_nonneg_left (ih (budget - M.cap c) c') (R.nonneg x c c')
              _ = (∑ c', R.kernel x c c' *
                    preparationScore (M.run fuel (budget - M.cap c) c') x score) +
                  ∑ c', R.kernel x c c' * R.cappedLoss M x fuel (budget - M.cap c) c' := by
                simp [mul_add, Finset.sum_add_distrib]
              _ ≤ _ := by linarith
          · simp [cappedScore, cappedLoss, Machine.run, ht, hb, preparationScore_pure]

/-- Uncapped ideal payoff; the control fuel still makes every experiment finite. -/
noncomputable def score (R : Reference I S C) (M : Machine I S C O)
    (x : I → S) (payoff : Option O → ℝ) : ℕ → C → ℝ
  | 0, c => payoff (M.terminal c)
  | fuel + 1, c =>
      match M.terminal c with
      | some o => payoff (some o)
      | none => ∑ c', R.kernel x c c' * R.score M x payoff fuel c'

/-- Uncapped ideal expected sum of advertised physical-query caps. -/
noncomputable def cost (R : Reference I S C) (M : Machine I S C O)
    (x : I → S) : ℕ → C → ℝ
  | 0, _ => 0
  | fuel + 1, c =>
      match M.terminal c with
      | some _ => 0
      | none => M.cap c + ∑ c', R.kernel x c c' * R.cost M x fuel c'

/-- Total first-error allowance along uncapped ideal visits. -/
noncomputable def loss (R : Reference I S C) (M : Machine I S C O)
    (x : I → S) : ℕ → C → ℝ
  | 0, _ => 0
  | fuel + 1, c =>
      match M.terminal c with
      | some _ => 0
      | none => R.stepLoss M x c + ∑ c', R.kernel x c c' * R.loss M x fuel c'

/-- Probability that the ideal process aborts specifically because of the
query budget; exhausting control fuel is not counted as a budget failure. -/
noncomputable def capFailure (R : Reference I S C) (M : Machine I S C O)
    (x : I → S) : ℕ → ℕ → C → ℝ
  | 0, _, _ => 0
  | fuel + 1, budget, c =>
      match M.terminal c with
      | some _ => 0
      | none => if M.cap c ≤ budget then
          ∑ c', R.kernel x c c' * R.capFailure M x fuel (budget - M.cap c) c'
        else 1

/-- Uncapped ideal costs are nonnegative. -/
theorem cost_nonneg (R : Reference I S C) (M : Machine I S C O) (x : I → S)
    (fuel : ℕ) (c : C) : 0 ≤ R.cost M x fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
      cases ht : M.terminal c with
      | some o => simp [cost, ht]
      | none =>
          simp only [cost, ht]
          exact add_nonneg (Nat.cast_nonneg _)
            (Finset.sum_nonneg fun c' _ => mul_nonneg (R.nonneg x c c') (ih c'))

/-- Uncapped ideal first-error loss is nonnegative. -/
theorem loss_nonneg (R : Reference I S C) (M : Machine I S C O) (x : I → S)
    (fuel : ℕ) (c : C) : 0 ≤ R.loss M x fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
      cases ht : M.terminal c with
      | some o => simp [loss, ht]
      | none =>
          simp only [loss, ht]
          exact add_nonneg (R.stepLoss_nonneg M x c)
            (Finset.sum_nonneg fun c' _ => mul_nonneg (R.nonneg x c c') (ih c'))

/-- Removing visits by enforcing the cap can only reduce first-error charges. -/
theorem cappedLoss_le_loss (R : Reference I S C) (M : Machine I S C O) (x : I → S)
    (fuel budget : ℕ) (c : C) : R.cappedLoss M x fuel budget c ≤ R.loss M x fuel c := by
  induction fuel generalizing budget c with
  | zero => rfl
  | succ fuel ih =>
      cases ht : M.terminal c with
      | some o => simp [cappedLoss, loss, ht]
      | none =>
          by_cases hb : M.cap c ≤ budget
          · simp only [cappedLoss, loss, ht, ite_eq_left hb]
            exact add_le_add le_rfl (Finset.sum_le_sum fun c' _ =>
              mul_le_mul_of_nonneg_left (ih (budget - M.cap c) c') (R.nonneg x c c'))
          · simpa [cappedLoss, ht, hb] using R.loss_nonneg M x (fuel + 1) c

/-- Budget-failure probability lies in `[0,1]`. -/
theorem capFailure_bounds (R : Reference I S C) (M : Machine I S C O) (x : I → S)
    (fuel budget : ℕ) (c : C) :
    0 ≤ R.capFailure M x fuel budget c ∧ R.capFailure M x fuel budget c ≤ 1 := by
  induction fuel generalizing budget c with
  | zero => simp [capFailure]
  | succ fuel ih =>
      cases ht : M.terminal c with
      | some o => simp [capFailure, ht]
      | none =>
          by_cases hb : M.cap c ≤ budget
          · simp only [capFailure, ht, ite_eq_left hb]
            constructor
            · exact Finset.sum_nonneg fun c' _ =>
                mul_nonneg (R.nonneg x c c') (ih (budget - M.cap c) c').1
            · calc
                _ ≤ ∑ c', R.kernel x c c' * 1 := Finset.sum_le_sum fun c' _ =>
                  mul_le_mul_of_nonneg_left (ih (budget - M.cap c) c').2 (R.nonneg x c c')
                _ = 1 := by simp [R.total]
          · simp [capFailure, ht, hb]


/-- Every ideal payoff stays in `[0,1]` when terminal payoffs do. -/
theorem score_bounds (R : Reference I S C) (M : Machine I S C O) (x : I → S)
    (payoff : Option O → ℝ) (hp0 : ∀ o, 0 ≤ payoff o) (hp1 : ∀ o, payoff o ≤ 1)
    (fuel : ℕ) (c : C) :
    0 ≤ R.score M x payoff fuel c ∧ R.score M x payoff fuel c ≤ 1 := by
  induction fuel generalizing c with
  | zero => exact ⟨hp0 _, hp1 _⟩
  | succ fuel ih =>
      cases ht : M.terminal c with
      | some o => simpa [score, ht] using And.intro (hp0 (some o)) (hp1 (some o))
      | none =>
          simp only [score, ht]
          constructor
          · exact Finset.sum_nonneg fun c' _ => mul_nonneg (R.nonneg x c c') (ih c').1
          · calc
              _ ≤ ∑ c', R.kernel x c c' * 1 := Finset.sum_le_sum fun c' _ =>
                mul_le_mul_of_nonneg_left (ih c').2 (R.nonneg x c c')
              _ = 1 := by simp [R.total]

/-- Markov charging for the actual before-call budget test. The rejected
call's cap may be larger than the budget remaining, and no assumption that
spent queries already reached the cap is made. -/
theorem budget_mul_capFailure_le_cost (R : Reference I S C) (M : Machine I S C O)
    (x : I → S) (fuel budget : ℕ) (c : C) :
    (budget : ℝ) * R.capFailure M x fuel budget c ≤ R.cost M x fuel c := by
  induction fuel generalizing budget c with
  | zero => simp [capFailure, cost]
  | succ fuel ih =>
      cases ht : M.terminal c with
      | some o => simp [capFailure, cost, ht]
      | none =>
          by_cases hb : M.cap c ≤ budget
          · simp only [capFailure, cost, ht, ite_eq_left hb]
            calc
              _ = ∑ c', R.kernel x c c' *
                  (((budget - M.cap c : ℕ) : ℝ) *
                      R.capFailure M x fuel (budget - M.cap c) c' +
                    (M.cap c : ℝ) * R.capFailure M x fuel (budget - M.cap c) c') := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro c' _
                rw [Nat.cast_sub hb]
                ring
              _ ≤ ∑ c', R.kernel x c c' * (R.cost M x fuel c' + M.cap c) := by
                apply Finset.sum_le_sum
                intro c' _
                apply mul_le_mul_of_nonneg_left _ (R.nonneg x c c')
                have hf := mul_le_mul_of_nonneg_left
                  (R.capFailure_bounds M x fuel (budget - M.cap c) c').2
                  (Nat.cast_nonneg (M.cap c) : (0 : ℝ) ≤ M.cap c)
                have hi := ih (budget - M.cap c) c'
                nlinarith
              _ = _ := by
                simp_rw [mul_add]
                rw [Finset.sum_add_distrib, ← Finset.sum_mul, R.total, one_mul]
                ring
          · simp only [capFailure, cost, ht, ite_eq_right hb, mul_one]
            have hbc : (budget : ℝ) ≤ M.cap c := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hb))
            exact hbc.trans (le_add_of_nonneg_right
              (Finset.sum_nonneg fun c' _ => mul_nonneg (R.nonneg x c c')
                (R.cost_nonneg M x fuel c')))

/-- The probability of ideal budget abort is at most expected ideal advertised
query cost divided by the positive global budget. -/
theorem capFailure_le_cost_div (R : Reference I S C) (M : Machine I S C O)
    (x : I → S) (fuel budget : ℕ) (c : C) (hb : 0 < budget) :
    R.capFailure M x fuel budget c ≤ R.cost M x fuel c / budget := by
  apply (le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < budget)).2
  simpa [mul_comm] using R.budget_mul_capFailure_le_cost M x fuel budget c

/-- The only discrepancy between capped and uncapped ideal payoffs is on
budget-aborting paths. This accounts for aborting before an oversized call. -/
theorem score_le_cappedScore_add_failure (R : Reference I S C) (M : Machine I S C O)
    (x : I → S) (payoff : Option O → ℝ) (hp0 : ∀ o, 0 ≤ payoff o)
    (hp1 : ∀ o, payoff o ≤ 1) (fuel budget : ℕ) (c : C) :
    R.score M x payoff fuel c ≤ R.cappedScore M x payoff fuel budget c +
      R.capFailure M x fuel budget c := by
  induction fuel generalizing budget c with
  | zero => simp [score, cappedScore, capFailure]
  | succ fuel ih =>
      cases ht : M.terminal c with
      | some o => simp [score, cappedScore, capFailure, ht]
      | none =>
          by_cases hb : M.cap c ≤ budget
          · simp only [score, cappedScore, capFailure, ht, ite_eq_left hb]
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_le_sum
            intro c' _
            simpa [mul_add] using mul_le_mul_of_nonneg_left
              (ih (budget - M.cap c) c') (R.nonneg x c c')
          · simp only [cappedScore, capFailure, ht, ite_eq_right hb]
            have h := (R.score_bounds M x payoff hp0 hp1 (fuel + 1) c).2
            linarith [hp0 none]

/-- Complete comparison with an error-free uncapped reference: actual capped
payoff loses only ideal first-error charges and the ideal Markov cap term. -/
theorem score_le_actual_add_loss_add_cap (R : Reference I S C) (M : Machine I S C O)
    (x : I → S) (payoff : Option O → ℝ) (hp0 : ∀ o, 0 ≤ payoff o)
    (hp1 : ∀ o, payoff o ≤ 1) (fuel budget : ℕ) (c : C) (hb : 0 < budget) :
    R.score M x payoff fuel c ≤ preparationScore (M.run fuel budget c) x payoff +
      R.loss M x fuel c + R.cost M x fuel c / budget := by
  have h1 := R.score_le_cappedScore_add_failure M x payoff hp0 hp1 fuel budget c
  have h2 := R.cappedScore_le_actual_add_loss M x payoff hp0 hp1 fuel budget c
  have h3 := R.cappedLoss_le_loss M x fuel budget c
  have h4 := R.capFailure_le_cost_div M x fuel budget c hb
  linarith

/-- A proved generic Chan-style capped-preparation endpoint. Correct ideal
semantics, expected first-error charge, and expected ideal query cost give an
actual finite adaptive preparation with a universal cap and bounded error.
There is no hypothesis about how the execution branches after an error. -/
theorem honest_capped_success (R : Reference I S C) (M : Machine I S C O)
    (x : I → S) (payoff : Option O → ℝ) (hp0 : ∀ o, 0 ≤ payoff o)
    (hp1 : ∀ o, payoff o ≤ 1) (fuel budget : ℕ) (c : C) (hb : 0 < budget)
    {ε T : ℝ} (hcorrect : R.score M x payoff fuel c = 1)
    (herror : R.loss M x fuel c ≤ ε) (hcost : R.cost M x fuel c ≤ T) :
    (M.run fuel budget c).cost x ≤ budget ∧
      1 - ε - T / budget ≤ preparationScore (M.run fuel budget c) x payoff := by
  refine ⟨M.run_cost_le fuel budget c x, ?_⟩
  have h := R.score_le_actual_add_loss_add_cap M x payoff hp0 hp1 fuel budget c hb
  rw [hcorrect] at h
  have hc := div_le_div_of_nonneg_right hcost (Nat.cast_nonneg budget : (0 : ℝ) ≤ budget)
  linarith

/-- A common random-seed transition contributes no first-error loss. -/
theorem stepLoss_eq_zero_of_same (R : Reference I S C) (M : Machine I S C O)
    (x : I → S) (c : C) (h : ∀ c', R.kernel x c c' = (M.call c).prob x c') :
    R.stepLoss M x c = 0 := by
  simp [stepLoss, h]

/-- For a deterministic exact ideal answer, one-step loss is exactly the
probability that the actual prepared call returns some other answer. -/
theorem stepLoss_eq_error (R : Reference I S C) (M : Machine I S C O)
    (x : I → S) (c truth : C)
    (h : ∀ c', R.kernel x c c' = if c' = truth then 1 else 0) :
    R.stepLoss M x c = 1 - (M.call c).prob x truth := by
  classical
  unfold stepLoss
  rw [Finset.sum_eq_single truth]
  · rw [h]
    simp only [ite_eq_left rfl]
    exact max_eq_left (sub_nonneg.mpr ((M.call c).prob_le_one x truth))
  · intro c' _ hne
    rw [h, ite_eq_right hne]
    exact max_eq_right (by linarith [(M.call c).prob_nonneg x c'])
  · simp

end Reference

end MonoidProduct.Stock.Chan
