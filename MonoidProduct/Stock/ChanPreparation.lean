import MonoidProduct.Stock.ChanAccounting

/-!
# Honestly capped adaptive preparations

A finite classical control state selects an actual prepared quantum subroutine.
The remaining physical-query budget is checked before that subroutine starts.
All measurement histories and the selected continuation are retained by the
proved `Preparation.bind` construction. Thus the cost bound holds on erroneous
branches as well as correct ones. This is a preparation construction, to be
converted to a native algorithm only after output-validity purification.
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

/-- Finite adaptive classical control around concrete query preparations.
A terminal result uses no more queries. Otherwise the next call has a known
input-independent cap, and its measured outcome is the next control state. -/
structure Machine (I S C O : Type) [Fintype I] [DecidableEq S] where
  /-- Input-independent terminal output, if the control state is done. -/
  terminal : C → Option O
  /-- Known query cap of the next actual call. -/
  cap : C → ℕ
  /-- Actual quantum preparation for the next call, including any random seed. -/
  call : C → Preparation I S C
  /-- Every call respects its advertised physical-query cap on every input. -/
  call_cost_le : ∀ c x, (call c).cost x ≤ cap c

namespace Machine

/-- Execute with finite control fuel and a remaining query budget. Before a
call whose cap does not fit, return failure without executing that call.
A terminal result remains available even when the control fuel is zero. -/
def run (M : Machine I S C O) : ℕ → ℕ → C → Preparation I S (Option O)
  | 0, _, c => pure (M.terminal c)
  | fuel + 1, budget, c =>
      match M.terminal c with
      | some o => pure (some o)
      | none => if M.cap c ≤ budget then
          (M.call c).bind (fun c' => M.run fuel (budget - M.cap c) c')
        else pure none

/-- The literal global cap bounds preparation cost on every input, regardless
of the number of erroneous subroutine answers or the resulting branching. -/
theorem run_cost_le (M : Machine I S C O) (fuel budget : ℕ) (c : C) (x : I → S) :
    (M.run fuel budget c).cost x ≤ budget := by
  induction fuel generalizing budget c with
  | zero => simp [run, Preparation.pure]
  | succ fuel ih =>
      cases ht : M.terminal c with
      | some o => simp [run, ht, Preparation.pure]
      | none =>
          by_cases hb : M.cap c ≤ budget
          · simp only [run, ht, ite_eq_left hb, bind_cost]
            calc
              (M.call c).cost x +
                  ∑ c', (M.call c).prob x c' * (M.run fuel (budget - M.cap c) c').cost x
                ≤ (M.cap c : ℝ) +
                    ∑ c', (M.call c).prob x c' * (budget - M.cap c : ℕ) := by
                  apply add_le_add (M.call_cost_le c x)
                  exact Finset.sum_le_sum fun c' _ =>
                    mul_le_mul_of_nonneg_left (ih (budget - M.cap c) c')
                      ((M.call c).prob_nonneg x c')
              _ = budget := by
                rw [← Finset.sum_mul, sum_prob, one_mul, Nat.cast_sub hb]
                ring
          · simp [run, ht, hb, Preparation.pure]

/-- Terminal states produce their output with probability one at every budget. -/
theorem run_prob_terminal (M : Machine I S C O) (fuel budget : ℕ) {c : C} {o : O}
    (ht : M.terminal c = some o) (x : I → S) (r : Option O) :
    (M.run fuel budget c).prob x r = if some o = r then 1 else 0 := by
  cases fuel <;> simp [run, ht, pure_prob]

/-- A call that would exceed the budget is never executed; the output is failure. -/
theorem run_prob_exceeds (M : Machine I S C O) (fuel budget : ℕ) {c : C}
    (ht : M.terminal c = none) (hb : budget < M.cap c) (x : I → S) (r : Option O) :
    (M.run (fuel + 1) budget c).prob x r = if none = r then 1 else 0 := by
  simp [run, ht, Nat.not_le.mpr hb, pure_prob]

/-- Exact probability law of a live budget-respecting adaptive step. -/
theorem run_prob_step (M : Machine I S C O) (fuel budget : ℕ) {c : C}
    (ht : M.terminal c = none) (hb : M.cap c ≤ budget) (x : I → S) (r : Option O) :
    (M.run (fuel + 1) budget c).prob x r =
      ∑ c', (M.call c).prob x c' * (M.run fuel (budget - M.cap c) c').prob x r := by
  simp [run, ht, hb, bind_prob]

end Machine

/-- Expected bounded payoff read from the output of a concrete preparation. -/
def preparationScore (P : Preparation I S O) (x : I → S) (score : O → ℝ) : ℝ :=
  ∑ o, P.prob x o * score o

/-- Nonnegative scores have nonnegative expectation. -/
theorem preparationScore_nonneg (P : Preparation I S O) (x : I → S) (score : O → ℝ)
    (hs : ∀ o, 0 ≤ score o) : 0 ≤ preparationScore P x score :=
  Finset.sum_nonneg fun o _ => mul_nonneg (P.prob_nonneg x o) (hs o)

/-- Scores at most one have expectation at most one. -/
theorem preparationScore_le_one (P : Preparation I S O) (x : I → S) (score : O → ℝ)
    (hs : ∀ o, score o ≤ 1) : preparationScore P x score ≤ 1 := by
  calc
    _ ≤ ∑ o, P.prob x o * 1 := Finset.sum_le_sum fun o _ =>
      mul_le_mul_of_nonneg_left (hs o) (P.prob_nonneg x o)
    _ = 1 := by simp [sum_prob]

/-- A deterministic terminal preparation has exactly its terminal payoff. -/
theorem preparationScore_pure (o : O) (x : I → S) (score : O → ℝ) :
    preparationScore (pure o : Preparation I S O) x score = score o := by
  simp [preparationScore, pure_prob]

/-- Bounded payoff follows the actual conditional law of adaptive composition. -/
theorem preparationScore_bind (P : Preparation I S C) (Q : C → Preparation I S O)
    (x : I → S) (score : O → ℝ) :
    preparationScore (P.bind Q) x score = ∑ c, P.prob x c * preparationScore (Q c) x score := by
  unfold preparationScore
  simp_rw [bind_prob, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro o _
  ring

end MonoidProduct.Stock.Chan
