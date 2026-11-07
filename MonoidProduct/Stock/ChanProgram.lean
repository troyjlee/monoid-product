import MonoidProduct.Stock.ChanBudgeted
import MonoidProduct.Stock.ChanCoupling

/-!
# Finite adaptive query programs with an ideal reference law

A program is a finite tree of actual prepared calls. Outcome alphabets can vary
between calls. Bind substitutes continuation trees, so compiling with one query
budget threads that same budget through all nested recursion and later work.
The ideal law is used only for proofs; execution uses the actual preparations.
-/

namespace MonoidProduct.Stock.Chan

open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {I S O : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O]

/-- An actual prepared query call, together with the reference outcome law used
only to analyze error-free executions. -/
structure IdealCall (I S R : Type) [Fintype I] [DecidableEq S] [Fintype R] extends Call I S R where
  /-- Error-free conditional output distribution. -/
  law : (I → S) → R → ℝ
  /-- Reference probabilities are nonnegative. -/
  nonneg : ∀ x r, 0 ≤ law x r
  /-- Every reference call has total output mass one. -/
  total : ∀ x, ∑ r, law x r = 1

/-- A finite adaptive query tree with heterogeneous, finite measured alphabets. -/
inductive Program (I S O : Type) [Fintype I] [DecidableEq S] : Type 1 where
  /-- Terminal classical result. -/
  | pure (o : O)
  /-- Run one actual call and use its actual outcome to choose the next subtree. -/
  | call {R : Type} [Fintype R] [DecidableEq R]
      (T : IdealCall I S R) (next : R → Program I S O)

namespace IdealCall

variable {R : Type} [Fintype R] [DecidableEq R]

/-- One-step first-error allowance, exactly the missing reference probability mass. -/
noncomputable def error (T : IdealCall I S R) (x : I → S) : ℝ :=
  ∑ r, max (T.law x r - T.preparation.prob x r) 0

/-- First-error allowances are nonnegative. -/
theorem error_nonneg (T : IdealCall I S R) (x : I → S) : 0 ≤ T.error x :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

/-- Bounded continuation payoff comparison at one actual call. -/
theorem score_le_actual_add_error (T : IdealCall I S R) (x : I → S) (a : R → ℝ)
    (ha0 : ∀ r, 0 ≤ a r) (ha1 : ∀ r, a r ≤ 1) :
    (∑ r, T.law x r * a r) ≤ preparationScore T.preparation x a + T.error x := by
  unfold preparationScore error
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  have h1 := mul_le_mul_of_nonneg_right
    (le_max_left (T.law x r - T.preparation.prob x r) 0) (ha0 r)
  have h2 := mul_le_mul_of_nonneg_left (ha1 r)
    (le_max_right (T.law x r - T.preparation.prob x r) 0)
  nlinarith

/-- Attach a deterministic exact reference answer to a concrete call. -/
noncomputable def deterministic (T : Call I S R) (answer : (I → S) → R) : IdealCall I S R where
  toCall := T
  law x r := if r = answer x then 1 else 0
  nonneg _ _ := by split_ifs <;> norm_num
  total _ := by simp

/-- A deterministic call's deficit is exactly its actual error probability. -/
theorem deterministic_error (T : Call I S R) (answer : (I → S) → R) (x : I → S) :
    (deterministic T answer).error x = 1 - T.preparation.prob x (answer x) := by
  classical
  unfold error
  rw [Finset.sum_eq_single (answer x)]
  · simp only [deterministic, ite_eq_left rfl]
    exact max_eq_left (sub_nonneg.mpr (T.preparation.prob_le_one x _))
  · intro r _ hne
    simp only [deterministic, ite_eq_right hne, zero_sub]
    exact max_eq_right (neg_nonpos.mpr (T.preparation.prob_nonneg x r))
  · simp

/-- A reference identical to the actual distribution has no first-error loss.
This is used for the independent random child-order seed. -/
noncomputable def faithful (T : Call I S R) : IdealCall I S R where
  toCall := T
  law := T.preparation.prob
  nonneg := T.preparation.prob_nonneg
  total := T.preparation.sum_prob

/-- Identical actual and reference laws contribute zero error. -/
theorem faithful_error (T : Call I S R) (x : I → S) : (faithful T).error x = 0 := by
  simp [error, faithful]

end IdealCall

namespace Program

variable {R : Type} [Fintype R] [DecidableEq R]

/-- Substitute continuations in a finite adaptive program. Query caps remain
attached to their actual calls; no query is performed by this substitution. -/
def bind (P : Program I S O) (Q : O → Program I S R) : Program I S R :=
  match P with
  | .pure o => Q o
  | @Program.call _ _ _ _ _ _α _fα _dα T next => .call T (fun r => (next r).bind Q)

/-- One prepared call as a one-node program. -/
def invoke (T : IdealCall I S O) : Program I S O := .call T .pure

/-- Compile the complete finite adaptive tree with one shared physical budget,
aborting before any call whose cap would exceed the remainder. -/
def run : Program I S O → ℕ → Preparation I S (Option O)
  | .pure o, _ => Preparation.pure (some o)
  | @Program.call _ _ _ _ _ _α _fα _dα T next, budget => if T.cap ≤ budget then
      T.preparation.bind (fun r => (next r).run (budget - T.cap))
    else Preparation.pure none

/-- Every compiled finite program respects its honest global query budget. -/
theorem run_cost_le (P : Program I S O) (budget : ℕ) (x : I → S) :
    (P.run budget).cost x ≤ budget := by
  induction P generalizing budget with
  | pure o => simp [run, Preparation.pure]
  | call T next ih =>
      by_cases hb : T.cap ≤ budget
      · simp only [run, ite_eq_left hb, bind_cost]
        calc
          _ ≤ (T.cap : ℝ) + ∑ r, T.preparation.prob x r * (budget - T.cap : ℕ) :=
            add_le_add (T.cost_le x) (Finset.sum_le_sum fun r _ =>
              mul_le_mul_of_nonneg_left (ih r (budget - T.cap))
                (T.preparation.prob_nonneg x r))
          _ = budget := by
            rw [← Finset.sum_mul, sum_prob, one_mul, Nat.cast_sub hb]
            ring
      · simp [run, hb, Preparation.pure]

/-- Expected terminal payoff under uncapped ideal execution. -/
noncomputable def score (x : I → S) (f : O → ℝ) : Program I S O → ℝ
  | .pure o => f o
  | @Program.call _ _ _ _ _ _α _fα _dα T next => ∑ r, T.law x r * (next r).score x f

/-- Expected total advertised query caps along ideal executions. -/
noncomputable def cost (x : I → S) : Program I S O → ℝ
  | .pure _ => 0
  | @Program.call _ _ _ _ _ _α _fα _dα T next => T.cap + ∑ r, T.law x r * (next r).cost x

/-- Accumulated first-error loss charged only to ideal visits. -/
noncomputable def error (x : I → S) : Program I S O → ℝ
  | .pure _ => 0
  | @Program.call _ _ _ _ _ _α _fα _dα T next => T.error x + ∑ r, T.law x r * (next r).error x

/-- A `[0,1]` terminal payoff has ideal expectation in `[0,1]`. -/
theorem score_bounds (P : Program I S O) (x : I → S) (f : O → ℝ)
    (hf0 : ∀ o, 0 ≤ f o) (hf1 : ∀ o, f o ≤ 1) :
    0 ≤ P.score x f ∧ P.score x f ≤ 1 := by
  induction P with
  | pure o => exact ⟨hf0 o, hf1 o⟩
  | call T next ih =>
      constructor
      · exact Finset.sum_nonneg fun r _ => mul_nonneg (T.nonneg x r) (ih r).1
      · calc
          _ ≤ ∑ r, T.law x r * 1 := Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (ih r).2 (T.nonneg x r)
          _ = 1 := by simp [T.total]

/-- Ideal query cost is nonnegative. -/
theorem cost_nonneg (P : Program I S O) (x : I → S) : 0 ≤ P.cost x := by
  induction P with
  | pure _ => rfl
  | call T next ih =>
      exact add_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun r _ => mul_nonneg (T.nonneg x r) (ih r))

/-- Ideal first-error charge is nonnegative. -/
theorem error_nonneg (P : Program I S O) (x : I → S) : 0 ≤ P.error x := by
  induction P with
  | pure _ => rfl
  | call T next ih =>
      exact add_nonneg (T.error_nonneg x)
        (Finset.sum_nonneg fun r _ => mul_nonneg (T.nonneg x r) (ih r))

/-- Expected ideal payoff respects program substitution. -/
theorem score_bind (P : Program I S O) (Q : O → Program I S R) (x : I → S) (f : R → ℝ) :
    (P.bind Q).score x f = P.score x (fun o => (Q o).score x f) := by
  induction P with
  | pure _ => rfl
  | call T next ih => simp only [bind, score, ih]

/-- Expected ideal query caps add under adaptive continuation. -/
theorem cost_bind (P : Program I S O) (Q : O → Program I S R) (x : I → S) :
    (P.bind Q).cost x = P.cost x + P.score x (fun o => (Q o).cost x) := by
  induction P with
  | pure _ => simp [bind, cost, score]
  | call T next ih => simp [bind, cost, score, ih, mul_add, Finset.sum_add_distrib, add_assoc]

/-- First-error charges add along the ideal continuation law. -/
theorem error_bind (P : Program I S O) (Q : O → Program I S R) (x : I → S) :
    (P.bind Q).error x = P.error x + P.score x (fun o => (Q o).error x) := by
  induction P with
  | pure _ => simp [bind, error, score]
  | call T next ih => simp [bind, error, score, ih, mul_add, Finset.sum_add_distrib, add_assoc]


/-- Ideal payoff with the same before-call global budget check as execution. -/
noncomputable def cappedScore (x : I → S) (f : O → ℝ) : Program I S O → ℕ → ℝ
  | .pure o, _ => f o
  | @Program.call _ _ _ _ _ _α _fα _dα T next, budget => if T.cap ≤ budget then
      ∑ r, T.law x r * (next r).cappedScore x f (budget - T.cap)
    else 0

/-- Ideal probability of aborting because the next advertised cap does not fit. -/
noncomputable def capFailure (x : I → S) : Program I S O → ℕ → ℝ
  | .pure _, _ => 0
  | @Program.call _ _ _ _ _ _α _fα _dα T next, budget => if T.cap ≤ budget then
      ∑ r, T.law x r * (next r).capFailure x (budget - T.cap)
    else 1

/-- Ideal budget failure is a probability. -/
theorem capFailure_bounds (P : Program I S O) (x : I → S) (budget : ℕ) :
    0 ≤ P.capFailure x budget ∧ P.capFailure x budget ≤ 1 := by
  induction P generalizing budget with
  | pure _ => simp [capFailure]
  | call T next ih =>
      by_cases hb : T.cap ≤ budget
      · simp only [capFailure, ite_eq_left hb]
        constructor
        · exact Finset.sum_nonneg fun r _ => mul_nonneg (T.nonneg x r) (ih r _).1
        · calc
            _ ≤ ∑ r, T.law x r * 1 := Finset.sum_le_sum fun r _ =>
              mul_le_mul_of_nonneg_left (ih r _).2 (T.nonneg x r)
            _ = 1 := by simp [T.total]
      · simp [capFailure, hb]

/-- Markov's inequality for abort-before-call execution of an actual finite
program tree, including when the rejected call exceeds all remaining budget. -/
theorem budget_mul_capFailure_le_cost (P : Program I S O) (x : I → S) (budget : ℕ) :
    (budget : ℝ) * P.capFailure x budget ≤ P.cost x := by
  induction P generalizing budget with
  | pure _ => simp [capFailure, cost]
  | call T next ih =>
      by_cases hb : T.cap ≤ budget
      · simp only [capFailure, cost, ite_eq_left hb]
        calc
          _ = ∑ r, T.law x r * (((budget - T.cap : ℕ) : ℝ) *
                (next r).capFailure x (budget - T.cap) +
              (T.cap : ℝ) * (next r).capFailure x (budget - T.cap)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro r _
            rw [Nat.cast_sub hb]
            ring
          _ ≤ ∑ r, T.law x r * ((next r).cost x + T.cap) := by
            apply Finset.sum_le_sum
            intro r _
            apply mul_le_mul_of_nonneg_left _ (T.nonneg x r)
            have hf := mul_le_mul_of_nonneg_left
              ((next r).capFailure_bounds x (budget - T.cap)).2
              (Nat.cast_nonneg T.cap : (0 : ℝ) ≤ T.cap)
            have hi := ih r (budget - T.cap)
            nlinarith
          _ = _ := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, T.total, one_mul]
            ring
      · simp only [capFailure, cost, ite_eq_right hb, mul_one]
        have hbc : (budget : ℝ) ≤ T.cap := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hb))
        exact hbc.trans (le_add_of_nonneg_right
          (Finset.sum_nonneg fun r _ => mul_nonneg (T.nonneg x r) ((next r).cost_nonneg x)))

/-- Capping the ideal program changes a bounded payoff only on cap failures. -/
theorem score_le_cappedScore_add_failure (P : Program I S O) (x : I → S)
    (f : O → ℝ) (hf0 : ∀ o, 0 ≤ f o) (hf1 : ∀ o, f o ≤ 1) (budget : ℕ) :
    P.score x f ≤ P.cappedScore x f budget + P.capFailure x budget := by
  induction P generalizing budget with
  | pure _ => simp [score, cappedScore, capFailure]
  | call T next ih =>
      by_cases hb : T.cap ≤ budget
      · simp only [score, cappedScore, capFailure, ite_eq_left hb]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro r _
        simpa [mul_add] using mul_le_mul_of_nonneg_left (ih r (budget - T.cap)) (T.nonneg x r)
      · simpa [cappedScore, capFailure, hb] using
          (Program.call T next).score_bounds x f hf0 hf1 |>.2

/-- First-error comparison for the actual program compiler. Error is charged
under the ideal law, independently of all post-error branching. -/
theorem cappedScore_le_actual_add_error (P : Program I S O) (x : I → S)
    (f : O → ℝ) (hf0 : ∀ o, 0 ≤ f o) (hf1 : ∀ o, f o ≤ 1) (budget : ℕ) :
    P.cappedScore x f budget ≤
      preparationScore (P.run budget) x (fun o => o.elim 0 f) + P.error x := by
  have hf0' : ∀ o : Option O, 0 ≤ o.elim 0 f := by intro o; cases o <;> simp [hf0]
  have hf1' : ∀ o : Option O, o.elim 0 f ≤ 1 := by intro o; cases o <;> simp [hf1]
  induction P generalizing budget with
  | pure o => simp [cappedScore, run, error, preparationScore_pure]
  | call T next ih =>
      by_cases hb : T.cap ≤ budget
      · simp only [cappedScore, run, error, ite_eq_left hb, preparationScore_bind]
        have hstep := T.score_le_actual_add_error x
          (fun r => preparationScore ((next r).run (budget - T.cap)) x (fun o => o.elim 0 f))
          (fun r => preparationScore_nonneg _ x _ hf0')
          (fun r => preparationScore_le_one _ x _ hf1')
        calc
          _ ≤ ∑ r, T.law x r *
              (preparationScore ((next r).run (budget - T.cap)) x (fun o => o.elim 0 f) +
                (next r).error x) := Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (ih r (budget - T.cap)) (T.nonneg x r)
          _ = (∑ r, T.law x r *
                preparationScore ((next r).run (budget - T.cap)) x (fun o => o.elim 0 f)) +
              ∑ r, T.law x r * (next r).error x := by
            simp [mul_add, Finset.sum_add_distrib]
          _ ≤ _ := by
            unfold preparationScore at hstep ⊢
            dsimp only at hstep ⊢
            linarith
      · simp only [cappedScore, run, ite_eq_right hb, preparationScore_pure, Option.elim_none,
          zero_add]
        exact (Program.call T next).error_nonneg x

/-- The finite-program compiler's honest capped-success endpoint. A perfectly
correct ideal program, ideal first-error charge at most `ε`, and ideal expected
physical caps at most `T` yield success at least `1−ε−T/B` with global cap `B`.
This theorem applies directly to programs composed by `Program.bind`. -/
theorem honest_capped_success (P : Program I S O) (x : I → S) (f : O → ℝ)
    (hf0 : ∀ o, 0 ≤ f o) (hf1 : ∀ o, f o ≤ 1) (budget : ℕ) (hb : 0 < budget)
    {ε T : ℝ} (hcorrect : P.score x f = 1) (herror : P.error x ≤ ε) (hcost : P.cost x ≤ T) :
    (P.run budget).cost x ≤ budget ∧
      1 - ε - T / budget ≤ preparationScore (P.run budget) x (fun o => o.elim 0 f) := by
  refine ⟨P.run_cost_le budget x, ?_⟩
  have h1 := P.score_le_cappedScore_add_failure x f hf0 hf1 budget
  have h2 := P.cappedScore_le_actual_add_error x f hf0 hf1 budget
  have h3 := P.budget_mul_capFailure_le_cost x budget
  have hB : (0 : ℝ) < budget := by exact_mod_cast hb
  have h4 : P.capFailure x budget ≤ T / budget := by
    apply (le_div_iff₀ hB).2
    simpa [mul_comm] using h3.trans hcost
  rw [hcorrect] at h1
  linarith


/-- A constant terminal payoff has that same ideal expectation. -/
theorem score_const (P : Program I S O) (x : I → S) (a : ℝ) :
    P.score x (fun _ => a) = a := by
  induction P with
  | pure _ => rfl
  | call T next ih => simp only [score, ih]; rw [← Finset.sum_mul, T.total, one_mul]

/-- A deterministic ideal call substitutes its exact answer into the continuation. -/
theorem score_deterministic_bind (T : Call I S O) (answer : (I → S) → O)
    (Q : O → Program I S R) (x : I → S) (f : R → ℝ) :
    ((invoke (IdealCall.deterministic T answer)).bind Q).score x f =
      (Q (answer x)).score x f := by
  rw [score_bind]
  simp [invoke, score, IdealCall.deterministic]

/-- A faithful seed uses exactly its actual classical distribution in the ideal run. -/
theorem score_faithful_bind (T : Call I S O) (Q : O → Program I S R)
    (x : I → S) (f : R → ℝ) :
    ((invoke (IdealCall.faithful T)).bind Q).score x f =
      ∑ o, T.preparation.prob x o * (Q o).score x f := by
  rw [score_bind]
  rfl


/-- A deterministic reference call charges its cap and its exact continuation. -/
theorem cost_deterministic_bind (T : Call I S O) (answer : (I → S) → O)
    (Q : O → Program I S R) (x : I → S) :
    ((invoke (IdealCall.deterministic T answer)).bind Q).cost x =
      T.cap + (Q (answer x)).cost x := by
  simp [invoke, bind, cost, IdealCall.deterministic]

/-- A deterministic reference call charges its local error plus exact continuation error. -/
theorem error_deterministic_bind (T : Call I S O) (answer : (I → S) → O)
    (Q : O → Program I S R) (x : I → S) :
    ((invoke (IdealCall.deterministic T answer)).bind Q).error x =
      (IdealCall.deterministic T answer).error x + (Q (answer x)).error x := by
  simp only [invoke, bind, error]
  congr 1
  simp [IdealCall.deterministic]

/-- Faithful random seeds charge the actual probability-weighted continuation costs. -/
theorem cost_faithful_bind (T : Call I S O) (Q : O → Program I S R) (x : I → S) :
    ((invoke (IdealCall.faithful T)).bind Q).cost x =
      T.cap + ∑ o, T.preparation.prob x o * (Q o).cost x := rfl

/-- Faithful random seeds add no error and use their actual continuation law. -/
theorem error_faithful_bind (T : Call I S O) (Q : O → Program I S R) (x : I → S) :
    ((invoke (IdealCall.faithful T)).bind Q).error x =
      ∑ o, T.preparation.prob x o * (Q o).error x := by
  change (IdealCall.faithful T).error x +
    (∑ o, T.preparation.prob x o * (Q o).error x) = _
  rw [IdealCall.faithful_error, zero_add]

end Program

end MonoidProduct.Stock.Chan
