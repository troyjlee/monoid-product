import MonoidProduct.Stock.ChanPreparation

/-!
# Resource-aware adaptive query preparations

The output retains the unspent global budget. Adaptive bind conserves expected
spent queries plus expected remaining budget. Calls are rejected before they
start when their advertised native cap would exceed what remains.
-/

namespace MonoidProduct.Stock.Chan

open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {I S O R : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R]

/-- Classical relabeling pushes forward every expected readout score. -/
theorem preparationScore_relabel (P : Preparation I S O) (f : O → R)
    (x : I → S) (score : R → ℝ) :
    preparationScore (P.relabel f) x score = preparationScore P x (fun o => score (f o)) := by
  unfold preparationScore
  simp_rw [relabel_prob, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  simp only [ite_mul, zero_mul]
  simp

/-- A constant readout score has that same expectation. -/
theorem preparationScore_const (P : Preparation I S O) (x : I → S) (a : ℝ) :
    preparationScore P x (fun _ => a) = a := by
  unfold preparationScore
  rw [← Finset.sum_mul, sum_prob, one_mul]

/-- A concrete prepared call with an honest input-independent physical cap. -/
structure Call (I S O : Type) [Fintype I] [DecidableEq S] where
  /-- Preparation obtained from actual query primitives and composition. -/
  preparation : Preparation I S O
  /-- Advertised physical-query cap. -/
  cap : ℕ
  /-- Cost respects that cap on every input. -/
  cost_le : ∀ x, preparation.cost x ≤ cap

/-- Resource-aware adaptive program returning its unspent budget and either a
result or failure. The resource inequality is preserved by arbitrary bind. -/
structure Budgeted (I S : Type) [Fintype I] [DecidableEq S] (B : ℕ) (O : Type)
    [Fintype O] [DecidableEq O] where
  /-- Actual finite retained-history preparation at each remaining budget. -/
  run : Fin (B + 1) → Preparation I S (Fin (B + 1) × Option O)
  /-- Expected spent query cost plus unspent budget never exceeds the input budget. -/
  resource : ∀ b x, (run b).cost x + preparationScore (run b) x
    (fun z => (z.1.val : ℝ)) ≤ b.val

namespace Budgeted

variable {B : ℕ}

/-- Return a result without spending any queries. -/
def pure (o : O) : Budgeted I S B O where
  run b := Preparation.pure (b, some o)
  resource b x := by
    rw [preparationScore_pure]
    simp [Preparation.pure]

/-- Abort without spending any further queries. -/
def abort : Budgeted I S B O where
  run b := Preparation.pure (b, none)
  resource b x := by
    rw [preparationScore_pure]
    simp [Preparation.pure]

/-- The remaining budget after a call whose cap fits. -/
def remaining (b : Fin (B + 1)) (q : ℕ) : Fin (B + 1) :=
  ⟨b.val - q, (Nat.sub_le _ _).trans_lt b.isLt⟩

/-- Invoke one actual call, or abort before invoking it if its cap does not fit.
The full advertised cap is charged to the budget even if actual cost is lower. -/
def invoke (T : Call I S O) : Budgeted I S B O where
  run b := if T.cap ≤ b.val then
      T.preparation.relabel (fun o => (remaining b T.cap, some o))
    else Preparation.pure (b, none)
  resource b x := by
    by_cases hb : T.cap ≤ b.val
    · simp only [ite_eq_left hb]
      change T.preparation.cost x +
        preparationScore (T.preparation.relabel (fun o => (remaining b T.cap, some o))) x
          (fun z => (z.1.val : ℝ)) ≤ b.val
      rw [preparationScore_relabel]
      change T.preparation.cost x + preparationScore T.preparation x
        (fun _ => ((b.val - T.cap : ℕ) : ℝ)) ≤ b.val
      rw [preparationScore_const, Nat.cast_sub hb]
      linarith [T.cost_le x]
    · simp only [ite_eq_right hb]
      rw [preparationScore_pure]
      simp [Preparation.pure]

/-- A failure-preserving, budget-threading adaptive continuation. Its quantum
history is the actual `Preparation.bind`, not an assumed branching oracle. -/
def bind (P : Budgeted I S B O) (Q : O → Budgeted I S B R) : Budgeted I S B R where
  run b := (P.run b).bind fun z => match z.2 with
    | none => Preparation.pure (z.1, none)
    | some o => (Q o).run z.1
  resource b x := by
    let cont : (Fin (B + 1) × Option O) → Preparation I S (Fin (B + 1) × Option R) :=
      fun z => match z.2 with
        | none => Preparation.pure (z.1, none)
        | some o => (Q o).run z.1
    have hcont (z : Fin (B + 1) × Option O) : (cont z).cost x +
        preparationScore (cont z) x (fun w => (w.1.val : ℝ)) ≤ z.1.val := by
      cases hz : z.2 with
      | none =>
          simp only [cont, hz]
          rw [preparationScore_pure]
          simp [Preparation.pure]
      | some o => simpa [cont, hz] using (Q o).resource z.1 x
    change ((P.run b).bind cont).cost x +
      preparationScore ((P.run b).bind cont) x (fun z => (z.1.val : ℝ)) ≤ b.val
    rw [bind_cost, preparationScore_bind]
    calc
      _ = (P.run b).cost x + ∑ z, (P.run b).prob x z *
          ((cont z).cost x + preparationScore (cont z) x (fun w => (w.1.val : ℝ))) := by
        simp [mul_add, Finset.sum_add_distrib, add_assoc]
      _ ≤ (P.run b).cost x + ∑ z, (P.run b).prob x z * z.1.val :=
        add_le_add le_rfl (Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (hcont z) ((P.run b).prob_nonneg x z))
      _ ≤ b.val := P.resource b x

/-- Discard the budget from the user-facing result without changing query cost. -/
def output (P : Budgeted I S B O) (b : Fin (B + 1)) : Preparation I S (Option O) :=
  (P.run b).relabel Prod.snd

/-- Every resource-aware program, including erroneous paths through arbitrarily
nested binds, respects the supplied remaining budget in its preparation cost. -/
theorem cost_le (P : Budgeted I S B O) (b : Fin (B + 1)) (x : I → S) :
    (P.run b).cost x ≤ b.val := by
  have hn := preparationScore_nonneg (P.run b) x
    (fun z => (z.1.val : ℝ)) (fun _ => Nat.cast_nonneg _)
  linarith [P.resource b x]

/-- The output preparation obeys the same honest global physical-query cap. -/
theorem output_cost_le (P : Budgeted I S B O) (b : Fin (B + 1)) (x : I → S) :
    (P.output b).cost x ≤ b.val := P.cost_le b x

end Budgeted

end MonoidProduct.Stock.Chan
