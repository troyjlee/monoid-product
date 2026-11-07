import MonoidProduct.Stock.ChanBudgeted

/-!
# A concrete finite capped Chan optimizer

The recursive preparation below really runs crossover summaries, a fresh random
child order, threshold calls, and conditional recursive continuations. Every
call is budgeted before it begins. Correctness and expected ideal cost depend
on the supplied subroutines and the decomposition law; no Chan theorem is
assumed here.
-/

namespace MonoidProduct.Stock.Chan

open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {I S N A : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A] [LinearOrder A]

/-- A fresh uniform random child order is an actual zero-query classical-seed
preparation, not a free input-dependent choice. -/
noncomputable def orderCall (b : ℕ) : Call I S (Order (Fin b)) where
  preparation := classicalSeed orderWeight orderWeight_nonneg sum_orderWeight
  cap := 0
  cost_le _ := by simp [classicalSeed]

namespace Optimizer

variable {B b : ℕ}

/-- Scan a fixed ordered list of children. A recursive call is made only after
an actual positive threshold answer. The incumbent is updated with the larger
of the old and returned candidates, including on erroneous branches. -/
noncomputable def scan (test : N → A → Call I S Bool)
    (recurse : N → Budgeted I S B A) : List N → A → Budgeted I S B A
  | [], v => Budgeted.pure v
  | child :: rest, v => (Budgeted.invoke (test child v)).bind fun improve =>
      if improve then (recurse child).bind fun w => scan test recurse rest (max v w)
      else scan test recurse rest v

/-- The actual finite Chan optimizer. Depth-zero subproblems return their known
leaf answer. At higher depth, a measured crossover summary initializes the
incumbent, and a fresh independent uniform child order precedes the threshold
scan. `h` is the absolute depth used to select amplified subroutine calls. -/
noncomputable def optimize (cross : ℕ → N → Call I S A)
    (test : ℕ → N → A → Call I S Bool) (child : N → Fin b → N) (leaf : N → A) :
    ℕ → ℕ → N → Budgeted I S B A
  | 0, _, node => Budgeted.pure (leaf node)
  | depth + 1, h, node => (Budgeted.invoke (cross h node)).bind fun initial =>
      (Budgeted.invoke (orderCall (I := I) (S := S) b)).bind fun order =>
        scan (test h) (fun next => optimize cross test child leaf depth (h + 1) next)
          (List.ofFn fun t => child node (order.symm t)) initial

/-- The complete recursive optimizer has a uniform global physical-query bound
on all inputs and all error paths, not only on paths where tests are correct. -/
theorem optimize_cost_le (cross : ℕ → N → Call I S A)
    (test : ℕ → N → A → Call I S Bool) (child : N → Fin b → N) (leaf : N → A)
    (depth h : ℕ) (node : N) (remaining : Fin (B + 1)) (x : I → S) :
    ((optimize cross test child leaf depth h node).output remaining).cost x ≤ remaining.val :=
  Budgeted.output_cost_le _ remaining x

/-- Full initial query budget for a globally capped optimizer. -/
def fullBudget (B : ℕ) : Fin (B + 1) := ⟨B, Nat.lt_succ_self B⟩

/-- User-facing optional result of the actual finite capped optimizer. -/
noncomputable def preparation (cross : ℕ → N → Call I S A)
    (test : ℕ → N → A → Call I S Bool) (child : N → Fin b → N) (leaf : N → A)
    (depth : ℕ) (root : N) (B : ℕ) : Preparation I S (Option A) :=
  (optimize cross test child leaf depth 0 root).output (fullBudget B)

/-- The promised global cap is independent of the behavior after an error. -/
theorem preparation_cost_le (cross : ℕ → N → Call I S A)
    (test : ℕ → N → A → Call I S Bool) (child : N → Fin b → N) (leaf : N → A)
    (depth : ℕ) (root : N) (B : ℕ) (x : I → S) :
    (preparation cross test child leaf depth root B).cost x ≤ B :=
  optimize_cost_le cross test child leaf depth 0 root (fullBudget B) x

/-- Error-free scan semantics: every successful threshold update replaces the
incumbent by the exact child value, hence the final value is the folded maximum.
The comparison is strict, so ties do not cause recursive calls. -/
def idealScan (value : N → A) : List N → A → A
  | [], v => v
  | child :: rest, v => if v < value child then idealScan value rest (value child)
      else idealScan value rest v

/-- Exact ideal scan semantics for all input values and every child order. -/
theorem idealScan_eq_foldl (value : N → A) (children : List N) (v : A) :
    idealScan value children v = children.foldl (fun a node => max a (value node)) v := by
  induction children generalizing v with
  | nil => rfl
  | cons child rest ih =>
      by_cases h : v < value child
      · simp [idealScan, h, ih, max_eq_right h.le]
      · simp [idealScan, h, ih, max_eq_left (le_of_not_gt h)]

/-- The ideal incumbent never decreases while children are processed. -/
theorem le_idealScan (value : N → A) (children : List N) (v : A) :
    v ≤ idealScan value children v := by
  induction children generalizing v with
  | nil => rfl
  | cons child rest ih =>
      by_cases h : v < value child
      · simpa [idealScan, h] using h.le.trans (ih (value child))
      · simpa [idealScan, h] using ih v

/-- Every processed child's exact optimum is below the final ideal incumbent. -/
theorem value_le_idealScan (value : N → A) (children : List N) (v : A)
    {node : N} (hn : node ∈ children) : value node ≤ idealScan value children v := by
  induction children generalizing v with
  | nil => simp at hn
  | cons child rest ih =>
      simp only [List.mem_cons] at hn
      by_cases h : v < value child
      · rw [idealScan, ite_eq_left h]
        rcases hn with rfl | hn
        · exact le_idealScan value rest (value node)
        · exact ih (value child) hn
      · rw [idealScan, ite_eq_right h]
        rcases hn with rfl | hn
        · exact (le_of_not_gt h).trans (le_idealScan value rest v)
        · exact ih v hn

/-- The ideal result is no larger than any bound on the initial incumbent and
all child values. Together with attainment this is exact maximizing semantics. -/
theorem idealScan_le (value : N → A) (children : List N) (v upper : A)
    (hv : v ≤ upper) (hc : ∀ node ∈ children, value node ≤ upper) :
    idealScan value children v ≤ upper := by
  induction children generalizing v with
  | nil => exact hv
  | cons child rest ih =>
      have hh := hc child (by simp)
      have hr : ∀ node ∈ rest, value node ≤ upper := fun node hn => hc node (by simp [hn])
      by_cases h : v < value child
      · simpa [idealScan, h] using ih (value child) hh hr
      · simpa [idealScan, h] using ih v hv hr

/-- The final ideal value is authentic: it is the initial incumbent or one of
the exact child values. This preserves an attaining witness stored in a label. -/
theorem idealScan_attained (value : N → A) (children : List N) (v : A) :
    idealScan value children v = v ∨
      ∃ node ∈ children, idealScan value children v = value node := by
  induction children generalizing v with
  | nil => exact Or.inl rfl
  | cons child rest ih =>
      by_cases h : v < value child
      · rw [idealScan, ite_eq_left h]
        rcases ih (value child) with hi | ⟨node, hn, hi⟩
        · exact Or.inr ⟨child, by simp, hi⟩
        · exact Or.inr ⟨node, by simp [hn], hi⟩
      · rw [idealScan, ite_eq_right h]
        rcases ih v with hi | ⟨node, hn, hi⟩
        · exact Or.inl hi
        · exact Or.inr ⟨node, by simp [hn], hi⟩

end Optimizer

end MonoidProduct.Stock.Chan
