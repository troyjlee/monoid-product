import MonoidProduct.Stock.ChanProgram
import MonoidProduct.Stock.ChanOptimizer

/-!
# Exact ideal semantics of the concrete Chan query program

This version exposes the finite query tree, so `Program.honest_capped_success`
applies directly. Ideal extrema and threshold values are analysis data only:
the execution still uses the supplied actual prepared calls.
-/

namespace MonoidProduct.Stock.Chan

open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {I S N A : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A] [LinearOrder A]

namespace Optimizer

/-- Ideal maximum scanning depends only on which child problems are present,
not on their order or multiplicity. -/
theorem idealScan_eq_of_membership (value : N → A) (xs ys : List N) (v : A)
    (hm : ∀ n, n ∈ xs ↔ n ∈ ys) : idealScan value xs v = idealScan value ys v := by
  apply le_antisymm
  · exact idealScan_le value xs v _ (le_idealScan value ys v)
      (fun n hn => value_le_idealScan value ys v ((hm n).mp hn))
  · exact idealScan_le value ys v _ (le_idealScan value xs v)
      (fun n hn => value_le_idealScan value xs v ((hm n).mpr hn))

/-- A uniform order enumerates exactly the prescribed children. -/
theorem mem_orderedChildren {b : ℕ} (child : Fin b → N) (order : Order (Fin b)) (n : N) :
    n ∈ List.ofFn (fun t => child (order.symm t)) ↔ n ∈ List.ofFn child := by
  simp only [List.mem_ofFn]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨order.symm t, ht⟩
  · rintro ⟨i, hi⟩
    exact ⟨order i, by simpa using hi⟩

/-- Every permutation of the children has exactly the same ideal result. -/
theorem idealScan_order_independent {b : ℕ} (value : N → A) (child : Fin b → N)
    (order : Order (Fin b)) (v : A) :
    idealScan value (List.ofFn (fun t => child (order.symm t))) v =
      idealScan value (List.ofFn child) v :=
  idealScan_eq_of_membership value _ _ v (mem_orderedChildren child order)

end Optimizer

namespace ProgramOptimizer

variable {b : ℕ}

/-- The exact value determined by crossover values and the recursive block
maximum decomposition. For stock, leaf value is zero in the optional-trade problem. -/
noncomputable def optimum (crossValue : ℕ → ℕ → N → (I → S) → A)
    (child : N → Fin b → N) (leaf : N → A) : ℕ → ℕ → N → (I → S) → A
  | 0, _, node, _ => leaf node
  | depth + 1, h, node, x =>
      Optimizer.idealScan (fun next => optimum crossValue child leaf depth (h + 1) next x)
        (List.ofFn (child node)) (crossValue (depth + 1) h node x)

/-- Actual threshold-driven child scan as a finite query program. The exact
child value occurs only in the ideal law used by the correctness proof. -/
noncomputable def scan (test : N → A → Call I S Bool) (value : (I → S) → N → A)
    (recurse : N → Program I S A) : List N → A → Program I S A
  | [], v => .pure v
  | next :: rest, v => (Program.invoke (IdealCall.deterministic (test next v)
      (fun x => decide (v < value x next)))).bind fun improve =>
      if improve then (recurse next).bind fun w => scan test value recurse rest (max v w)
      else scan test value recurse rest v

/-- If recursive calls have their exact ideal values, so does the finite scan. -/
theorem score_scan (test : N → A → Call I S Bool) (value : (I → S) → N → A)
    (recurse : N → Program I S A) (x : I → S)
    (hr : ∀ next f, (recurse next).score x f = f (value x next))
    (children : List N) (v : A) (f : A → ℝ) :
    (scan test value recurse children v).score x f =
      f (Optimizer.idealScan (value x) children v) := by
  induction children generalizing v with
  | nil => rfl
  | cons next rest ih =>
      rw [scan, Program.score_deterministic_bind]
      by_cases h : v < value x next
      · simp only [h, decide_true, ite_eq_left]
        rw [Program.score_bind, hr]
        simp [ih, Optimizer.idealScan, h, max_eq_right h.le]
      · simp [h, ih, Optimizer.idealScan]

/-- Actual finite recursive query program: extrema/crossover call, independent
random child order, then adaptive threshold-and-recursion scanning. -/
noncomputable def optimize (cross : ℕ → ℕ → N → Call I S A)
    (test : ℕ → ℕ → N → A → Call I S Bool)
    (crossValue : ℕ → ℕ → N → (I → S) → A)
    (child : N → Fin b → N) (leaf : N → A) : ℕ → ℕ → N → Program I S A
  | 0, _, node => .pure (leaf node)
  | depth + 1, h, node =>
      (Program.invoke (IdealCall.deterministic (cross (depth + 1) h node)
        (crossValue (depth + 1) h node))).bind fun initial =>
      (Program.invoke (IdealCall.faithful (orderCall (I := I) (S := S) b))).bind fun order =>
        scan (test depth (h + 1))
          (fun x next => optimum crossValue child leaf depth (h + 1) next x)
          (fun next => optimize cross test crossValue child leaf depth (h + 1) next)
          (List.ofFn fun t => child node (order.symm t)) initial

/-- The ideal execution of the constructed recursive program returns the exact
recursive maximum for every random child order. This holds for every payoff,
so it establishes its whole ideal output distribution, not just one event. -/
theorem score_optimize (cross : ℕ → ℕ → N → Call I S A)
    (test : ℕ → ℕ → N → A → Call I S Bool)
    (crossValue : ℕ → ℕ → N → (I → S) → A)
    (child : N → Fin b → N) (leaf : N → A) (depth h : ℕ) (node : N)
    (x : I → S) (f : A → ℝ) :
    (optimize cross test crossValue child leaf depth h node).score x f =
      f (optimum crossValue child leaf depth h node x) := by
  induction depth generalizing h node f with
  | zero => rfl
  | succ depth ih =>
      rw [optimize, Program.score_deterministic_bind, Program.score_faithful_bind]
      simp_rw [score_scan (test depth (h + 1))
        (fun x next => optimum crossValue child leaf depth (h + 1) next x)
        (fun next => optimize cross test crossValue child leaf depth (h + 1) next)
        x (fun next f => ih (h + 1) next f), Optimizer.idealScan_order_independent]
      rw [← Finset.sum_mul, sum_prob, one_mul]
      rfl

/-- The concrete recursive program, compiled with a single cap, always obeys
that cap and is correct with probability at least `1−ε−T/B` when its actual
ideal cost and first-error charges satisfy the stated bounds. -/
theorem capped_success (cross : ℕ → ℕ → N → Call I S A)
    (test : ℕ → ℕ → N → A → Call I S Bool)
    (crossValue : ℕ → ℕ → N → (I → S) → A)
    (child : N → Fin b → N) (leaf : N → A) (depth h : ℕ) (node : N)
    (x : I → S) (budget : ℕ) (hb : 0 < budget) {ε T : ℝ}
    (he : (optimize cross test crossValue child leaf depth h node).error x ≤ ε)
    (hc : (optimize cross test crossValue child leaf depth h node).cost x ≤ T) :
    ((optimize cross test crossValue child leaf depth h node).run budget).cost x ≤ budget ∧
      1 - ε - T / budget ≤
        ((optimize cross test crossValue child leaf depth h node).run budget).prob x
          (some (optimum crossValue child leaf depth h node x)) := by
  classical
  let f : A → ℝ := fun a => if a = optimum crossValue child leaf depth h node x then 1 else 0
  have hf0 : ∀ a, 0 ≤ f a := by intro a; dsimp [f]; split_ifs <;> norm_num
  have hf1 : ∀ a, f a ≤ 1 := by intro a; dsimp [f]; split_ifs <;> norm_num
  have hs : (optimize cross test crossValue child leaf depth h node).score x f = 1 := by
    rw [score_optimize]
    simp [f]
  have hh := Program.honest_capped_success
    (optimize cross test crossValue child leaf depth h node) x f hf0 hf1 budget hb hs he hc
  convert hh using 1
  unfold preparationScore
  rw [Finset.sum_eq_single (some (optimum crossValue child leaf depth h node x))]
  · simp [f]
  · intro o _ ho
    cases o with
    | none => simp
    | some a =>
        have ha : a ≠ optimum crossValue child leaf depth h node x :=
          fun h => ho (congrArg some h)
        simp [f, ha]
  · simp

end ProgramOptimizer

end MonoidProduct.Stock.Chan
