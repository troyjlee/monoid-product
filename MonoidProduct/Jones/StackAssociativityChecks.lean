/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.StackAssociativity
import MonoidProduct.Jones.StackPlanarityChecks

/-! # Axiom and word-product regressions for the concrete Jones monoid -/

/-- info: 'MonoidProduct.Jones.ConnectivityElimination.boundary_connectivity_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Jones.ConnectivityElimination.boundary_connectivity_iff

/-- info: 'MonoidProduct.Jones.Diagram.stack_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.stack_assoc

/-- info: 'MonoidProduct.Jones.Diagram.instMonoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.instMonoid

/-- info: 'MonoidProduct.Jones.Diagram.mul_eq_stack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.mul_eq_stack

/-- info: 'MonoidProduct.Jones.Diagram.one_eq_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.one_eq_identity


namespace MonoidProduct.Jones.StackAssociativityChecks
open Diagram

/-- The multiplication instance is associative at every width. -/
example {n : ℕ} (a b c : Diagram n) : (a * b) * c = a * (b * c) := mul_assoc a b c

/-- Both monoid unit laws use the actual vertical pairing. -/
example {n : ℕ} (d : Diagram n) : (1 : Diagram n) * d = d ∧ d * 1 = d :=
  ⟨one_mul d, mul_one d⟩

/-- The empty word evaluates to the vertical identity, including width zero. -/
example (n : ℕ) : ([] : List (Diagram n)).prod = identity n := rfl

/-- Concatenated input words compose by concrete Jones stacking. -/
example {n : ℕ} (xs ys : List (Diagram n)) :
    (xs ++ ys).prod = stack xs.prod ys.prod := List.prod_append

private def twoCups : Diagram 2 where
  mate i := if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2
  involutive := by intro i; fin_cases i <;> decide
  no_fixed := by decide
  noncrossing := by decide

/-- Closing an internal loop makes the width-two hook idempotent in the actual
monoid multiplication instance. -/
theorem twoCups_mul_self : twoCups * twoCups = twoCups :=
  StackPlanarityChecks.twoCups_stack_self

/-- Every positive power of the width-two hook remains that same diagram. -/
example (k : ℕ) : twoCups ^ (k + 1) = twoCups := by
  induction k with
  | zero => exact pow_one twoCups
  | succ k ih =>
    rw [pow_succ, ih, twoCups_mul_self]

/-- info: 'MonoidProduct.Jones.StackAssociativityChecks.twoCups_mul_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms twoCups_mul_self


end MonoidProduct.Jones.StackAssociativityChecks
