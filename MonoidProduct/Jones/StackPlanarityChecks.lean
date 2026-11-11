/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.StackPlanarity
import MonoidProduct.Jones.StackingChecks

/-! # Axiom and closed-loop regressions for concrete Jones multiplication -/

/-- info: 'MonoidProduct.Jones.BoundaryConnectivity.merge_equivalence' does not depend on any axioms -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BoundaryConnectivity.merge_equivalence

/-- info: 'MonoidProduct.Jones.BoundaryConnectivity.gap_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BoundaryConnectivity.gap_congr

/-- info: 'MonoidProduct.Jones.BoundaryConnectivity.merge_noncrossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.BoundaryConnectivity.merge_noncrossing

/-- info: 'MonoidProduct.Jones.Diagram.stackBoundaryMate_noncrossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.stackBoundaryMate_noncrossing

/-- info: 'MonoidProduct.Jones.Diagram.stack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.stack

/-- info: 'MonoidProduct.Jones.Diagram.stack_identity_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.stack_identity_right

/-- info: 'MonoidProduct.Jones.Diagram.stack_identity_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.stack_identity_left

/-- info: 'MonoidProduct.Jones.Diagram.stack_connected_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.stack_connected_iff

/-- info: 'MonoidProduct.Jones.Diagram.eq_of_connected_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.eq_of_connected_iff


namespace MonoidProduct.Jones.StackPlanarityChecks
open Diagram

private def twoCups : Diagram 2 where
  mate i := if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2
  involutive := by intro i; fin_cases i <;> decide
  no_fixed := by decide
  noncrossing := by decide

/-- The internal loop in the square of the width-two cup diagram is erased,
now as an equality of actual planar diagrams rather than only relations. -/
theorem twoCups_stack_self : stack twoCups twoCups = twoCups := by
  apply eq_of_connected_iff
  intro u v
  rw [stack_connected_iff]
  exact StackingChecks.twoCups_stacked u v

/-- The width-zero product has the unique empty boundary pairing. -/
example (d e : Diagram 0) : stack d e = identity 0 := by
  apply (stack d e).rank_eq_iff_identity.mp
  exact Nat.eq_zero_of_le_zero (stack d e).rank_le

/-- Both identity equations are statements about concrete diagrams. -/
example {n : ℕ} (d : Diagram n) : stack (identity n) d = d ∧ stack d (identity n) = d :=
  ⟨stack_identity_left d, stack_identity_right d⟩

/-- The product in the closed-loop regression still has rank zero. -/
example : (stack twoCups twoCups).rank = 0 := by
  rw [twoCups_stack_self]
  decide

/-- info: 'MonoidProduct.Jones.StackPlanarityChecks.twoCups_stack_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms twoCups_stack_self


end MonoidProduct.Jones.StackPlanarityChecks
