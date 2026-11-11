/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.StackMatching

/-! # Axiom and regression checks for arbitrary Jones matching closure -/

/-- info: 'MonoidProduct.Jones.AlternatingMatching.period_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.AlternatingMatching.period_even

/-- info: 'MonoidProduct.Jones.AlternatingMatching.existsUnique_boundary_partner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.AlternatingMatching.existsUnique_boundary_partner

/-- info: 'MonoidProduct.Jones.Diagram.existsUnique_stacked_partner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.existsUnique_stacked_partner

/-- info: 'MonoidProduct.Jones.Diagram.stackMate_no_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.stackMate_no_fixed

/-- info: 'MonoidProduct.Jones.Diagram.stackMate_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.stackMate_involutive

/-- info: 'MonoidProduct.Jones.Diagram.stacked_iff_eq_or_stackMate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.stacked_iff_eq_or_stackMate

/-- info: 'MonoidProduct.Jones.Diagram.stackBoundaryMate_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.stackBoundaryMate_involutive

/-- info: 'MonoidProduct.Jones.Diagram.stackBoundaryMate_no_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.stackBoundaryMate_no_fixed

/-- info: 'MonoidProduct.Jones.Diagram.stackBoundaryMate_identity_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.stackBoundaryMate_identity_right

/-- info: 'MonoidProduct.Jones.Diagram.stackBoundaryMate_identity_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.stackBoundaryMate_identity_left


namespace MonoidProduct.Jones.StackMatchingChecks
open Diagram

/-- The theorem handles the empty boundary without assuming positive width. -/
example (d e : Diagram 0) : stackBoundaryMate d e = (identity 0).mate := by
  funext v
  exact Fin.elim0 v

/-- Arbitrary stacks have at most two outer endpoints in each component. -/
example {n : ℕ} (d e : Diagram n) (u v w : Endpoint n)
    (hv : v ≠ u) (hw : w ≠ u) (huv : Stacked d e u v) (huw : Stacked d e u w) :
    v = w := by
  exact (eq_stackMate_of_stacked d e hv huv).trans (eq_stackMate_of_stacked d e hw huw).symm

/-- Stack partners can always be followed back to the starting point. -/
example {n : ℕ} (d e : Diagram n) (u : Endpoint n) :
    stackMate d e (stackMate d e u) = u := stackMate_involutive d e u

/-- Stacking two identities preserves the actual vertical boundary strings. -/
example {n : ℕ} (i : Fin n) :
    stackBoundaryMate (identity n) (identity n) (upper i) = lower i := by
  rw [stackBoundaryMate_identity_right, identity_upper]

end MonoidProduct.Jones.StackMatchingChecks
