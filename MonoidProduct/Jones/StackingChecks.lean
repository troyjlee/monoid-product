/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.Stacking

/-! # Axiom and concrete loop regressions for Jones stacking -/

/-- info: 'MonoidProduct.Jones.Diagram.stacked_equivalence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.stacked_equivalence
/-- info: 'MonoidProduct.Jones.Diagram.stacked_upper_cup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.stacked_upper_cup
/-- info: 'MonoidProduct.Jones.Diagram.stacked_lower_cup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.stacked_lower_cup
/-- info: 'MonoidProduct.Jones.Diagram.stacked_through' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.stacked_through
/-- info: 'MonoidProduct.Jones.Diagram.stacked_identity_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.stacked_identity_right
/-- info: 'MonoidProduct.Jones.Diagram.stacked_identity_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Jones.Diagram.stacked_identity_left

namespace MonoidProduct.Jones.StackingChecks
open Diagram

/-- The unique nonidentity width-two pairing: one cup in each row. -/
private def twoCups : Diagram 2 where
  mate i := if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2
  involutive := by intro i; fin_cases i <;> decide
  no_fixed := by decide
  noncrossing := by decide

private def row : StackVertex 2 → ℕ
  | .top _ => 0
  | .middle _ => 1
  | .bottom _ => 2

private theorem edge_preserves_row {a b : StackVertex 2}
    (h : StackEdge twoCups twoCups a b) : row a = row b := by
  cases h with
  | first u v h =>
    fin_cases u <;> fin_cases v <;>
      norm_num [Paired, boundary, twoCups, upper, lower, firstBoundary, row] at *
  | second u v h =>
    fin_cases u <;> fin_cases v <;>
      norm_num [Paired, boundary, twoCups, upper, lower, secondBoundary, row] at *

private theorem path_preserves_row {a b : StackVertex 2}
    (h : StackConnected twoCups twoCups a b) : row a = row b := by
  induction h with
  | rel a b h => exact edge_preserves_row h
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Stacking these two cup diagrams makes an internal loop, but leaves exactly
one cup in each external row. This is the first nontrivial loop-erasure case. -/
theorem twoCups_stacked (u v : Endpoint 2) :
    Stacked twoCups twoCups u v ↔ twoCups.Connected u v := by
  constructor
  · intro h
    have hr := path_preserves_row h
    fin_cases u <;> fin_cases v <;>
      norm_num [outerBoundary, row] at hr <;> decide
  · intro h
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        rcases h with h | h
        · cases h; exact .refl _
        · exact stacked_upper_cup twoCups twoCups h
      | inr j =>
        fin_cases i <;> fin_cases j <;>
          norm_num [Connected, Paired, boundary, twoCups, upper, lower] at h
    | inr i =>
      cases v with
      | inl j =>
        fin_cases i <;> fin_cases j <;>
          norm_num [Connected, Paired, boundary, twoCups, upper, lower] at h
      | inr j =>
        rcases h with h | h
        · cases h; exact .refl _
        · exact stacked_lower_cup twoCups twoCups h

/-- The middle component is present before external-boundary restriction. -/
example : StackConnected twoCups twoCups (.middle 0) (.middle 1) :=
  Relation.EqvGen.rel _ _ (.second (.inl 0) (.inl 1) (by decide))

/-- The internal component does not create an external through string. -/
example : ¬ Stacked twoCups twoCups (.inl 0) (.inr 0) := by
  rw [twoCups_stacked]
  decide

/-- Both original external cups survive despite the internal loop. -/
example : Stacked twoCups twoCups (.inl 0) (.inl 1) ∧
    Stacked twoCups twoCups (.inr 0) (.inr 1) := by
  constructor <;> rw [twoCups_stacked] <;> decide

/-- info: 'MonoidProduct.Jones.StackingChecks.twoCups_stacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms twoCups_stacked

end MonoidProduct.Jones.StackingChecks
