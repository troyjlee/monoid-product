/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.Diagram
import Mathlib.Logic.Relation

/-!
# Actual connectivity of stacked Jones diagrams

This module glues the lower row of the first concrete diagram to the upper
row of the second. Connectivity is the equivalence closure of actual strings
in the resulting three-row graph. Restricting to the two outer rows discards
components lying entirely in the middle, without assigning a loop weight.

Both identity laws are proved at this connectivity level by explicit path
lifting and collapse. We do not yet claim that the restriction has exactly
two vertices per component or satisfies noncrossing, so this is deliberately
not yet a multiplication operation with codomain `Diagram n`.
-/

namespace MonoidProduct.Jones
namespace Diagram

variable {n : ℕ}

/-- Row-labelled boundary positions; both rows are indexed from the left. -/
abbrev Endpoint (n : ℕ) := Fin n ⊕ Fin n

/-- Convert row-labelled endpoints into the cyclic boundary order of a diagram. -/
def boundary : Endpoint n → Fin (2 * n)
  | .inl i => upper i
  | .inr i => lower i

/-- The row-labelled representation never identifies different endpoints. -/
theorem boundary_injective : Function.Injective (@boundary n) := by
  intro u v h
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      congr 1
      apply Fin.ext
      simpa only [boundary, upper_val] using congrArg Fin.val h
    | inr j => exact False.elim (upper_ne_lower i j h)
  | inr i =>
    cases v with
    | inl j => exact False.elim (upper_ne_lower j i h.symm)
    | inr j =>
      congr 1
      apply Fin.ext
      have hv := congrArg Fin.val h
      simp only [boundary, lower_val] at hv
      omega

/-- Every cyclic boundary vertex has a row-labelled representation. -/
theorem boundary_surjective : Function.Surjective (@boundary n) := by
  intro v
  by_cases h : v.val < n
  · exact ⟨.inl ⟨v.val, h⟩, by apply Fin.ext; rfl⟩
  · refine ⟨.inr ⟨2 * n - 1 - v.val, by omega⟩, ?_⟩
    apply Fin.ext
    simp only [boundary, lower_val]
    omega

/-- A string in the concrete diagram, written using physical row labels. -/
def Paired (d : Diagram n) (u v : Endpoint n) : Prop :=
  d.mate (boundary u) = boundary v

instance (d : Diagram n) (u v : Endpoint n) : Decidable (d.Paired u v) :=
  inferInstanceAs (Decidable (d.mate (boundary u) = boundary v))

/-- Pairing is symmetric. -/
theorem paired_symm (d : Diagram n) {u v : Endpoint n} (h : d.Paired u v) :
    d.Paired v u := (d.mate_eq_iff _ _).1 h

/-- Two strings with the same middle endpoint end at the same vertex. -/
theorem paired_trans_eq (d : Diagram n) {u v w : Endpoint n}
    (huv : d.Paired u v) (hvw : d.Paired v w) : u = w := by
  apply boundary_injective
  have hu := d.paired_symm huv
  exact hu.symm.trans hvw

/-- Connectivity of a single diagram includes the length-zero path and its string. -/
def Connected (d : Diagram n) (u v : Endpoint n) : Prop := u = v ∨ d.Paired u v

instance (d : Diagram n) (u v : Endpoint n) : Decidable (d.Connected u v) :=
  inferInstanceAs (Decidable (u = v ∨ d.Paired u v))

/-- Connectivity in one diagram really is an equivalence relation. -/
theorem connected_equivalence (d : Diagram n) : Equivalence d.Connected := by
  refine ⟨fun u => Or.inl rfl, ?_, ?_⟩
  · intro u v h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (d.paired_symm h)
  · intro u v w h₁ h₂
    rcases h₁ with rfl | h₁
    · exact h₂
    rcases h₂ with rfl | h₂
    · exact Or.inr h₁
    exact Or.inl (d.paired_trans_eq h₁ h₂)

/-- Swap rows without changing the physical column. -/
def flipRow : Endpoint n → Endpoint n
  | .inl i => .inr i
  | .inr i => .inl i

/-- A vertical identity string joins the two rows in the same column. -/
theorem identity_paired (u : Endpoint n) : (identity n).Paired u (flipRow u) := by
  cases u <;> simp [Paired, boundary, flipRow]

/-- There are no other strings in the identity diagram. -/
theorem identity_paired_iff (u v : Endpoint n) :
    (identity n).Paired u v ↔ v = flipRow u := by
  constructor
  · intro h
    exact (boundary_injective ((identity_paired u).symm.trans h)).symm
  · rintro rfl
    exact identity_paired u

/-- Vertices of a two-diagram stack. The shared middle row is represented once. -/
inductive StackVertex (n : ℕ)
  | top : Fin n → StackVertex n
  | middle : Fin n → StackVertex n
  | bottom : Fin n → StackVertex n
  deriving DecidableEq

/-- Place the boundary of the first diagram into the top and shared middle rows. -/
def firstBoundary : Endpoint n → StackVertex n
  | .inl i => .top i
  | .inr i => .middle i

/-- Place the boundary of the second diagram into the shared middle and bottom rows. -/
def secondBoundary : Endpoint n → StackVertex n
  | .inl i => .middle i
  | .inr i => .bottom i

/-- The external boundary of the stack omits every middle-row vertex. -/
def outerBoundary : Endpoint n → StackVertex n
  | .inl i => .top i
  | .inr i => .bottom i

/-- Edges are precisely the strings belonging to either constituent diagram. -/
inductive StackEdge (d e : Diagram n) : StackVertex n → StackVertex n → Prop
  | first (u v : Endpoint n) (h : d.Paired u v) :
      StackEdge d e (firstBoundary u) (firstBoundary v)
  | second (u v : Endpoint n) (h : e.Paired u v) :
      StackEdge d e (secondBoundary u) (secondBoundary v)

/-- Path connectivity after physically identifying the common row. -/
def StackConnected (d e : Diagram n) : StackVertex n → StackVertex n → Prop :=
  Relation.EqvGen (StackEdge d e)

/-- The outer connectivity produced by stacking, with internal loops forgotten. -/
def Stacked (d e : Diagram n) (u v : Endpoint n) : Prop :=
  StackConnected d e (outerBoundary u) (outerBoundary v)

/-- Stacking produces an equivalence relation on the external boundary. -/
theorem stacked_equivalence (d e : Diagram n) : Equivalence (Stacked d e) := by
  refine ⟨fun _ => .refl _, ?_, ?_⟩
  · intro u v h
    exact .symm _ _ h
  · intro u v w h₁ h₂
    exact .trans _ _ _ h₁ h₂

/-- An upper cup in the first diagram remains connected in every stack. -/
theorem stacked_upper_cup (d e : Diagram n) {i j : Fin n}
    (h : d.Paired (.inl i) (.inl j)) : Stacked d e (.inl i) (.inl j) :=
  Relation.EqvGen.rel _ _ (.first _ _ h)

/-- A lower cup in the second diagram remains connected in every stack. -/
theorem stacked_lower_cup (d e : Diagram n) {i j : Fin n}
    (h : e.Paired (.inr i) (.inr j)) : Stacked d e (.inr i) (.inr j) :=
  Relation.EqvGen.rel _ _ (.second _ _ h)

/-- Two through strings meeting in the shared row give an outer through path. -/
theorem stacked_through (d e : Diagram n) {i j k : Fin n}
    (h₁ : d.Paired (.inl i) (.inr j)) (h₂ : e.Paired (.inl j) (.inr k)) :
    Stacked d e (.inl i) (.inr k) :=
  Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (.first _ _ h₁))
    (Relation.EqvGen.rel _ _ (.second _ _ h₂))

private def collapseRight : StackVertex n → Endpoint n
  | .top i => .inl i
  | .middle i => .inr i
  | .bottom i => .inr i

private def collapseLeft : StackVertex n → Endpoint n
  | .top i => .inl i
  | .middle i => .inl i
  | .bottom i => .inr i

private theorem collapseRight_outer (u : Endpoint n) :
    collapseRight (outerBoundary u) = u := by cases u <;> rfl

private theorem collapseLeft_outer (u : Endpoint n) :
    collapseLeft (outerBoundary u) = u := by cases u <;> rfl

private theorem collapseRight_first (u : Endpoint n) :
    collapseRight (firstBoundary u) = u := by cases u <;> rfl

private theorem collapseLeft_second (u : Endpoint n) :
    collapseLeft (secondBoundary u) = u := by cases u <;> rfl

private theorem collapseRight_edge (d : Diagram n) {a b : StackVertex n}
    (h : StackEdge d (identity n) a b) :
    d.Connected (collapseRight a) (collapseRight b) := by
  cases h with
  | first u v h =>
    simpa only [collapseRight_first, Connected] using (Or.inr h : d.Connected u v)
  | second u v h =>
    obtain rfl := (identity_paired_iff u v).1 h
    cases u <;> exact Or.inl rfl

private theorem collapseLeft_edge (d : Diagram n) {a b : StackVertex n}
    (h : StackEdge (identity n) d a b) :
    d.Connected (collapseLeft a) (collapseLeft b) := by
  cases h with
  | first u v h =>
    obtain rfl := (identity_paired_iff u v).1 h
    cases u <;> exact Or.inl rfl
  | second u v h =>
    simpa only [collapseLeft_second, Connected] using (Or.inr h : d.Connected u v)

private theorem collapseRight_path (d : Diagram n) {a b : StackVertex n}
    (h : StackConnected d (identity n) a b) :
    d.Connected (collapseRight a) (collapseRight b) := by
  induction h with
  | rel a b h => exact collapseRight_edge d h
  | refl => exact (d.connected_equivalence).refl _
  | symm a b _ ih => exact (d.connected_equivalence).symm ih
  | trans a b c _ _ ih₁ ih₂ => exact (d.connected_equivalence).trans ih₁ ih₂

private theorem collapseLeft_path (d : Diagram n) {a b : StackVertex n}
    (h : StackConnected (identity n) d a b) :
    d.Connected (collapseLeft a) (collapseLeft b) := by
  induction h with
  | rel a b h => exact collapseLeft_edge d h
  | refl => exact (d.connected_equivalence).refl _
  | symm a b _ ih => exact (d.connected_equivalence).symm ih
  | trans a b c _ _ ih₁ ih₂ => exact (d.connected_equivalence).trans ih₁ ih₂

private theorem right_lift (d : Diagram n) (u : Endpoint n) :
    StackConnected d (identity n) (outerBoundary u) (firstBoundary u) := by
  cases u with
  | inl i => exact .refl _
  | inr i => exact Relation.EqvGen.rel _ _ (.second _ _ (identity_paired (.inr i)))

private theorem left_lift (d : Diagram n) (u : Endpoint n) :
    StackConnected (identity n) d (outerBoundary u) (secondBoundary u) := by
  cases u with
  | inl i => exact Relation.EqvGen.rel _ _ (.first _ _ (identity_paired (.inl i)))
  | inr i => exact .refl _

/-- Stacking a vertical identity below a diagram preserves exactly its boundary
connectivity. The proof collapses identity strings and explicitly lifts paths. -/
theorem stacked_identity_right (d : Diagram n) (u v : Endpoint n) :
    Stacked d (identity n) u v ↔ d.Connected u v := by
  constructor
  · intro h
    simpa only [collapseRight_outer] using collapseRight_path d h
  · intro h
    rcases h with rfl | h
    · exact .refl _
    exact .trans _ _ _ (right_lift d u)
      (.trans _ _ _ (Relation.EqvGen.rel _ _ (.first _ _ h))
        (.symm _ _ (right_lift d v)))

/-- Stacking a vertical identity above a diagram preserves exactly its boundary
connectivity. This also covers width zero without a nonempty-boundary assumption. -/
theorem stacked_identity_left (d : Diagram n) (u v : Endpoint n) :
    Stacked (identity n) d u v ↔ d.Connected u v := by
  constructor
  · intro h
    simpa only [collapseLeft_outer] using collapseLeft_path d h
  · intro h
    rcases h with rfl | h
    · exact .refl _
    exact .trans _ _ _ (left_lift d u)
      (.trans _ _ _ (Relation.EqvGen.rel _ _ (.second _ _ h))
        (.symm _ _ (left_lift d v)))

end Diagram
end MonoidProduct.Jones
