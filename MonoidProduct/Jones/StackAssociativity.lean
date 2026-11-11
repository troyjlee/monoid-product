/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.StackPlanarity
import MonoidProduct.Jones.ConnectivityElimination

/-!
# Associativity of concrete Jones stacking

Both bracketings have exactly the connectivity of the same four-row graph.
The internal-vertex elimination theorem justifies replacing either adjacent
pair of diagrams by its proved boundary connectivity. Internal closed
components are retained during the argument and need no separate assumptions.
-/

namespace MonoidProduct.Jones
namespace StackAssociativity
open Diagram ConnectivityElimination

variable {n : ℕ}

private theorem map_path {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (hmap : ∀ a b, R a b → Relation.EqvGen S (f a) (f b))
    {a b : α} (h : Relation.EqvGen R a b) : Relation.EqvGen S (f a) (f b) := by
  induction h with
  | rel a b h => exact hmap a b h
  | refl => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private def extend {α β : Type*} (R : α → α → Prop) : α ⊕ β → α ⊕ β → Prop
  | .inl a, .inl b => R a b
  | .inr a, .inr b => a = b
  | _, _ => False

private theorem extend_equivalence {α β : Type*} {R : α → α → Prop}
    (hR : Equivalence R) : Equivalence (extend R : α ⊕ β → α ⊕ β → Prop) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    cases a with
    | inl a => exact hR.refl a
    | inr a => rfl
  · intro a b h
    cases a <;> cases b
    · exact hR.symm h
    · exact False.elim h
    · exact False.elim h
    · exact h.symm
  · intro a b c hab hbc
    cases a <;> cases b <;> cases c
    · exact hR.trans hab hbc
    · exact False.elim hbc
    · exact False.elim hab
    · exact False.elim hab
    · exact False.elim hab
    · exact False.elim hab
    · exact False.elim hbc
    · exact hab.trans hbc

private inductive Four (n : ℕ)
  | top : Fin n → Four n
  | middle₁ : Fin n → Four n
  | middle₂ : Fin n → Four n
  | bottom : Fin n → Four n

private def leftSub : StackVertex n → Four n
  | .top i => .top i
  | .middle i => .middle₁ i
  | .bottom i => .middle₂ i

private def rightSub : StackVertex n → Four n
  | .top i => .middle₁ i
  | .middle i => .middle₂ i
  | .bottom i => .bottom i

private def leftOuter : StackVertex n → Four n
  | .top i => .top i
  | .middle i => .middle₂ i
  | .bottom i => .bottom i

private def rightOuter : StackVertex n → Four n
  | .top i => .top i
  | .middle i => .middle₁ i
  | .bottom i => .bottom i

private def firstEnd (u : Endpoint n) : Four n := leftSub (firstBoundary u)
private def secondEnd (u : Endpoint n) : Four n := leftSub (secondBoundary u)
private def thirdEnd (u : Endpoint n) : Four n := rightSub (secondBoundary u)

private def outer : Endpoint n → Four n
  | .inl i => .top i
  | .inr i => .bottom i

private theorem rightSub_first (u : Endpoint n) :
    rightSub (firstBoundary u) = secondEnd u := by cases u <;> rfl
private theorem leftOuter_first (u : Endpoint n) :
    leftOuter (firstBoundary u) = leftSub (outerBoundary u) := by cases u <;> rfl
private theorem leftOuter_second (u : Endpoint n) :
    leftOuter (secondBoundary u) = thirdEnd u := by cases u <;> rfl
private theorem rightOuter_first (u : Endpoint n) :
    rightOuter (firstBoundary u) = firstEnd u := by cases u <;> rfl
private theorem rightOuter_second (u : Endpoint n) :
    rightOuter (secondBoundary u) = rightSub (outerBoundary u) := by cases u <;> rfl
private theorem leftOuter_outer (u : Endpoint n) :
    leftOuter (outerBoundary u) = outer u := by cases u <;> rfl
private theorem rightOuter_outer (u : Endpoint n) :
    rightOuter (outerBoundary u) = outer u := by cases u <;> rfl

private inductive TripleEdge (d e f : Diagram n) : Four n → Four n → Prop
  | first (u v : Endpoint n) (h : d.Paired u v) : TripleEdge d e f (firstEnd u) (firstEnd v)
  | second (u v : Endpoint n) (h : e.Paired u v) : TripleEdge d e f (secondEnd u) (secondEnd v)
  | third (u v : Endpoint n) (h : f.Paired u v) : TripleEdge d e f (thirdEnd u) (thirdEnd v)

private abbrev TripleConnected (d e f : Diagram n) := Relation.EqvGen (TripleEdge d e f)

private theorem leftSub_path (d e f : Diagram n) {a b : StackVertex n}
    (h : StackConnected d e a b) : TripleConnected d e f (leftSub a) (leftSub b) := by
  apply map_path leftSub (h := h)
  intro a b h
  cases h with
  | first u v h => exact .rel _ _ (.first u v h)
  | second u v h => exact .rel _ _ (.second u v h)

private theorem rightSub_path (d e f : Diagram n) {a b : StackVertex n}
    (h : StackConnected e f a b) : TripleConnected d e f (rightSub a) (rightSub b) := by
  apply map_path rightSub (h := h)
  intro a b h
  cases h with
  | first u v h =>
    rw [rightSub_first, rightSub_first]
    exact .rel _ _ (.second u v h)
  | second u v h => exact .rel _ _ (.third u v h)

private def splitLeft : Four n → StackVertex n ⊕ Fin n
  | .top i => .inl (.top i)
  | .middle₁ i => .inl (.middle i)
  | .middle₂ i => .inl (.bottom i)
  | .bottom i => .inr i

private def splitRight : Four n → StackVertex n ⊕ Fin n
  | .top i => .inr i
  | .middle₁ i => .inl (.top i)
  | .middle₂ i => .inl (.middle i)
  | .bottom i => .inl (.bottom i)

private def joinLeft : StackVertex n ⊕ Fin n → Four n
  | .inl a => leftSub a
  | .inr i => .bottom i

private def joinRight : StackVertex n ⊕ Fin n → Four n
  | .inl a => rightSub a
  | .inr i => .top i

private theorem join_splitLeft (a : Four n) : joinLeft (splitLeft a) = a := by cases a <;> rfl
private theorem join_splitRight (a : Four n) : joinRight (splitRight a) = a := by cases a <;> rfl
private theorem splitLeft_sub (a : StackVertex n) : splitLeft (leftSub a) = .inl a := by
  cases a <;> rfl
private theorem splitRight_sub (a : StackVertex n) : splitRight (rightSub a) = .inl a := by
  cases a <;> rfl

private def leftRel (d e : Diagram n) (a b : Four n) : Prop :=
  extend (StackConnected d e) (splitLeft a) (splitLeft b)
private def rightRel (e f : Diagram n) (a b : Four n) : Prop :=
  extend (StackConnected e f) (splitRight a) (splitRight b)

private theorem leftRel_equivalence (d e : Diagram n) : Equivalence (leftRel d e) := by
  have h := extend_equivalence (β := Fin n) (Relation.EqvGen.is_equivalence (StackEdge d e))
  exact ⟨fun a => h.refl _, fun h' => h.symm h', fun h₁ h₂ => h.trans h₁ h₂⟩
private theorem rightRel_equivalence (e f : Diagram n) : Equivalence (rightRel e f) := by
  have h := extend_equivalence (β := Fin n) (Relation.EqvGen.is_equivalence (StackEdge e f))
  exact ⟨fun a => h.refl _, fun h' => h.symm h', fun h₁ h₂ => h.trans h₁ h₂⟩

private theorem leftRel_path (d e f : Diagram n) {a b : Four n}
    (h : leftRel d e a b) : TripleConnected d e f a b := by
  have aux : ∀ x y, extend (StackConnected d e) x y →
      TripleConnected d e f (joinLeft x) (joinLeft y) := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact leftSub_path d e f h
      | inr y => exact False.elim h
    | inr x =>
      cases y with
      | inl y => exact False.elim h
      | inr y => cases h; exact .refl _
  simpa only [join_splitLeft] using aux (splitLeft a) (splitLeft b) h

private theorem rightRel_path (d e f : Diagram n) {a b : Four n}
    (h : rightRel e f a b) : TripleConnected d e f a b := by
  have aux : ∀ x y, extend (StackConnected e f) x y →
      TripleConnected d e f (joinRight x) (joinRight y) := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact rightSub_path d e f h
      | inr y => exact False.elim h
    | inr x =>
      cases y with
      | inl y => exact False.elim h
      | inr y => cases h; exact .refl _
  simpa only [join_splitRight] using aux (splitRight a) (splitRight b) h

private inductive LastEdge (f : Diagram n) : StackVertex n → StackVertex n → Prop
  | edge (u v : Endpoint n) (h : f.Paired u v) : LastEdge f (secondBoundary u) (secondBoundary v)
private inductive FirstEdge (d : Diagram n) : StackVertex n → StackVertex n → Prop
  | edge (u v : Endpoint n) (h : d.Paired u v) : FirstEdge d (firstBoundary u) (firstBoundary v)

private theorem full_left_iff (d e f : Diagram n) (a b : Four n) :
    Relation.EqvGen (FullEdge leftOuter (leftRel d e) (LastEdge f)) a b ↔
      TripleConnected d e f a b := by
  constructor
  · apply map_path id
    intro a b h
    rcases h with h | ⟨u, v, h, rfl, rfl⟩
    · exact leftRel_path d e f h
    · cases h with
      | edge u v h =>
        simp only [id_eq, leftOuter_second]
        exact .rel _ _ (.third u v h)
  · apply map_path id
    intro a b h
    cases h with
    | first u v h =>
      apply Relation.EqvGen.rel
      left
      change extend (StackConnected d e) (splitLeft (leftSub (firstBoundary u)))
        (splitLeft (leftSub (firstBoundary v)))
      simp only [splitLeft_sub, extend]
      exact .rel _ _ (.first u v h)
    | second u v h =>
      apply Relation.EqvGen.rel
      left
      change extend (StackConnected d e) (splitLeft (leftSub (secondBoundary u)))
        (splitLeft (leftSub (secondBoundary v)))
      simp only [splitLeft_sub, extend]
      exact .rel _ _ (.second u v h)
    | third u v h =>
      exact .rel _ _ (Or.inr ⟨secondBoundary u, secondBoundary v, .edge u v h,
        (leftOuter_second u).symm, (leftOuter_second v).symm⟩)

private theorem full_right_iff (d e f : Diagram n) (a b : Four n) :
    Relation.EqvGen (FullEdge rightOuter (rightRel e f) (FirstEdge d)) a b ↔
      TripleConnected d e f a b := by
  constructor
  · apply map_path id
    intro a b h
    rcases h with h | ⟨u, v, h, rfl, rfl⟩
    · exact rightRel_path d e f h
    · cases h with
      | edge u v h =>
        simp only [id_eq, rightOuter_first]
        exact .rel _ _ (.first u v h)
  · apply map_path id
    intro a b h
    cases h with
    | first u v h =>
      exact .rel _ _ (Or.inr ⟨firstBoundary u, firstBoundary v, .edge u v h,
        (rightOuter_first u).symm, (rightOuter_first v).symm⟩)
    | second u v h =>
      apply Relation.EqvGen.rel
      left
      change extend (StackConnected e f) (splitRight (secondEnd u)) (splitRight (secondEnd v))
      rw [← rightSub_first, ← rightSub_first]
      simp only [splitRight_sub, extend]
      exact .rel _ _ (.first u v h)
    | third u v h =>
      apply Relation.EqvGen.rel
      left
      change extend (StackConnected e f) (splitRight (rightSub (secondBoundary u)))
        (splitRight (rightSub (secondBoundary v)))
      simp only [splitRight_sub, extend]
      exact .rel _ _ (.second u v h)

private theorem first_product_path (d e f : Diagram n) (u v : Endpoint n)
    (h : Stacked d e u v) : StackConnected (stack d e) f (firstBoundary u) (firstBoundary v) := by
  rcases (stack_connected_iff d e u v).2 h with rfl | h
  · exact .refl _
  · exact .rel _ _ (.first u v h)

private theorem second_product_path (d e f : Diagram n) (u v : Endpoint n)
    (h : Stacked e f u v) : StackConnected d (stack e f) (secondBoundary u) (secondBoundary v) := by
  rcases (stack_connected_iff e f u v).2 h with rfl | h
  · exact .refl _
  · exact .rel _ _ (.second u v h)

private theorem leftRel_reduced_path (d e f : Diagram n) {a b : StackVertex n}
    (h : leftRel d e (leftOuter a) (leftOuter b)) : StackConnected (stack d e) f a b := by
  cases a with
  | top i =>
    cases b with
    | top j => exact first_product_path d e f (.inl i) (.inl j) h
    | middle j => exact first_product_path d e f (.inl i) (.inr j) h
    | bottom j => exact False.elim h
  | middle i =>
    cases b with
    | top j => exact first_product_path d e f (.inr i) (.inl j) h
    | middle j => exact first_product_path d e f (.inr i) (.inr j) h
    | bottom j => exact False.elim h
  | bottom i =>
    cases b with
    | top j => exact False.elim h
    | middle j => exact False.elim h
    | bottom j => cases h; exact .refl _

private theorem rightRel_reduced_path (d e f : Diagram n) {a b : StackVertex n}
    (h : rightRel e f (rightOuter a) (rightOuter b)) : StackConnected d (stack e f) a b := by
  cases a with
  | top i =>
    cases b with
    | top j => cases h; exact .refl _
    | middle j => exact False.elim h
    | bottom j => exact False.elim h
  | middle i =>
    cases b with
    | top j => exact False.elim h
    | middle j => exact second_product_path d e f (.inl i) (.inl j) h
    | bottom j => exact second_product_path d e f (.inl i) (.inr j) h
  | bottom i =>
    cases b with
    | top j => exact False.elim h
    | middle j => exact second_product_path d e f (.inr i) (.inl j) h
    | bottom j => exact second_product_path d e f (.inr i) (.inr j) h

private theorem reduced_left_iff (d e f : Diagram n) (a b : StackVertex n) :
    Relation.EqvGen (ReducedEdge leftOuter (leftRel d e) (LastEdge f)) a b ↔
      StackConnected (stack d e) f a b := by
  constructor
  · apply map_path id
    intro a b h
    rcases h with h | h
    · exact leftRel_reduced_path d e f h
    · cases h with
      | edge u v h => exact .rel _ _ (.second u v h)
  · apply map_path id
    intro a b h
    cases h with
    | first u v h =>
      apply Relation.EqvGen.rel
      left
      simp only [id_eq, leftOuter_first, leftRel, splitLeft_sub, extend]
      exact (stack_connected_iff d e u v).1 (Or.inr h)
    | second u v h => exact .rel _ _ (Or.inr (.edge u v h))

private theorem reduced_right_iff (d e f : Diagram n) (a b : StackVertex n) :
    Relation.EqvGen (ReducedEdge rightOuter (rightRel e f) (FirstEdge d)) a b ↔
      StackConnected d (stack e f) a b := by
  constructor
  · apply map_path id
    intro a b h
    rcases h with h | h
    · exact rightRel_reduced_path d e f h
    · cases h with
      | edge u v h => exact .rel _ _ (.first u v h)
  · apply map_path id
    intro a b h
    cases h with
    | first u v h => exact .rel _ _ (Or.inr (.edge u v h))
    | second u v h =>
      apply Relation.EqvGen.rel
      left
      simp only [id_eq, rightOuter_second, rightRel, splitRight_sub, extend]
      exact (stack_connected_iff e f u v).1 (Or.inr h)

private theorem left_bracketing (d e f : Diagram n) (u v : Endpoint n) :
    Stacked (stack d e) f u v ↔ TripleConnected d e f (outer u) (outer v) := by
  have h := (reduced_left_iff d e f (outerBoundary u) (outerBoundary v)).symm.trans
    ((boundary_connectivity_iff leftOuter (leftRel d e) (LastEdge f)
      (leftRel_equivalence d e) (outerBoundary u) (outerBoundary v)).symm.trans
        (full_left_iff d e f _ _))
  simpa only [leftOuter_outer, Stacked] using h

private theorem right_bracketing (d e f : Diagram n) (u v : Endpoint n) :
    Stacked d (stack e f) u v ↔ TripleConnected d e f (outer u) (outer v) := by
  have h := (reduced_right_iff d e f (outerBoundary u) (outerBoundary v)).symm.trans
    ((boundary_connectivity_iff rightOuter (rightRel e f) (FirstEdge d)
      (rightRel_equivalence e f) (outerBoundary u) (outerBoundary v)).symm.trans
        (full_right_iff d e f _ _))
  simpa only [rightOuter_outer, Stacked] using h

end StackAssociativity

namespace Diagram
variable {n : ℕ}

/-- Stacking is associative: both bracketings have precisely the connectivity
of the same three diagrams glued into a four-row graph. -/
theorem stack_assoc (d e f : Diagram n) : stack (stack d e) f = stack d (stack e f) := by
  apply eq_of_connected_iff
  intro u v
  exact (stack_connected_iff (stack d e) f u v).trans
    ((StackAssociativity.left_bracketing d e f u v).trans
      ((StackAssociativity.right_bracketing d e f u v).symm.trans
        (stack_connected_iff d (stack e f) u v).symm))

/-- The concrete finite Jones monoid. Multiplication is the proved planar
stacking construction, and the identity is the vertical pairing. -/
noncomputable instance : Monoid (Diagram n) where
  mul := stack
  one := identity n
  mul_assoc := stack_assoc
  one_mul := stack_identity_left
  mul_one := stack_identity_right

/-- Jones multiplication is the concrete stack operation. -/
theorem mul_eq_stack (d e : Diagram n) : d * e = stack d e := rfl

/-- The Jones monoid identity is the concrete vertical pairing. -/
theorem one_eq_identity : (1 : Diagram n) = identity n := rfl

end Diagram
end MonoidProduct.Jones
