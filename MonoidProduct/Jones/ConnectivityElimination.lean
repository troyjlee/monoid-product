/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import Mathlib.Logic.Relation

/-!
# Eliminating internal vertices from connectivity graphs

A subgraph may be replaced by its boundary connectivity before attaching
additional edges that only touch that boundary. This preserves exactly the
resulting boundary connectivity, including when the subgraph has closed
internal components. No finiteness or injectivity assumptions are needed.
-/

namespace MonoidProduct.Jones.ConnectivityElimination

variable {α β : Type*} (embed : β → α) (R : α → α → Prop) (E : β → β → Prop)

/-- Add external edges to a full vertex space after embedding their endpoints. -/
def FullEdge (a b : α) : Prop :=
  R a b ∨ ∃ u v, E u v ∧ a = embed u ∧ b = embed v

/-- Replace an internal subgraph by its already-computed boundary connectivity. -/
def ReducedEdge (u v : β) : Prop := R (embed u) (embed v) ∨ E u v

private def Via (a b : α) : Prop :=
  R a b ∨ ∃ u v, R a (embed u) ∧
    Relation.EqvGen (ReducedEdge embed R E) u v ∧ R (embed v) b

private theorem via_equivalence (hR : Equivalence R) : Equivalence (Via embed R E) := by
  refine ⟨fun a => Or.inl (hR.refl a), ?_, ?_⟩
  · intro a b h
    rcases h with h | ⟨u, v, hau, huv, hvb⟩
    · exact Or.inl (hR.symm h)
    · exact Or.inr ⟨v, u, hR.symm hvb, .symm _ _ huv, hR.symm hau⟩
  · intro a b c hab hbc
    rcases hab with hab | ⟨u, v, hau, huv, hvb⟩
    · rcases hbc with hbc | ⟨u, v, hbu, huv, hvc⟩
      · exact Or.inl (hR.trans hab hbc)
      · exact Or.inr ⟨u, v, hR.trans hab hbu, huv, hvc⟩
    · rcases hbc with hbc | ⟨w, z, hbw, hwz, hzc⟩
      · exact Or.inr ⟨u, v, hau, huv, hR.trans hvb hbc⟩
      · exact Or.inr ⟨u, z, hau,
          .trans _ _ _ huv (.trans _ _ _ (.rel _ _ (Or.inl (hR.trans hvb hbw))) hwz), hzc⟩

private theorem full_path_via (hR : Equivalence R) {a b : α}
    (h : Relation.EqvGen (FullEdge embed R E) a b) : Via embed R E a b := by
  induction h with
  | rel a b h =>
    rcases h with h | ⟨u, v, huv, rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨u, v, hR.refl _, .rel _ _ (Or.inr huv), hR.refl _⟩
  | refl => exact (via_equivalence embed R E hR).refl _
  | symm a b _ ih => exact (via_equivalence embed R E hR).symm ih
  | trans a b c _ _ ih₁ ih₂ => exact (via_equivalence embed R E hR).trans ih₁ ih₂

/-- Internal-vertex elimination preserves exactly all boundary connectivity. -/
theorem boundary_connectivity_iff (hR : Equivalence R) (u v : β) :
    Relation.EqvGen (FullEdge embed R E) (embed u) (embed v) ↔
      Relation.EqvGen (ReducedEdge embed R E) u v := by
  constructor
  · intro h
    rcases full_path_via embed R E hR h with h | ⟨a, b, hua, hab, hbv⟩
    · exact .rel _ _ (Or.inl h)
    · exact .trans _ _ _ (.rel _ _ (Or.inl hua))
        (.trans _ _ _ hab (.rel _ _ (Or.inl hbv)))
  · intro h
    induction h with
    | rel a b h =>
      rcases h with h | h
      · exact .rel _ _ (Or.inl h)
      · exact .rel _ _ (Or.inr ⟨a, b, h, rfl, rfl⟩)
    | refl => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end MonoidProduct.Jones.ConnectivityElimination
