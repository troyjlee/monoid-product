/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.Stacking
import MonoidProduct.Jones.AlternatingMatching

/-!
# Matching closure of concrete Jones stacking

A doubled boundary keeps the two copies of the middle row separate. Strings
form one fixed-point-free involution; gluing forms another involution whose
fixed points are exactly the external endpoints. The finite alternating-path
theorem supplies a unique partner for every external endpoint. Explicit path
maps identify this graph with the three-row graph from `Stacking.lean`.

The resulting `stackMate` is a fixed-point-free involution and exactly
represents stacked connectivity. Its noncrossing property is still needed
before constructing a `Diagram`-valued product.
-/

namespace MonoidProduct.Jones
namespace Diagram

variable {n : ℕ}

/-- The equivalence between physical row labels and cyclic boundary indices. -/
noncomputable def boundaryEquiv : Endpoint n ≃ Fin (2 * n) :=
  Equiv.ofBijective boundary ⟨boundary_injective, boundary_surjective⟩

/-- The actual mate of an endpoint, expressed in physical row labels. -/
noncomputable def rowMate (d : Diagram n) (u : Endpoint n) : Endpoint n :=
  boundaryEquiv.symm (d.mate (boundary u))

/-- Relabelling a mate recovers the original concrete boundary pairing. -/
theorem boundary_rowMate (d : Diagram n) (u : Endpoint n) :
    boundary (d.rowMate u) = d.mate (boundary u) :=
  boundaryEquiv.apply_symm_apply _

/-- Row-labelled mates can be characterized directly by the original strings. -/
theorem rowMate_eq_iff_paired (d : Diagram n) (u v : Endpoint n) :
    d.rowMate u = v ↔ d.Paired u v := by
  constructor
  · intro h
    have hb := d.boundary_rowMate u
    rw [h] at hb
    exact hb.symm
  · intro h
    apply boundary_injective
    exact (d.boundary_rowMate u).trans h

/-- Relabelling preserves the involution law. -/
theorem rowMate_involutive (d : Diagram n) : Function.Involutive d.rowMate := by
  intro u
  apply boundary_injective
  rw [boundary_rowMate, boundary_rowMate, d.involutive]

/-- No endpoint becomes its own mate under row relabelling. -/
theorem rowMate_no_fixed (d : Diagram n) (u : Endpoint n) : d.rowMate u ≠ u := by
  intro h
  exact d.no_fixed (boundary u) ((d.rowMate_eq_iff_paired u u).1 h)

private abbrev Doubled (n : ℕ) := Endpoint n ⊕ Endpoint n

private noncomputable def stringSwap (d e : Diagram n) : Doubled n → Doubled n
  | .inl u => .inl (d.rowMate u)
  | .inr u => .inr (e.rowMate u)

private def glueSwap : Doubled n → Doubled n
  | .inl (.inl i) => .inl (.inl i)
  | .inl (.inr i) => .inr (.inl i)
  | .inr (.inl i) => .inl (.inr i)
  | .inr (.inr i) => .inr (.inr i)

private def external : Endpoint n → Doubled n
  | .inl i => .inl (.inl i)
  | .inr i => .inr (.inr i)

private theorem external_injective : Function.Injective (@external n) := by
  intro u v h
  cases u <;> cases v <;> simp_all [external]

private theorem stringSwap_involutive (d e : Diagram n) :
    Function.Involutive (stringSwap d e) := by
  intro a
  cases a with
  | inl u => exact congrArg Sum.inl (d.rowMate_involutive u)
  | inr u => exact congrArg Sum.inr (e.rowMate_involutive u)

private theorem stringSwap_no_fixed (d e : Diagram n) (a : Doubled n) :
    stringSwap d e a ≠ a := by
  cases a with
  | inl u => exact fun h => d.rowMate_no_fixed u (Sum.inl.inj h)
  | inr u => exact fun h => e.rowMate_no_fixed u (Sum.inr.inj h)

private theorem glueSwap_involutive : Function.Involutive (@glueSwap n) := by
  intro a
  rcases a with (i | i) | (i | i) <;> rfl

private theorem external_fixed (u : Endpoint n) : glueSwap (external u) = external u := by
  cases u <;> rfl

private theorem fixed_is_external {a : Doubled n} (h : glueSwap a = a) :
    ∃ u : Endpoint n, external u = a := by
  rcases a with (i | i) | (i | i)
  · exact ⟨.inl i, rfl⟩
  · cases h
  · cases h
  · exact ⟨.inr i, rfl⟩

private def project : Doubled n → StackVertex n
  | .inl u => firstBoundary u
  | .inr u => secondBoundary u

private def lift : StackVertex n → Doubled n
  | .top i => .inl (.inl i)
  | .middle i => .inl (.inr i)
  | .bottom i => .inr (.inr i)

private theorem project_external (u : Endpoint n) : project (external u) = outerBoundary u := by
  cases u <;> rfl

private theorem lift_outer (u : Endpoint n) : lift (outerBoundary u) = external u := by
  cases u <;> rfl

private theorem project_glue (a : Doubled n) : project (glueSwap a) = project a := by
  rcases a with (i | i) | (i | i) <;> rfl

private abbrev DoubledConnected (d e : Diagram n) :=
  AlternatingMatching.Connected (stringSwap d e) glueSwap

private theorem project_string (d e : Diagram n) (a : Doubled n) :
    StackConnected d e (project a) (project (stringSwap d e a)) := by
  cases a with
  | inl u => exact .rel _ _ (.first _ _ ((d.rowMate_eq_iff_paired _ _).1 rfl))
  | inr u => exact .rel _ _ (.second _ _ ((e.rowMate_eq_iff_paired _ _).1 rfl))

private theorem project_path (d e : Diagram n) {a b : Doubled n}
    (h : DoubledConnected d e a b) : StackConnected d e (project a) (project b) := by
  induction h with
  | rel a b h =>
    rcases h with h | h
    · subst b
      exact project_string d e a
    · subst b
      rw [project_glue]
      exact .refl _
  | refl => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private theorem lift_project (d e : Diagram n) (a : Doubled n) :
    DoubledConnected d e (lift (project a)) a := by
  rcases a with (i | i) | (i | i)
  · exact .refl _
  · exact .refl _
  · exact .rel _ _ (Or.inr rfl)
  · exact .refl _

private theorem lift_doubled_path (d e : Diagram n) {a b : Doubled n}
    (h : DoubledConnected d e a b) :
    DoubledConnected d e (lift (project a)) (lift (project b)) :=
  .trans _ _ _ (lift_project d e a) (.trans _ _ _ h (.symm _ _ (lift_project d e b)))

private theorem lift_path (d e : Diagram n) {a b : StackVertex n}
    (h : StackConnected d e a b) : DoubledConnected d e (lift a) (lift b) := by
  induction h with
  | rel a b h =>
    cases h with
    | first u v h =>
      apply lift_doubled_path d e (a := .inl u) (b := .inl v)
      exact .rel _ _ (Or.inl (congrArg Sum.inl ((d.rowMate_eq_iff_paired u v).2 h)))
    | second u v h =>
      apply lift_doubled_path d e (a := .inr u) (b := .inr v)
      exact .rel _ _ (Or.inl (congrArg Sum.inr ((e.rowMate_eq_iff_paired u v).2 h)))
  | refl => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private theorem stacked_iff_doubled (d e : Diagram n) (u v : Endpoint n) :
    Stacked d e u v ↔ DoubledConnected d e (external u) (external v) := by
  constructor
  · intro h
    simpa only [lift_outer] using lift_path d e h
  · intro h
    simpa only [project_external, Stacked] using project_path d e h

/-- Every external endpoint of an arbitrary two-diagram stack has exactly one
distinct external endpoint connected to it. No acyclicity assumption is made. -/
theorem existsUnique_stacked_partner (d e : Diagram n) (u : Endpoint n) :
    ∃! v, v ≠ u ∧ Stacked d e u v := by
  obtain ⟨a, ha, huniq⟩ := AlternatingMatching.existsUnique_boundary_partner
    (stringSwap d e) glueSwap (stringSwap_involutive d e) glueSwap_involutive
    (stringSwap_no_fixed d e) (external u) (external_fixed u)
  obtain ⟨v, rfl⟩ := fixed_is_external ha.2.1
  refine ⟨v, ⟨?_, (stacked_iff_doubled d e u v).2 ha.2.2⟩, ?_⟩
  · intro h
    exact ha.1 (congrArg external h)
  · intro w hw
    apply external_injective
    apply huniq
    refine ⟨?_, external_fixed w, (stacked_iff_doubled d e u w).1 hw.2⟩
    intro h
    exact hw.1 (external_injective h)

/-- The uniquely determined external mate of an arbitrary stack. Its definition
uses the proved finite-path theorem, not a supplied matching-closure hypothesis. -/
noncomputable def stackMate (d e : Diagram n) (u : Endpoint n) : Endpoint n :=
  Classical.choose (existsUnique_stacked_partner d e u)

/-- The extracted stacked mate is connected to its source. -/
theorem stackMate_connected (d e : Diagram n) (u : Endpoint n) :
    Stacked d e u (stackMate d e u) :=
  (Classical.choose_spec (existsUnique_stacked_partner d e u)).1.2

/-- The extracted stacked mate is always a distinct endpoint. -/
theorem stackMate_no_fixed (d e : Diagram n) (u : Endpoint n) : stackMate d e u ≠ u :=
  (Classical.choose_spec (existsUnique_stacked_partner d e u)).1.1

/-- Every distinct connected external endpoint is the extracted mate. -/
theorem eq_stackMate_of_stacked (d e : Diagram n) {u v : Endpoint n}
    (hne : v ≠ u) (h : Stacked d e u v) : v = stackMate d e u :=
  (Classical.choose_spec (existsUnique_stacked_partner d e u)).2 v ⟨hne, h⟩

/-- The extracted external pairing is an involution. -/
theorem stackMate_involutive (d e : Diagram n) : Function.Involutive (stackMate d e) := by
  intro u
  exact (eq_stackMate_of_stacked d e (Ne.symm (stackMate_no_fixed d e u))
    ((stacked_equivalence d e).symm (stackMate_connected d e u))).symm

/-- Stacked connectivity contains exactly the trivial connection and the unique
nontrivial mate. Thus every external component has precisely two vertices. -/
theorem stacked_iff_eq_or_stackMate (d e : Diagram n) (u v : Endpoint n) :
    Stacked d e u v ↔ u = v ∨ stackMate d e u = v := by
  constructor
  · intro h
    by_cases heq : u = v
    · exact Or.inl heq
    · exact Or.inr (eq_stackMate_of_stacked d e (Ne.symm heq) h).symm
  · rintro (rfl | h)
    · exact .refl _
    · rw [← h]
      exact stackMate_connected d e u

/-- The matching extracted from right-identity stacking is the original mate. -/
theorem stackMate_identity_right (d : Diagram n) (u : Endpoint n) :
    stackMate d (identity n) u = d.rowMate u := by
  symm
  apply eq_stackMate_of_stacked d (identity n) (d.rowMate_no_fixed u)
  rw [stacked_identity_right]
  exact Or.inr ((d.rowMate_eq_iff_paired _ _).1 rfl)

/-- The matching extracted from left-identity stacking is the original mate. -/
theorem stackMate_identity_left (d : Diagram n) (u : Endpoint n) :
    stackMate (identity n) d u = d.rowMate u := by
  symm
  apply eq_stackMate_of_stacked (identity n) d (d.rowMate_no_fixed u)
  rw [stacked_identity_left]
  exact Or.inr ((d.rowMate_eq_iff_paired _ _).1 rfl)


private theorem boundary_symm (v : Fin (2 * n)) :
    boundary (boundaryEquiv.symm v) = v := boundaryEquiv.apply_symm_apply v

private theorem symm_boundary (u : Endpoint n) :
    boundaryEquiv.symm (boundary u) = u := boundaryEquiv.symm_apply_apply u

/-- The actual cyclic-boundary mate map extracted from a two-diagram stack.
Only the noncrossing proof remains before this map can form a `Diagram`. -/
noncomputable def stackBoundaryMate (d e : Diagram n) (v : Fin (2 * n)) : Fin (2 * n) :=
  boundary (stackMate d e (boundaryEquiv.symm v))

/-- The cyclic-boundary stacked mate map is an involution. -/
theorem stackBoundaryMate_involutive (d e : Diagram n) :
    Function.Involutive (stackBoundaryMate d e) := by
  intro v
  rw [stackBoundaryMate, stackBoundaryMate, symm_boundary,
    stackMate_involutive, boundary_symm]

/-- The cyclic-boundary stacked mate map has no fixed points. -/
theorem stackBoundaryMate_no_fixed (d e : Diagram n) (v : Fin (2 * n)) :
    stackBoundaryMate d e v ≠ v := by
  intro h
  have hh := congrArg boundaryEquiv.symm h
  simp only [stackBoundaryMate, symm_boundary] at hh
  exact stackMate_no_fixed d e _ hh

/-- The boundary-indexed map represents the same physical-row matching. -/
theorem stackBoundaryMate_boundary (d e : Diagram n) (u : Endpoint n) :
    stackBoundaryMate d e (boundary u) = boundary (stackMate d e u) := by
  simp only [stackBoundaryMate, symm_boundary]

/-- Right-identity stacking recovers the original cyclic-boundary mate map. -/
theorem stackBoundaryMate_identity_right (d : Diagram n) :
    stackBoundaryMate d (identity n) = d.mate := by
  funext v
  rw [stackBoundaryMate, stackMate_identity_right, boundary_rowMate, boundary_symm]

/-- Left-identity stacking recovers the original cyclic-boundary mate map. -/
theorem stackBoundaryMate_identity_left (d : Diagram n) :
    stackBoundaryMate (identity n) d = d.mate := by
  funext v
  rw [stackBoundaryMate, stackMate_identity_left, boundary_rowMate, boundary_symm]

end Diagram
end MonoidProduct.Jones
