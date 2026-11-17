/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.Labelled.Stack

/-!
# The labelled Jones monoid

* **Associativity** (`mul_assoc'`). Both bracketings of `D * E * F` are read in the three-factor
  stack, whose vertices are the endpoints of `D`, `E` and `F`, with the gluing of `D` to `E` and
  of `E` to `F`. A string of `D * E` is the walk of the `D`–`E` part, so the walk of
  `(D * E) * F` from an outer vertex is a walk of the three-factor stack with the same word
  (`Walk.contract`, contracting the `D`–`E` gluing); symmetrically for `D * (E * F)`,
  contracting the `E`–`F` gluing. Walks are deterministic, so the labels agree.
* `LabelledJones S m` is a monoid; `frame : LabelledJones S m →* Diagram m` is a surjective
  homomorphism, and `labelledProduct U` is Auinger's `S Ⓛ U` for a submonoid `U ≤ J_m`.
-/

namespace MonoidProduct.Jones.Labelled

open Function Diagram

variable {S : Type*} {m : ℕ} [Monoid S] [StarMul S]

/-! ### The three-factor stack -/

/-- Vertices of a three-diagram stack: the endpoints of the upper, middle and lower diagrams. -/
private abbrev Tripled (m : ℕ) := Endpoint m ⊕ Endpoint m ⊕ Endpoint m

/-- Follow a string of one of the three diagrams. -/
private noncomputable def strings₃ (d e f : Diagram m) : Tripled m → Tripled m
  | .inl u => .inl (d.rowMate u)
  | .inr (.inl u) => .inr (.inl (e.rowMate u))
  | .inr (.inr u) => .inr (.inr (f.rowMate u))

/-- Glue the bottom row of the upper diagram to the top row of the middle one. -/
private def glueUpper : Tripled m → Tripled m
  | .inl (.inl i) => .inl (.inl i)
  | .inl (.inr i) => .inr (.inl (.inl i))
  | .inr (.inl (.inl i)) => .inl (.inr i)
  | .inr (.inl (.inr i)) => .inr (.inl (.inr i))
  | .inr (.inr u) => .inr (.inr u)

/-- Glue the bottom row of the middle diagram to the top row of the lower one. -/
private def glueLower : Tripled m → Tripled m
  | .inl u => .inl u
  | .inr (.inl (.inl i)) => .inr (.inl (.inl i))
  | .inr (.inl (.inr i)) => .inr (.inr (.inl i))
  | .inr (.inr (.inl i)) => .inr (.inl (.inr i))
  | .inr (.inr (.inr i)) => .inr (.inr (.inr i))

/-- Both gluings of the three-diagram stack; the outer rows are fixed. -/
private def glueAll : Tripled m → Tripled m
  | .inl (.inl i) => .inl (.inl i)
  | .inl (.inr i) => .inr (.inl (.inl i))
  | .inr (.inl (.inl i)) => .inl (.inr i)
  | .inr (.inl (.inr i)) => .inr (.inr (.inl i))
  | .inr (.inr (.inl i)) => .inr (.inl (.inr i))
  | .inr (.inr (.inr i)) => .inr (.inr (.inr i))

/-- The labels of the strings of the three-diagram stack. -/
private def label₃ (D E F : LabelledJones S m) : Tripled m → S
  | .inl u => D.rowLabel u
  | .inr (.inl u) => E.rowLabel u
  | .inr (.inr u) => F.rowLabel u

/-- The stack of `D * E` over `F` inside the three-diagram stack. -/
private def embedLeft : Doubled m → Tripled m
  | .inl (.inl i) => .inl (.inl i)
  | .inl (.inr i) => .inr (.inl (.inr i))
  | .inr u => .inr (.inr u)

/-- The stack of `D` over `E * F` inside the three-diagram stack. -/
private def embedRight : Doubled m → Tripled m
  | .inl u => .inl u
  | .inr (.inl i) => .inr (.inl (.inl i))
  | .inr (.inr i) => .inr (.inr (.inr i))

/-- The stack of `D` over `E` inside the three-diagram stack. -/
private def liftUpper : Doubled m → Tripled m
  | .inl u => .inl u
  | .inr u => .inr (.inl u)

/-- The stack of `E` over `F` inside the three-diagram stack. -/
private def liftLower : Doubled m → Tripled m
  | .inl u => .inr (.inl u)
  | .inr u => .inr (.inr u)

private theorem glueAll_of_glueUpper_ne (a : Tripled m) (h : glueUpper a ≠ a) :
    glueAll a = glueUpper a := by
  rcases a with (i | i) | (i | i) | (i | i) <;> first | rfl | exact absurd rfl h

private theorem glueAll_of_glueUpper_eq (a : Tripled m) (h : glueUpper a = a) :
    glueAll a = glueLower a := by
  rcases a with (i | i) | (i | i) | (i | i) <;> first | rfl | simp [glueUpper] at h

private theorem glueAll_of_glueLower_ne (a : Tripled m) (h : glueLower a ≠ a) :
    glueAll a = glueLower a := by
  rcases a with (i | i) | (i | i) | (i | i) <;> first | rfl | exact absurd rfl h

private theorem glueAll_of_glueLower_eq (a : Tripled m) (h : glueLower a = a) :
    glueAll a = glueUpper a := by
  rcases a with (i | i) | (i | i) | (i | i) <;> first | rfl | simp [glueLower] at h

private theorem embedLeft_injective : Injective (@embedLeft m) := by
  rintro ((i | i) | u) ((j | j) | v) h <;> simp_all [embedLeft]

private theorem embedRight_injective : Injective (@embedRight m) := by
  rintro (u | (i | i)) (v | (j | j)) h <;> simp_all [embedRight]

private theorem liftUpper_injective : Injective (@liftUpper m) := by
  rintro (u | u) (v | v) h <;> simp_all [liftUpper]

private theorem liftLower_injective : Injective (@liftLower m) := by
  rintro (u | u) (v | v) h <;> simp_all [liftLower]

private theorem embedLeft_glue (b : Doubled m) : embedLeft (glue b) = glueLower (embedLeft b) := by
  rcases b with (i | i) | (i | i) <;> rfl

private theorem embedRight_glue (b : Doubled m) :
    embedRight (glue b) = glueUpper (embedRight b) := by
  rcases b with (i | i) | (i | i) <;> rfl

private theorem liftUpper_glue (b : Doubled m) : liftUpper (glue b) = glueUpper (liftUpper b) := by
  rcases b with (i | i) | (i | i) <;> rfl

private theorem liftLower_glue (b : Doubled m) : liftLower (glue b) = glueLower (liftLower b) := by
  rcases b with (i | i) | (i | i) <;> rfl

private theorem liftUpper_outer (u : Endpoint m) : liftUpper (outer u) = embedLeft (.inl u) := by
  rcases u with i | i <;> rfl

private theorem liftLower_outer (u : Endpoint m) : liftLower (outer u) = embedRight (.inr u) := by
  rcases u with i | i <;> rfl

private theorem embedLeft_outer (u : Endpoint m) : embedLeft (outer u) = embedRight (outer u) := by
  rcases u with i | i <;> rfl

/-- The walk of `(D * E) * F` is a walk of the three-diagram stack with the same word. -/
private theorem walk_left (D E F : LabelledJones S m) {b c : Doubled m} {w : S}
    (h : Walk (strings (D * E).diagram F.diagram) glue (edgeLabel (D * E) F) b w c) :
    Walk (strings₃ D.diagram E.diagram F.diagram) glueAll (label₃ D E F) (embedLeft b) w
      (embedLeft c) := by
  refine Walk.contract glueAll_of_glueUpper_ne glueAll_of_glueUpper_eq embedLeft_injective
    embedLeft_glue (fun b => ?_) h
  rcases b with u | u
  · have hw := (walk_productLabel D E u).map (t := glueUpper)
      (s := strings₃ D.diagram E.diagram F.diagram) (ℓ := label₃ D E F) liftUpper_injective
      (fun b => by rcases b with u | u <;> rfl) liftUpper_glue
      (fun b => by rcases b with u | u <;> rfl)
    rw [liftUpper_outer, liftUpper_outer] at hw
    change Walk _ _ _ _ (productLabel D E (boundary u))
      (embedLeft (.inl ((D.diagram * E.diagram).rowMate u)))
    rw [rowMate_mul]
    exact hw
  · exact Walk.last rfl

/-- The walk of `D * (E * F)` is a walk of the three-diagram stack with the same word. -/
private theorem walk_right (D E F : LabelledJones S m) {b c : Doubled m} {w : S}
    (h : Walk (strings D.diagram (E * F).diagram) glue (edgeLabel D (E * F)) b w c) :
    Walk (strings₃ D.diagram E.diagram F.diagram) glueAll (label₃ D E F) (embedRight b) w
      (embedRight c) := by
  refine Walk.contract glueAll_of_glueLower_ne glueAll_of_glueLower_eq embedRight_injective
    embedRight_glue (fun b => ?_) h
  rcases b with u | u
  · exact Walk.last rfl
  · have hw := (walk_productLabel E F u).map (t := glueLower)
      (s := strings₃ D.diagram E.diagram F.diagram) (ℓ := label₃ D E F) liftLower_injective
      (fun b => by rcases b with u | u <;> rfl) liftLower_glue
      (fun b => by rcases b with u | u <;> rfl)
    rw [liftLower_outer, liftLower_outer] at hw
    change Walk _ _ _ _ (productLabel E F (boundary u))
      (embedRight (.inr ((E.diagram * F.diagram).rowMate u)))
    rw [rowMate_mul]
    exact hw

/-- **Associativity of the labelled product.** -/
theorem mul_assoc' (D E F : LabelledJones S m) : D * E * F = D * (E * F) := by
  ext1
  · exact mul_assoc D.diagram E.diagram F.diagram
  · funext v
    obtain ⟨u, rfl⟩ := boundary_surjective v
    have hL := walk_left D E F (walk_productLabel (D * E) F u)
    have hR := walk_right D E F (walk_productLabel D (E * F) u)
    rw [embedLeft_outer] at hL
    rw [mul_label, mul_label]
    exact (hL.unique hR).1

/-- The labelled Jones monoid. -/
noncomputable instance : Monoid (LabelledJones S m) where
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'

/-- **The frame homomorphism**: forget the labels. -/
noncomputable def frame : LabelledJones S m →* Diagram m where
  toFun D := D.diagram
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem frame_apply (D : LabelledJones S m) : frame D = D.diagram := rfl

theorem frame_surjective : Surjective (frame : LabelledJones S m →* Diagram m) :=
  fun d => ⟨LabelledJones.ofDiagram d, rfl⟩

/-- Auinger's labelled product `S Ⓛ U` over a submonoid `U` of the Jones monoid. -/
noncomputable def labelledProduct (U : Submonoid (Diagram m)) :
    Submonoid (LabelledJones S m) :=
  U.comap frame

theorem mem_labelledProduct (U : Submonoid (Diagram m)) (D : LabelledJones S m) :
    D ∈ labelledProduct U ↔ D.diagram ∈ U := Iff.rfl

end MonoidProduct.Jones.Labelled
