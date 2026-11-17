/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.Labelled.Monoid

/-!
# Regression checks for labelled Jones diagrams

Concrete products of labelled Jones diagrams, generic in the label monoid: `S` is any monoid
with an involution `star`, with no commutativity and no relation `a * star a = 1`. A width-`m`
diagram has boundary positions `upper i = i` and `lower i = 2m - 1 - i`; a label vector lists
the labels in this cyclic order. Product labels are computed from explicit walks of the stack
(`mul_label_eq_of_walk`).

The first two checks are the two label expressions of Figure 6 in Auinger (Forum Math. 26
(2014), p. 10), transcribed to physical top and bottom rows.

* `cup_label`: the identity frame of width 2 with labels `a`, `b` on top of a frame with an
  upper and a lower cup, the upper cup labelled `x`. The upper cup of the product reads
  `a * x * star b`: the second string of the upper factor is traversed backwards.
  `cup_label_reverse` reads it from the other end, and `cup_label_lower` checks that the lower
  cup keeps its label.
* `through_label`: width 3. The through string of the product from the upper left corner meets the
  middle row three times and reads `c * star y * e * z`, reading the upper cup of the lower
  factor backwards; `through_label_reverse` reads it from the bottom, and `through_label_cups`
  checks the outer cups.
* `loop_discarded`: two cup frames of width 2. The product keeps the outer cup labels; the closed
  middle loop is discarded together with its labels.
* `frame_mul`, `idLab_one`: the frame homomorphism, and the identity with labels `1` is the unit.
-/

namespace MonoidProduct.Jones.Labelled.Checks

open Diagram

section Walks

variable {α S : Type*} [Monoid S] {s t : α → α} {ℓ : α → S}

/-- A walk step, with the far endpoint `c` of the first string named explicitly. -/
theorem walk_step {a c b : α} {w : S} (hs : s a = c) (ht : t c ≠ c)
    (hw : Walk s t ℓ (t c) w b) : Walk s t ℓ a (ℓ a * w) b := by
  subst hs
  exact Walk.cons ht hw

/-- The last string of a walk, with its external endpoint `c` named explicitly. -/
theorem walk_last {a c : α} (hs : s a = c) (ht : t c = c) : Walk s t ℓ a (ℓ a) c := by
  subst hs
  exact Walk.last ht

variable {m : ℕ} {d e : Diagram m} {u v : Endpoint m}

/-- A string of the upper factor of a stack, from a decidable pairing. -/
theorem strings_inl_of_paired (h : d.Paired u v) : strings d e (.inl u) = .inl v :=
  congrArg Sum.inl ((rowMate_eq_iff_paired d u v).2 h)

/-- A string of the lower factor of a stack, from a decidable pairing. -/
theorem strings_inr_of_paired (h : e.Paired u v) : strings d e (.inr u) = .inr v :=
  congrArg Sum.inr ((rowMate_eq_iff_paired e u v).2 h)

end Walks

/-! ### Frames -/

/-- Width 2: an upper cup and a lower cup. -/
def cupFrame : Diagram 2 where
  mate := (![1, 0, 3, 2] : Fin 4 → Fin 4)
  involutive := by intro v; revert v; decide
  no_fixed := by decide
  noncrossing := by decide

/-- Width 3, upper factor of `through_label`: a through string `upper 0 – lower 0`, an upper cup
`(1, 2)` and a lower cup `(1, 2)`. -/
def throughFrameD : Diagram 3 where
  mate := (![5, 2, 1, 4, 3, 0] : Fin 6 → Fin 6)
  involutive := by intro v; revert v; decide
  no_fixed := by decide
  noncrossing := by decide

/-- Width 3, lower factor of `through_label`: an upper cup `(0, 1)`, a through string
`upper 2 – lower 0` and a lower cup `(1, 2)`. -/
def throughFrameE : Diagram 3 where
  mate := (![1, 0, 5, 4, 3, 2] : Fin 6 → Fin 6)
  involutive := by intro v; revert v; decide
  no_fixed := by decide
  noncrossing := by decide

/-! ### Labelled diagrams -/

variable {S : Type*} [Monoid S] [StarMul S]

/-- The identity frame of width 2, labelled `a` from `upper 0` to `lower 0` and `b` from
`upper 1` to `lower 1`. -/
def idLab (a b : S) : LabelledJones S 2 where
  diagram := identity 2
  label := (![a, b, star b, star a] : Fin 4 → S)
  label_mate := by
    intro v
    fin_cases v <;> first | rfl | exact (star_star _).symm

/-- The cup frame of width 2, the upper cup labelled `x` from `upper 0` to `upper 1` and the
lower cup labelled `g` from `lower 0` to `lower 1`. -/
def cupLab (x g : S) : LabelledJones S 2 where
  diagram := cupFrame
  label := (![x, star x, star g, g] : Fin 4 → S)
  label_mate := by
    intro v
    fin_cases v <;> first | rfl | exact (star_star _).symm

/-- The upper factor of `through_label`: the through string labelled `c` from `upper 0`, the
upper cup labelled `p` from `upper 1` and the lower cup labelled `e` from `lower 1`. -/
def throughLabD (c e p : S) : LabelledJones S 3 where
  diagram := throughFrameD
  label := (![c, p, star p, star e, e, star c] : Fin 6 → S)
  label_mate := by
    intro v
    fin_cases v <;> first | rfl | exact (star_star _).symm

/-- The lower factor of `through_label`: the upper cup labelled `y` from `upper 1` (so
`upper 0` reads `star y`), the through string labelled `z` from `upper 2` and the lower cup
labelled `q` from `lower 1`. -/
def throughLabE (y z q : S) : LabelledJones S 3 where
  diagram := throughFrameE
  label := (![star y, y, z, star q, q, star z] : Fin 6 → S)
  label_mate := by
    intro v
    fin_cases v <;> first | rfl | exact (star_star _).symm

/-! ### Figure 6, first label -/

/-- **Figure 6, first label**: the upper cup of the product reads `a`, then `x`, then `b`
backwards. -/
theorem cup_label (a b x g : S) :
    (idLab a b * cupLab x g).label (upper 0) = a * x * star b := by
  rw [mul_assoc]
  exact mul_label_eq_of_walk (idLab a b) (cupLab x g) (u := .inl 0)
    (walk_step (strings_inl_of_paired (by decide : (identity 2).Paired (.inl 0) (.inr 0)))
      (by decide)
      (walk_step (strings_inr_of_paired (by decide : cupFrame.Paired (.inl 0) (.inl 1)))
        (by decide)
        (walk_last (strings_inl_of_paired (by decide : (identity 2).Paired (.inr 1) (.inl 1)))
          (by decide))))

/-- The same string read from `upper 1` gives the involuted word. -/
theorem cup_label_reverse (a b x g : S) :
    (idLab a b * cupLab x g).label (upper 1) = b * star x * star a := by
  rw [mul_assoc]
  exact mul_label_eq_of_walk (idLab a b) (cupLab x g) (u := .inl 1)
    (walk_step (strings_inl_of_paired (by decide : (identity 2).Paired (.inl 1) (.inr 1)))
      (by decide)
      (walk_step (strings_inr_of_paired (by decide : cupFrame.Paired (.inl 1) (.inl 0)))
        (by decide)
        (walk_last (strings_inl_of_paired (by decide : (identity 2).Paired (.inr 0) (.inl 0)))
          (by decide))))

/-- The lower cup of the product keeps its label. -/
theorem cup_label_lower (a b x g : S) :
    (idLab a b * cupLab x g).label (lower 0) = g :=
  mul_label_eq_of_walk (idLab a b) (cupLab x g) (u := .inr 0)
    (walk_last (strings_inr_of_paired (by decide : cupFrame.Paired (.inr 0) (.inr 1)))
      (by decide))

/-! ### Figure 6, second label -/

/-- **Figure 6, second label**: the through string of the product from `upper 0` reads `c`,
the upper cup of the lower factor backwards (`star y`), the lower cup `e` of the upper factor,
and the through string `z` of the lower factor. -/
theorem through_label (c e p y z q : S) :
    (throughLabD c e p * throughLabE y z q).label (upper 0) = c * star y * e * z := by
  simp only [mul_assoc]
  exact mul_label_eq_of_walk (throughLabD c e p) (throughLabE y z q) (u := .inl 0)
    (walk_step (strings_inl_of_paired (by decide : throughFrameD.Paired (.inl 0) (.inr 0)))
      (by decide)
      (walk_step (strings_inr_of_paired (by decide : throughFrameE.Paired (.inl 0) (.inl 1)))
        (by decide)
        (walk_step (strings_inl_of_paired (by decide : throughFrameD.Paired (.inr 1) (.inr 2)))
          (by decide)
          (walk_last
            (strings_inr_of_paired (by decide : throughFrameE.Paired (.inl 2) (.inr 0)))
            (by decide)))))

/-- The same through string read from `lower 0` gives the involuted word. -/
theorem through_label_reverse (c e p y z q : S) :
    (throughLabD c e p * throughLabE y z q).label (lower 0) =
      star z * star e * y * star c := by
  simp only [mul_assoc]
  exact mul_label_eq_of_walk (throughLabD c e p) (throughLabE y z q) (u := .inr 0)
    (walk_step (strings_inr_of_paired (by decide : throughFrameE.Paired (.inr 0) (.inl 2)))
      (by decide)
      (walk_step (strings_inl_of_paired (by decide : throughFrameD.Paired (.inr 2) (.inr 1)))
        (by decide)
        (walk_step (strings_inr_of_paired (by decide : throughFrameE.Paired (.inl 1) (.inl 0)))
          (by decide)
          (walk_last
            (strings_inl_of_paired (by decide : throughFrameD.Paired (.inr 0) (.inl 0)))
            (by decide)))))

/-- The outer cups of the product keep their labels. -/
theorem through_label_cups (c e p y z q : S) :
    (throughLabD c e p * throughLabE y z q).label (upper 1) = p ∧
      (throughLabD c e p * throughLabE y z q).label (lower 1) = q :=
  ⟨mul_label_eq_of_walk (throughLabD c e p) (throughLabE y z q) (u := .inl 1)
      (walk_last (strings_inl_of_paired (by decide : throughFrameD.Paired (.inl 1) (.inl 2)))
        (by decide)),
    mul_label_eq_of_walk (throughLabD c e p) (throughLabE y z q) (u := .inr 1)
      (walk_last (strings_inr_of_paired (by decide : throughFrameE.Paired (.inr 1) (.inr 2)))
        (by decide))⟩

/-! ### Closed loops -/

/-- **Closed loops are discarded**: the product of two cup frames keeps the upper cup label of
the upper factor and the lower cup label of the lower factor; the middle loop, labelled `p` and
`q`, contributes nothing. -/
theorem loop_discarded (r p q g₂ : S) :
    (cupLab r p * cupLab q g₂).label (upper 0) = r ∧
      (cupLab r p * cupLab q g₂).label (lower 0) = g₂ :=
  ⟨mul_label_eq_of_walk (cupLab r p) (cupLab q g₂) (u := .inl 0)
      (walk_last (strings_inl_of_paired (by decide : cupFrame.Paired (.inl 0) (.inl 1)))
        (by decide)),
    mul_label_eq_of_walk (cupLab r p) (cupLab q g₂) (u := .inr 0)
      (walk_last (strings_inr_of_paired (by decide : cupFrame.Paired (.inr 0) (.inr 1)))
        (by decide))⟩

/-! ### Monoid structure -/

/-- The frame of a product is the product of the frames. -/
theorem frame_mul {m : ℕ} (D E : LabelledJones S m) : frame (D * E) = frame D * frame E :=
  map_mul frame D E

/-- The identity frame with both labels `1` is the unit of the labelled Jones monoid. -/
theorem idLab_one : idLab (1 : S) 1 = 1 := by
  refine LabelledJones.ext rfl (funext fun v => ?_)
  fin_cases v <;> simp [idLab]

end MonoidProduct.Jones.Labelled.Checks
