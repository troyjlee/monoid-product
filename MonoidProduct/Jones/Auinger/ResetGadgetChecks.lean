/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.Auinger.WreathStep

/-!
# Regression checks for Auinger's reset gadget

The label checks are generic in a monoid `T` with involution `star`: no commutativity and no
relation `a * star a = 1`. Boundary positions are `upper i = i` and `lower i = 9 - i`.

* `figure13`: the product of Figure 13 in Auinger (Forum Math. 26 (2014), p. 17), and
  `figure14_product`: its image under the decoder `φ` of Figure 14 (p. 18),
  `[[a₁c₁, 0], [b₁c₁, 0]] · [[0, a₂c₂], [0, b₂c₂]] = [[0, a₁c₁a₂c₂], [0, b₁c₁a₂c₂]]`.
* The arrowed strings of Figure 12: `formA_label_b`, `formA_label_x`, and `formB_label_x` for
  the unarrowed string of `formB` carrying `x`.
* `x` is needed by multiplication but ignored by the decoder: `formA_mul_formI_label_x`,
  `formB_mul_formI_label_x`, `decode_ignores_x`, `gadget_ne_of_x_ne`.
* The frames: `resetFrameA_ne_resetFrameB`, `resetFrameA_ne_one`, `resetFrameB_ne_one`.
* `divides_rightResetWreath_resetCascade_one`: the right reset wreath product of the one-bit
  cascade divides `J₃ Ⓛ J₅`; `divides_resetCascade_two_of_cablingStep`: under `CablingStep`,
  the two-bit cascade divides `J₂₅`.
-/

namespace MonoidProduct.Jones.Auinger.ResetGadgetChecks

open Diagram Labelled MonoidProduct.KrohnRhodes MonoidProduct.BlockTriangular

variable {T : Type*} [Monoid T] [StarMul T]

/-! ### Figures 13 and 14 -/

/-- **Figure 13**: `A(a₁, b₁, c₁, x₁) · B(a₂, b₂, c₂, x₂) = B(a₁, b₁, c₁ a₂ c₂, x₂)`. -/
theorem figure13 (a₁ b₁ c₁ x₁ a₂ b₂ c₂ x₂ : T) :
    formA a₁ b₁ c₁ x₁ * formB a₂ b₂ c₂ x₂ = formB a₁ b₁ (c₁ * a₂ * c₂) x₂ :=
  formA_mul_formB ..

omit [StarMul T] in
/-- **Figure 14 on Figure 13**: the decoded factors multiply to the decoded product. -/
theorem figure14_product (a₁ b₁ c₁ x₁ a₂ b₂ c₂ x₂ : T) :
    decode (.A a₁ b₁ c₁ x₁) * decode (.B a₂ b₂ c₂ x₂) =
      ⟨bitPair (a₁ * c₁ * a₂ * c₂) (b₁ * c₁ * a₂ * c₂), .reset1⟩ := by
  refine RightResetWreath.ext (funext fun y => ?_) rfl
  cases y <;> simp [decode, Reset.act, mul_assoc]

theorem figure14_product_eq (a₁ b₁ c₁ x₁ a₂ b₂ c₂ x₂ : T) :
    decode (.A a₁ b₁ c₁ x₁ * .B a₂ b₂ c₂ x₂ : GadgetData T) =
      decode (.A a₁ b₁ c₁ x₁) * decode (.B a₂ b₂ c₂ x₂) := by
  rw [← gadgetDecode_apply, map_mul]
  rfl

/-! ### The arrowed strings of Figure 12 -/

/-- The arrowed string `U4 → U3` of `formA` carries `b`; read from `U3` it carries `star b`. -/
theorem formA_label_b (a b c x : T) :
    (formA a b c x).label (upper 4) = b ∧ (formA a b c x).label (upper 3) = star b :=
  ⟨rfl, rfl⟩

/-- The arrowed string `D3 → D4` of `formA` carries `x`; read from `D4` it carries `star x`. -/
theorem formA_label_x (a b c x : T) :
    (formA a b c x).label (lower 3) = x ∧ (formA a b c x).label (lower 4) = star x :=
  ⟨rfl, rfl⟩

/-- The string `D1 → D0` of `formB` carries `x`. -/
theorem formB_label_x (a b c x : T) :
    (formB a b c x).label (lower 1) = x ∧ (formB a b c x).label (lower 0) = star x :=
  ⟨rfl, rfl⟩

/-! ### The parameter `x` -/

/-- Right multiplication by `formI d e` turns the `x` of `formA` into `x * e`. -/
theorem formA_mul_formI_label_x (a b c x d e : T) :
    (formA a b c x * formI d e).label (lower 3) = x * e := by
  rw [formA_mul_formI]
  rfl

/-- Right multiplication by `formI d e` turns the `x` of `formB` into `x * d`. -/
theorem formB_mul_formI_label_x (a b c x d e : T) :
    (formB a b c x * formI d e).label (lower 1) = x * d := by
  rw [formB_mul_formI]
  rfl

omit [StarMul T] in
theorem decode_ignores_x (a b c x x' : T) :
    decode (.A a b c x) = decode (.A a b c x') ∧ decode (.B a b c x) = decode (.B a b c x') :=
  ⟨rfl, rfl⟩

/-- Auinger's submonoid keeps `x`. -/
theorem gadget_ne_of_x_ne {a b c x x' : T} (h : x ≠ x') :
    gadget (.A a b c x) ≠ gadget (.A a b c x') := fun h' =>
  h (GadgetData.A.inj (gadget_injective h')).2.2.2

/-! ### The frames -/

theorem resetFrameA_ne_resetFrameB : resetFrameA ≠ resetFrameB := fun h =>
  absurd (congrArg (fun d : Diagram 5 => d.mate 2) h) (by decide)

theorem resetFrameA_ne_one : resetFrameA ≠ 1 := fun h =>
  absurd (congrArg (fun d : Diagram 5 => d.mate 2) h : resetFrameA.mate 2 = (identity 5).mate 2)
    (by decide)

theorem resetFrameB_ne_one : resetFrameB ≠ 1 := fun h =>
  absurd (congrArg (fun d : Diagram 5 => d.mate 2) h : resetFrameB.mate 2 = (identity 5).mate 2)
    (by decide)

/-! ### Divisions -/

/-- The right reset wreath product of the one-bit cascade divides `J₃ Ⓛ J₅`. -/
theorem divides_rightResetWreath_resetCascade_one :
    Divides (RightResetWreath (resetCascade 1)) (LabelledJones (Diagram 3) 5) :=
  divides_resetCascade_one_jones.rightResetWreath.trans (divides_rightResetWreath_labelled _)

/-- Under `CablingStep`, the two-bit cascade divides `J₂₅`. -/
theorem divides_resetCascade_two_of_cablingStep (h : CablingStep) :
    Divides (resetCascade 2) (Diagram 25) :=
  divides_resetCascade_width (wreathStep_of_rightWreathStep (rightWreathStep_of_cablingStep h)) 2

end MonoidProduct.Jones.Auinger.ResetGadgetChecks
