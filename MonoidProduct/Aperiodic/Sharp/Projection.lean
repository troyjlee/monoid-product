import MonoidProduct.Aperiodic.Sharp.Scale
import MonoidProduct.Aperiodic.Sharp.ProductDegree
import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The images in the small-coordinate quotient and its nilpotent extension

For the kernel B of all small matrix factors we compare the images of M
in the quotients by B and by its stable power K. All alphabets here are
finite images of monoids, although their ambient rational algebras are infinite.
-/

namespace MonoidProduct.Sharp

open PrincipalFactor BlockTriangular QuantumQueryComplexity

noncomputable section

variable {M : Type} [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M]
variable {N t : ℕ} {A : ℝ}

section Images
variable (J : Ideal (MonoidAlgebra ℚ M)) [J.IsTwoSided]

/-- The linear quotient, restricted to the monoid basis. -/
def modIdeal : M →* MonoidAlgebra ℚ M ⧸ J :=
  (Ideal.Quotient.mk J).toMonoidHom.comp (MonoidAlgebra.of ℚ M)

/-- The finite multiplication table consisting of those images. -/
abbrev Image := ↥(MonoidHom.mrange (modIdeal J))

/-- Surjection from the original alphabet to the quotient alphabet. -/
def onto : M →* Image J := MonoidHom.mrangeRestrict (modIdeal J)

/-- Every element of the image has a representative in the original alphabet. -/
theorem surj_onto : Function.Surjective (onto J) := MonoidHom.mrangeRestrict_surjective _

instance : DecidableEq (Image J) := Classical.decEq _

instance : Fintype (Image J) :=
  Fintype.ofSurjective (onto J) (surj_onto J)

/-- Passing to the quotient alphabet does not increase the order. -/
theorem card_image : Fintype.card (Image J) ≤ Fintype.card M :=
  Fintype.card_le_of_surjective _ (surj_onto J)

/-- Quotient equality is exactly membership of the difference in the ideal. -/
theorem onto_eq {a b : M} :
    onto J a = onto J b ↔ MonoidAlgebra.of ℚ M a - MonoidAlgebra.of ℚ M b ∈ J := by
  rw [Subtype.ext_iff]
  exact Ideal.Quotient.eq

/-- A representative, used only to prove identities on an input alphabet. -/
def reprOf (b : Image J) : M := (surj_onto J b).choose

/-- Projecting the chosen representative recovers its input. -/
@[simp] theorem onto_reprOf (b : Image J) : onto J (reprOf J b) = b :=
  (surj_onto J b).choose_spec

end Images

/-- Map from the stable quotient to the small coordinates. -/
def forget (t : ℕ) (M : Type) [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M] :
    Image (stableKer t M) →* Image (smallKer t M) where
  toFun x := ⟨Ideal.Quotient.factor stableKer_le x.1, by
    obtain ⟨m, hm⟩ := MonoidHom.mem_mrange.mp x.2
    exact MonoidHom.mem_mrange.mpr ⟨m, by rw [← hm]; rfl⟩⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)

/-- Forgetting the extra coordinates commutes with the two projections. -/
@[simp] theorem forget_onto (a : M) :
    forget t M (onto (stableKer t M) a) = onto (smallKer t M) a := rfl

/-- Computing the tuple of all simple matrix images of dimension at most t
suffices for the first quotient. -/
theorem small_image (hm : MatBound N t A) (ha : 1 ≤ A) (hn : Fintype.card M ≤ N) :
    DiagonalRootFamily (Image (smallKer t M)) (2 * (N:ℝ) * A) := by
  classical
  let Idx := {i : Fin (idemIdeals M).card // (jointCoord M i).degree ≤ t}
  let rep := fun i : Idx => (jointCoord M i.1).rep
  let T := fun i : Idx => ↥(MonoidHom.mrange (rep i))
  let π (i : Idx) : M →* T i := MonoidHom.mrangeRestrict (rep i)
  have hs (i : Idx) : Function.Surjective (π i) := MonoidHom.mrangeRestrict_surjective _
  let ft (i : Idx) : Fintype (T i) := Fintype.ofSurjective _ (hs i)
  have hT (i : Idx) : DiagonalRootFamily (T i) A :=
    hm (T i) ((Fintype.card_le_of_surjective (π i) (hs i)).trans hn) _ i.2
      (MonoidHom.mrange (rep i)).subtype Subtype.val_injective
  have htuple := DiagonalRootFamily.pi (F := T) (A := fun _ => A) hT
  have hsize : Fintype.card Idx ≤ N := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fin]
    exact Finset.card_image_le.trans ((Finset.card_le_univ _).trans hn)
  have hle : 2 * ∑ _ : Idx, A ≤ 2 * (N:ℝ) * A := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    have : 0 ≤ A := by linarith
    gcongr
  let φ := MonoidHom.pi π
  have hφ (x y : M) : φ x = φ y ↔ onto (smallKer t M) x = onto (smallKer t M) y := by
    rw [onto_eq, mem_smallKer, map_sub]
    simp only [Pi.sub_apply, jointAlgHom_of, sub_eq_zero]
    exact ⟨fun he i hi => congrArg Subtype.val (congrFun he (⟨i, hi⟩ : Idx)),
      fun he => funext fun i => Subtype.ext (he i.1 i.2)⟩
  intro S _ _ l n
  let w (s : S) := reprOf (smallKer t M) (l s)
  refine ((htuple.mono hle) S (fun s => φ (w s)) n).ofKer fun x y => ?_
  have hw (z : Fin n → S) : orderedProd (fun j => l (z j)) =
      onto (smallKer t M) (orderedProd (fun j => w (z j))) := by
    rw [map_orderedProd]
    simp only [w, onto_reprOf]
  rw [← map_orderedProd φ, ← map_orderedProd φ, hw x, hw y]
  exact hφ _ _

end
end MonoidProduct.Sharp
