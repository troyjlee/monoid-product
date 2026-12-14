import MonoidProduct.Aperiodic.Sharp.Strata
import MonoidProduct.Aperiodic.CubeRoot.MunnPackage

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Large matrix coordinates and the stable part of their ideal

The kernel of the small coordinates is an ideal B. Its stable power K is
idempotent. For an interval whose known prefix belongs to the ideal U of
classes above no large regular class, the remaining uncertainty in its
product belongs to U K as soon as its suffix is specified modulo K.
-/

namespace MonoidProduct.Sharp

open PrincipalFactor

noncomputable section

variable {M : Type} [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M]
variable {t : ℕ}

/-- The ideal of elements invisible in all simple factors of degree at most `t`. -/
def smallKer (t : ℕ) (M : Type) [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M] :
    Ideal (MonoidAlgebra ℚ M) where
  carrier := {x | ∀ i, (jointCoord M i).degree ≤ t → jointAlgHom M x i = 0}
  zero_mem' := fun i _ => by rw [map_zero]; rfl
  add_mem' := fun hx hy i hi => by rw [map_add, Pi.add_apply, hx i hi, hy i hi, zero_add]
  smul_mem' := fun c {x} hx i hi => by rw [smul_eq_mul, map_mul, Pi.mul_apply, hx i hi, mul_zero]

/-- The defining equations of the small-coordinate kernel. -/
theorem mem_smallKer {x : MonoidAlgebra ℚ M} :
    x ∈ smallKer t M ↔ ∀ i, (jointCoord M i).degree ≤ t → jointAlgHom M x i = 0 := Iff.rfl

instance : (smallKer t M).IsTwoSided :=
  ⟨fun c hx i hi => by rw [map_mul, Pi.mul_apply, hx i hi, zero_mul]⟩

/-- Stable power of the small-coordinate kernel. -/
def stableKer (t : ℕ) (M : Type) [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M] :
    Ideal (MonoidAlgebra ℚ M) := (smallKer t M) ^ Fintype.card M

instance : (stableKer t M).IsTwoSided := by unfold stableKer; infer_instance

/-- The stable power stays inside the kernel. -/
theorem stableKer_le : stableKer t M ≤ smallKer t M :=
  Ideal.pow_le_self (Fintype.card_ne_zero (α := M))

/-- The span of the free ideal in the ordinary rational monoid algebra. -/
def freeSpan (t : ℕ) (M : Type) [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M] :
    Ideal (MonoidAlgebra ℚ M) where
  carrier := {x | ∀ m, m ∉ freeIdeal t M → x.coeff m = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy m hm => by
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hx m hm, hy m hm, add_zero]
  smul_mem' := fun c {x} hx m hm => by
    rw [smul_eq_mul, MonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs with he
    · rw [hx b (fun h => hm (by simpa [he] using free_mul a h 1)), mul_zero]
    · rfl

instance : (freeSpan t M).IsTwoSided := by
  refine ⟨fun c hx m hm => ?_⟩
  rw [MonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with he
  · rw [hx a (fun h => hm (by simpa [he] using free_mul 1 h b)), zero_mul]
  · rfl

/-- The ideal U K containing the uncertainty of a chunk. -/
def tailIdeal (t : ℕ) (M : Type) [Monoid M] [Fintype M] [DecidableEq M] [IsAperiodicMonoid M] :
    Ideal (MonoidAlgebra ℚ M) := freeSpan t M * stableKer t M

instance : (tailIdeal t M).IsTwoSided := by unfold tailIdeal; infer_instance

/-- A prefix in the free ideal followed by a difference in the stable kernel
belongs to the tail ideal. -/
theorem tail_mem {a : M} (ha : a ∈ freeIdeal t M) {x : MonoidAlgebra ℚ M}
    (hx : x ∈ stableKer t M) : MonoidAlgebra.of ℚ M a * x ∈ tailIdeal t M := by
  refine Ideal.mul_mem_mul ?_ hx
  intro m hm
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
  exact fun h => hm (h ▸ ha)

end

end MonoidProduct.Sharp
