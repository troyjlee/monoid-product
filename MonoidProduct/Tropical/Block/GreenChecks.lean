import MonoidProduct.Tropical.Block.Green

set_option linter.style.header false

/-!
# Regression checks for Green classes and endpoint products

The aperiodic Brandt monoid `B₂¹`: the `2 × 2` Boolean matrix units `e_ij`,
the zero matrix and the identity, with `e_ij · e_kl = e_il` if `j = k` and `0`
otherwise.  Its matrix units form one regular `J`-class (it contains the
idempotent `e₁₁`), but `e₁₂ · e₁₂ = 0` falls into the lower class `{0}`.

* `isRegularClass_e12` and `e12_mul_e12_ssubset`: a regular class is **not**
  closed under multiplication.
* `endpoint_e12_e12`: the table entry at the endpoints of the word `e₁₂ e₁₂` is
  `e₁₂`, not the product `0`, so the survival hypothesis of
  `endpoint_list_prod` cannot be dropped.
* `gapProd_examples`: an empty gap is the identity, a one-letter gap is its
  letter, and the gap `e₁₂ e₂₁ e₁₁ = e₁₁` is the table entry.
* `toBMat`: `B₂¹` is a monoid of Boolean matrices (`toBMat_mul`,
  `toBMat_injective`).
-/

namespace MonoidProduct.BlockTriangular.GreenChecks

/-- The six elements of `B₂¹`. -/
inductive B2
  | one
  | zero
  | e11
  | e12
  | e21
  | e22
  deriving DecidableEq

namespace B2

instance : Fintype B2 where
  elems := {one, zero, e11, e12, e21, e22}
  complete x := by cases x <;> simp

/-- Matrix-unit multiplication: `e_ij · e_kl = e_il` if `j = k`, else `0`. -/
def mul : B2 → B2 → B2
  | one, x => x
  | x, one => x
  | zero, _ => zero
  | _, zero => zero
  | e11, e11 => e11
  | e11, e12 => e12
  | e11, e21 => zero
  | e11, e22 => zero
  | e12, e11 => zero
  | e12, e12 => zero
  | e12, e21 => e11
  | e12, e22 => e12
  | e21, e11 => e21
  | e21, e12 => e22
  | e21, e21 => zero
  | e21, e22 => zero
  | e22, e11 => zero
  | e22, e12 => zero
  | e22, e21 => e21
  | e22, e22 => e22

instance : Mul B2 := ⟨mul⟩

instance : One B2 := ⟨one⟩

instance : Monoid B2 where
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide

lemma pow_two_eq_pow_three : ∀ a : B2, a ^ 2 = a ^ 3 := by decide

instance : IsAperiodicMonoid B2 where
  stabilizes a := ⟨2, two_pos, pow_two_eq_pow_three a⟩

end B2

open B2

/-- The matrix units form one `J`-class. -/
lemma twoIdeal_e12 : twoIdeal e12 = twoIdeal e11 := by decide

/-- The class of the matrix units is regular: it contains the idempotent `e₁₁`. -/
theorem isRegularClass_e12 : IsRegularClass e12 :=
  isRegularClass_iff_exists_idem.2 ⟨e11, twoIdeal_e12.symm, (rfl : e11 * e11 = e11)⟩

/-- **A regular class is not closed under multiplication**: `e₁₂ · e₁₂ = 0`
falls strictly below the class. -/
theorem e12_mul_e12_ssubset : twoIdeal (e12 * e12) ⊂ twoIdeal e12 :=
  Finset.ssubset_iff_subset_ne.2 ⟨by decide, by decide⟩

/-- The table entry at `R(e₁₂)`, `L(e₁₂)` is `e₁₂` itself. -/
theorem endpoint_e12_e12 : endpoint e12 (rightIdeal e12) (leftIdeal e12) = some e12 :=
  endpoint_eq_some_iff.2 ⟨rfl, rfl, rfl⟩

/-- **Survival is needed**: for the word `e₁₂ e₁₂`, the table entry at its
endpoints is not its product. -/
theorem endpoint_ne_prod :
    endpoint e12 (rightIdeal ([e12, e12].head (by simp)))
        (leftIdeal ([e12, e12].getLast (by simp))) ≠ some [e12, e12].prod := by
  change endpoint e12 (rightIdeal e12) (leftIdeal e12) ≠ some (e12 * e12)
  rw [endpoint_e12_e12]
  decide

/-- The word `e₁₂ e₂₁ e₁₁`. -/
def word : Fin 3 → B2 := ![e12, e21, e11]

/-- **Gaps**: an empty gap is the identity, a one-letter gap is its letter, and
a three-letter gap staying in the class is the table entry at its endpoints. -/
theorem gapProd_examples :
    gapProd e11 word 1 1 = some 1 ∧ gapProd e11 word 1 2 = some e21 ∧
      gapProd e11 word 0 3 = some e11 := by
  refine ⟨?_, ?_, ?_⟩
  · exact gapProd_eq_some word fun h => absurd h (lt_irrefl 1)
  · have := gapProd_eq_some (a := e11) word (u := 1) (v := 2) fun _ =>
      ⟨by decide, by decide, by decide⟩
    rwa [show rangeProd word 1 2 = e21 by decide] at this
  · have := gapProd_eq_some (a := e11) word (u := 0) (v := 3) fun _ =>
      ⟨by decide, by decide, by decide⟩
    rwa [show rangeProd word 0 3 = e11 by decide] at this

/-! ## `B₂¹` as Boolean matrices -/

/-- The Boolean matrix of an element of `B₂¹`. -/
def toBMat : B2 → BMat 2
  | one => 1
  | zero => ⟨fun _ _ => false⟩
  | e11 => ⟨fun a b => decide (a = 0 ∧ b = 0)⟩
  | e12 => ⟨fun a b => decide (a = 0 ∧ b = 1)⟩
  | e21 => ⟨fun a b => decide (a = 1 ∧ b = 0)⟩
  | e22 => ⟨fun a b => decide (a = 1 ∧ b = 1)⟩

lemma toBMat_entry (x : B2) (a b : Fin 2) : (toBMat x).entry a b = match x with
    | one => decide (a = b)
    | zero => false
    | e11 => decide (a = 0 ∧ b = 0)
    | e12 => decide (a = 0 ∧ b = 1)
    | e21 => decide (a = 1 ∧ b = 0)
    | e22 => decide (a = 1 ∧ b = 1) := by
  cases x <;> rfl

/-- **`B₂¹` multiplies as Boolean matrices.** -/
theorem toBMat_mul (x y : B2) : toBMat (x * y) = toBMat x * toBMat y := by
  ext a b
  rw [Bool.eq_iff_iff, BMat.mul_entry_eq_true]
  simp only [Fin.exists_fin_two, toBMat_entry]
  cases x <;> cases y <;> revert a b <;> decide

/-- The Boolean representation is faithful. -/
theorem toBMat_injective : Function.Injective toBMat := by
  intro x y h
  have h4 := congrArg (fun A : BMat 2 => (A.entry 0 0, A.entry 0 1, A.entry 1 0, A.entry 1 1)) h
  simp only [toBMat_entry] at h4
  cases x <;> cases y <;> first | rfl | (exfalso; revert h4; decide)

end MonoidProduct.BlockTriangular.GreenChecks
