/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.QuotientProductRecovery
import MonoidProduct.Aperiodic.CubeRoot.Rees

/-!
# The existing proper Rees quotient supplies the nonzero lift

This bridge is generic algebra. It supplies no full-product algorithm and
does not identify this generic quotient with the separately constructed
concrete Jones rank-collapse quotient.
-/

namespace MonoidProduct.Jones.QuotientSearch

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {M : Type} [Monoid M] [Fintype M] [DecidableEq M]

/-- The existing Rees quotient's absorbing element supplies the standard
monoid-with-zero interface, keeping its existing multiplication and identity. -/
instance reesMonoidWithZero (I : ReesIdeal M) : MonoidWithZero (ReesQuot I) where
  __ := (inferInstance : Monoid (ReesQuot I))
  zero := ReesQuot.zero
  zero_mul := ReesQuot.zero_mul
  mul_zero := ReesQuot.mul_zero

/-- A proper Rees ideal never collapses identity, so its quotient is nontrivial. -/
instance reesNontrivial (I : ReesIdeal M) : Nontrivial (ReesQuot I) :=
  ⟨⟨1, ReesQuot.zero, ReesQuot.one_ne_zero⟩⟩

/-- The proved Rees lift instantiates actual-product recovery; no additional
nonzero-injectivity assumption is needed for this quotient. -/
def reesLift (I : ReesIdeal M) : NonzeroLift (ReesQuot.projHom I) where
  lift := ReesQuot.lift
  correct _m hm := ReesQuot.lift_proj hm

/-- Physical quotient zero is exactly ideal membership of the actual product. -/
theorem rees_product_zero_iff {S : Type} [Fintype S] [DecidableEq S]
    (I : ReesIdeal M) (letter : S → M) {n : ℕ} (x : Fin n → S) (a b : ℕ) :
    product (ReesQuot.projHom I ∘ letter) x ⟨a, b⟩ = 0 ↔
      winProd letter x a b ∈ I.carrier := by
  rw [← map_winProd (ReesQuot.projHom I) letter x]
  exact ReesQuot.proj_eq_zero_iff

/-- The quotient minimality predicate is the ordinary three-product criterion
for an inclusion-minimal physical interval entering a proper ideal. -/
theorem rees_minimal_iff {S : Type} [Fintype S] [DecidableEq S]
    (I : ReesIdeal M) (letter : S → M) {n : ℕ} (x : Fin n → S) (a b : ℕ) :
    Minimal (ReesQuot.projHom I ∘ letter) x a b ↔
      a < b ∧ winProd letter x a b ∈ I.carrier ∧
      winProd letter x (a + 1) b ∉ I.carrier ∧
      winProd letter x a (b - 1) ∉ I.carrier := by
  rw [minimal_iff]
  simp only [ne_eq, rees_product_zero_iff]

end MonoidProduct.Jones.QuotientSearch
