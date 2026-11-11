import MonoidProduct.Tropical.GapPayloadFactors

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Regression cases and exact axiom audits for validated gap tile payloads. -/

namespace MonoidProduct.Tropical.LocalQuery

-- Rejection propagates in either position, rather than being treated as zero.
example {k : ℕ} (τ : ℝ) (M : TMat (k + 4)) :
    joinTiles τ none (some M) = none := rfl
example {k : ℕ} (τ : ℝ) (M : TMat (k + 4)) :
    joinTiles τ (some M) none = none := rfl

-- Accepted tiles can produce a positive top even if their own tops are bottom.
private def stepLeft : TMat 4 := fun i j =>
  if i = j then 0 else if i = 0 ∧ j = 1 then 2 else ⊥
private def stepRight : TMat 4 := fun i j =>
  if i = j then 0 else if i = 1 ∧ j = 3 then 2 else ⊥

example : stepLeft 0 3 = ⊥ ∧ stepRight 0 3 = ⊥ := by
  simp [stepLeft, stepRight]

example : (CappedProduct.mul 3 stepLeft stepRight) 0 3 = (4 : Trop) := by
  have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  have hp : tmul stepLeft stepRight 0 3 = (4 : Trop) := by
    norm_num [tmul, hu, stepLeft, stepRight]
  change CappedProduct.capValue 3 (tmul stepLeft stepRight 0 3) = (4 : Trop)
  rw [hp]
  exact CappedProduct.capValue_of_gt
    (WithBot.coe_lt_coe.mpr (show (3 : ℝ) < 4 by norm_num))

end MonoidProduct.Tropical.LocalQuery

#print axioms MonoidProduct.Tropical.LocalQuery.HasSupportedDual.output
#print axioms MonoidProduct.Tropical.LocalQuery.cap_eq_of_principals
#print axioms MonoidProduct.Tropical.LocalQuery.validatedTile_eq_none
#print axioms MonoidProduct.Tropical.LocalQuery.validatedTile_of_unsaturated
#print axioms MonoidProduct.Tropical.LocalQuery.validatedTile_eq_of_previous
#print axioms MonoidProduct.Tropical.LocalQuery.supported_validatedTile
#print axioms MonoidProduct.Tropical.LocalQuery.supported_widthFour_validatedTile
#print axioms MonoidProduct.Tropical.LocalQuery.validatedTile_of_hullFree
#print axioms MonoidProduct.Tropical.LocalQuery.joinTiles_validated_eq
#print axioms MonoidProduct.Tropical.LocalQuery.supported_joinTiles

#print axioms MonoidProduct.Tropical.LocalQuery.supported_list
#print axioms MonoidProduct.Tropical.LocalQuery.supported_foldTiles

#print axioms MonoidProduct.Tropical.LocalQuery.supported_widthFour_coverPayload
#print axioms MonoidProduct.Tropical.LocalQuery.foldTiles_validated_eq
#print axioms MonoidProduct.Tropical.LocalQuery.foldTiles_cover_eq

#print axioms MonoidProduct.Tropical.LocalQuery.foldTiles_validated_eq_none
