import MonoidProduct.Tropical.SaturationFactors

set_option linter.style.header false

/-! Boundary, strictness, support and axiom regressions for saturation factors. -/

namespace MonoidProduct.Tropical.LocalQuery

open QuantumQueryComplexity

noncomputable section

private def testMatrix (a b c : Trop) : TMat 4 := fun s t =>
  if s = 0 ∧ t = 2 then a else if s = 1 ∧ t = 3 then b else
    if s = 1 ∧ t = 2 then c else ⊥

-- Strict saturation rejects equality with the switching value.
example : saturationBit 0 (testMatrix (4 : ℝ) (3 : ℝ) (7 : ℝ)) = false := by
  norm_num [saturationBit, widestSwitch, switchingBound, switchingValue, testMatrix,
    Fin.last, Fin.ext_iff]

-- A smaller finite denominator produces strict saturation.
example : saturationBit 0 (testMatrix (4 : ℝ) (3 : ℝ) (6 : ℝ)) = true := by
  norm_num [saturationBit, widestSwitch, switchingBound, switchingValue, testMatrix,
    Fin.last, Fin.ext_iff]

-- Missing denominators do not get canceled, even with finite numerators.
example : saturationBit (-100) (testMatrix 4 3 ⊥) = false := by
  simp [saturationBit, widestSwitch, switchingBound, switchingValue, testMatrix,
    Fin.last, Fin.ext_iff]

-- A missing numerator likewise makes the switching value missing.
example : saturationBit (-100) (testMatrix ⊥ 3 7) = false := by
  simp [saturationBit, widestSwitch, switchingBound, switchingValue, testMatrix,
    Fin.last, Fin.ext_iff]

-- Empty words have no saturated widest switch, at any finite threshold.
example {k : ℕ} (letter : Bool → TMat (k + 4)) (τ : ℝ) (x : Fin 0 → Bool) :
    saturationBit τ (linProd letter 0 x) = false := by
  have h02 : (0 : Fin (k + 4)) ≠ ⟨k + 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp [saturationBit, widestSwitch, switchingBound, linProd_zero, tone, h02,
    switchingValue]

-- Principal restriction is valid even when the remaining state type is empty.
example (M N : TMat 1) (hN : IsUtri N) :
    leadingPrincipal (tmul M N) = tmul (leadingPrincipal M) (leadingPrincipal N) :=
  leadingPrincipal_tmul M hN

-- The full previous-width top entries are explicit hypotheses in dimension 4.
example (letter : Bool → TMat 4) (hL : ∀ a, IsPure (letter a)) (τ C : ℝ)
    (hleft : HasDual (linProd (fun a => leadingPrincipal (letter a)) 3)
      (C * Real.sqrt 3))
    (hright : HasDual (linProd (fun a => trailingPrincipal (letter a)) 3)
      (C * Real.sqrt 3)) :
    HasSupportedDual (id : (Fin 6 → Bool) → Fin 6 → Bool)
      (fun x => saturationBit τ (linProd letter 3
        (fun j => x ⟨2 * j.val, by omega⟩)))
      (Set.range (fun j : Fin 3 => (⟨2 * j.val, by omega⟩ : Fin 6)))
      (4 * C * Real.sqrt 3) := by
  apply supported_saturation_sqrt (fun a => (hL a).toIsUtri) _ id τ C hleft hright
  intro a b hab
  apply Fin.ext
  have := congrArg Fin.val hab
  dsimp at this
  omega

end

end MonoidProduct.Tropical.LocalQuery

#print axioms MonoidProduct.leadingPrincipal_tmul
#print axioms MonoidProduct.trailingPrincipal_tmul
#print axioms MonoidProduct.leadingPrincipal_linProd
#print axioms MonoidProduct.trailingPrincipal_linProd
#print axioms MonoidProduct.leadingPrincipal_nodeProd
#print axioms MonoidProduct.trailingPrincipal_nodeProd
#print axioms MonoidProduct.Tropical.LocalQuery.HasSupportedDual.pair
#print axioms MonoidProduct.Tropical.LocalQuery.HasSupportedDual.boolOutput
#print axioms MonoidProduct.Tropical.LocalQuery.widestSwitch_linProd
#print axioms MonoidProduct.Tropical.LocalQuery.hasDual_saturation
#print axioms MonoidProduct.Tropical.LocalQuery.supported_saturation_sqrt
#print axioms MonoidProduct.Tropical.LocalQuery.saturationBit_product_eq_true
#print axioms MonoidProduct.Tropical.LocalQuery.supported_nodeSaturation_sqrt
