import MonoidProduct.Tropical.SaturationFactorsWidthFourMidpoint

set_option linter.style.header false

/-! Checks for concrete four-state saturation and paid midpoint access. -/

namespace MonoidProduct.Tropical.LocalQuery

open QuantumQueryComplexity

-- Empty full words have zero clean cost, without any additive overhead.
example (letter : Bool → TMat 4) (hL : ∀ a, IsPure (letter a)) (τ : ℝ) :
    HasDual (fun x => saturationBit τ (linProd letter 0 x)) 0 := by
  simpa using hasDual_widthFourSaturation hL 0 τ

-- The non-root physical node uses exactly its original positions, with no
-- assumptions about previous-width optimizers or local saturation factors.
example (letter : Bool → TMat 4) (hL : ∀ a, IsPure (letter a)) (τ : ℝ) :
    HasSupportedDual (id : (Fin 8 → Bool) → Fin 8 → Bool)
      (fun x => saturationBit τ ((⟨1, 2, by decide, by decide⟩ : DyadicNode 3).product
        letter x))
      ((⟨1, 2, by decide, by decide⟩ : DyadicNode 3).positions : Set (Fin 8))
      (widthFourSaturationConstant * Real.sqrt 2) := by
  simpa using supported_widthFour_nodeSaturation hL id τ
    (⟨1, 2, by decide, by decide⟩ : DyadicNode 3)

end MonoidProduct.Tropical.LocalQuery

#print axioms MonoidProduct.Tropical.LocalQuery.supported_widthFourSaturation
#print axioms MonoidProduct.Tropical.LocalQuery.hasDual_widthFourSaturation
#print axioms MonoidProduct.Tropical.LocalQuery.supported_widthFour_nodeSaturation
#print axioms MonoidProduct.Tropical.LocalQuery.supported_nodeSaturation_of_linear
#print axioms MonoidProduct.DyadicNode.MidpointHullSearch.widthFour_saturation_program_profile
#print axioms
  MonoidProduct.DyadicNode.MidpointHullSearch.widthFour_clipped_saturation_program_profile
