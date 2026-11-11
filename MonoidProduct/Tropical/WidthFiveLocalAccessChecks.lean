import MonoidProduct.Tropical.WidthFiveLocalAccess

set_option linter.style.header false

/-! Regression checks for constructed pure five-state local access only. -/
namespace MonoidProduct.Tropical.LocalQuery
open QuantumQueryComplexity

-- The empty word has zero saturation load.
example (letter : Bool → TMat 5) (hL : ∀ a, IsPure (letter a)) (τ : ℝ) :
    HasDual (fun x => saturationBit τ (linProd letter 0 x)) 0 := by
  simpa using hasDual_widthFiveSaturation hL 0 τ

-- Proper entries erase only the widest entry, not an interior entry.
example (M : TMat 5) : properEntries M 0 4 = ⊥ := by
  simp [properEntries]

example (M : TMat 5) : properEntries M 0 3 = M 0 3 := by
  simp [properEntries]

end MonoidProduct.Tropical.LocalQuery

namespace MonoidProduct.Tropical.LocalQuery

/-- info:
'MonoidProduct.Tropical.LocalQuery.productFactor_fullWidthFour'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms productFactor_fullWidthFour

/-- info:
'MonoidProduct.Tropical.LocalQuery.productFactor_pureFive_proper'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms productFactor_pureFive_proper

/-- info:
'MonoidProduct.Tropical.LocalQuery.widthFiveSaturationConstant_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms widthFiveSaturationConstant_nonneg

/-- info:
'MonoidProduct.Tropical.LocalQuery.supported_widthFiveSaturation'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported_widthFiveSaturation

/-- info:
'MonoidProduct.Tropical.LocalQuery.hasDual_widthFiveSaturation'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDual_widthFiveSaturation

/-- info:
'MonoidProduct.Tropical.LocalQuery.supported_widthFive_nodeSaturation'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported_widthFive_nodeSaturation

end MonoidProduct.Tropical.LocalQuery

namespace MonoidProduct.DyadicNode.MidpointHullSearch

/-- info:
'MonoidProduct.DyadicNode.MidpointHullSearch.widthFive_saturation_program_supported'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms widthFive_saturation_program_supported

/-- info:
'MonoidProduct.DyadicNode.MidpointHullSearch.widthFive_clipped_saturation_program_supported'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms widthFive_clipped_saturation_program_supported

end MonoidProduct.DyadicNode.MidpointHullSearch

namespace MonoidProduct.Tropical.LocalQuery

/-- info:
'MonoidProduct.Tropical.LocalQuery.productFactor_canonicalWidthFour'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms productFactor_canonicalWidthFour

/-- info:
'MonoidProduct.Tropical.LocalQuery.productFactor_pureFive_canonicalProper'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms productFactor_pureFive_canonicalProper

end MonoidProduct.Tropical.LocalQuery
