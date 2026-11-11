import MonoidProduct.Tropical.ProperProductInterface

set_option linter.style.header false

/-! Regression checks for retained proper-product factors and their projections. -/

namespace MonoidProduct.Tropical.LocalQuery

open QuantumQueryComplexity

-- Empty words require zero clean load, including the matrix-value projection.
example (letter : Bool → TMat 4) (hL : ∀ a, IsPure (letter a)) :
    HasDual (fun x => properEntries (linProd letter 0 x)) 0 := by
  simpa using hasDual_pureFour_proper hL 0

-- The top is intentionally absent; proper entries remain actual matrix values.
example (M : TMat 4) : properEntries M 0 3 = ⊥ := by
  simp [properEntries]

example (M : TMat 4) : properEntries M 0 2 = M 0 2 := by
  simp [properEntries]

end MonoidProduct.Tropical.LocalQuery

/-- info: 'MonoidProduct.Tropical.LocalQuery.properEntries_eq_of_principals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.properEntries_eq_of_principals

/-- info: 'MonoidProduct.Tropical.LocalQuery.ProductFactor.pair_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.ProductFactor.pair_proper

/-- info: 'MonoidProduct.Tropical.LocalQuery.ProductFactor.saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.ProductFactor.saturation

/-- info: 'MonoidProduct.Tropical.LocalQuery.productFactor_canonicalWidthThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.productFactor_canonicalWidthThree

/-- info: 'MonoidProduct.Tropical.LocalQuery.productFactor_pureFour_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.productFactor_pureFour_proper

/-- info: 'MonoidProduct.Tropical.LocalQuery.ProductFactor.hasProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.ProductFactor.hasProfile

/-- info: 'MonoidProduct.Tropical.LocalQuery.hasDual_pureFour_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.hasDual_pureFour_proper
