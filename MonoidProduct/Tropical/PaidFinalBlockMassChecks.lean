import MonoidProduct.Tropical.PaidFinalBlockMass

set_option linter.style.header false

open MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass

/-! Exact axiom guards for original final-block support, mass and correctness. -/

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.supported_hull_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported_hull_local
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.supported_finalWithTable_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported_finalWithTable_local
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.suffix_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms suffix_length_le
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.supported_intrinsic_finalWithTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supported_intrinsic_finalWithTable
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.intrinsic_finalTable_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intrinsic_finalTable_valid
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.intrinsic_finalTable_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intrinsic_finalTable_correct
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.single_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_source
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.FinalMass.single_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_mass
