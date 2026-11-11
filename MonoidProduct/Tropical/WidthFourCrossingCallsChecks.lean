import MonoidProduct.Tropical.WidthFourCrossingCalls

/-! Axiom guards for exact finite outputs and native scalar primitives. -/

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.mapped_proper_hasDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.mapped_proper_hasDual

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.crossingConstant_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.crossingConstant_nonneg

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.crossing_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.crossing_hasDual

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.exists_crossing_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.exists_crossing_call

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.child_product_top_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.child_product_top_eq
