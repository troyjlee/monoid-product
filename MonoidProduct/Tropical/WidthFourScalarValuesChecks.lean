import MonoidProduct.Tropical.WidthFourScalarValues

/-! Axiom guards for exact finite outputs and native scalar primitives. -/

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.bot_mem_scalarAlphabet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.bot_mem_scalarAlphabet

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.mem_scalarAlphabet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.mem_scalarAlphabet

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.encodedScalar_hasDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.encodedScalar_hasDual

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.exists_scalar_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.exists_scalar_call
