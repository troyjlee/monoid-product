import MonoidProduct.Tropical.WidthFourNativeSchedule

/-! Axiom guards for exact finite outputs and native scalar primitives. -/

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.thresholdConstant_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.thresholdConstant_nonneg

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.mapped_threshold_hasDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.mapped_threshold_hasDual

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.exists_test_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.exists_test_call

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.nativeCapCoefficient_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.nativeCapCoefficient_nonneg

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.native_cap_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.native_cap_schedule

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.scalarOptimizerCoefficient_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.WidthFourScalar.scalarOptimizerCoefficient_nonneg
