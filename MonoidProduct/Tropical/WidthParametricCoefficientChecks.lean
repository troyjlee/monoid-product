import MonoidProduct.Tropical.WidthParametricCoefficient

set_option linter.style.header false

namespace MonoidProduct.Tropical.GenericScalar

example : (0 : ℝ) < affineStepConstant := affineStepConstant_pos

example {k : ℕ} (F : Factors k) :
    fullDualConstant F ≤ affineStepConstant * (1 + F.properConstant + F.realConstant) :=
  fullDualConstant_le_affine F

example : affineStepConstant * (1 + (0 : ℝ) + 0) * Real.sqrt (0 : ℕ) = 0 := by simp

end MonoidProduct.Tropical.GenericScalar

/-- info: 'MonoidProduct.Tropical.GenericScalar.affineStepConstant_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.affineStepConstant_pos

/-- info: 'MonoidProduct.Tropical.GenericScalar.fullDualConstant_le_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.fullDualConstant_le_affine

/-- info: 'MonoidProduct.Tropical.GenericScalar.full_hasDual_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.full_hasDual_affine

/-- info: 'MonoidProduct.Tropical.GenericScalar.full_qQueryOn_upper_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.full_qQueryOn_upper_affine

/-- info: 'MonoidProduct.Tropical.GenericScalar.smaller_step_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.smaller_step_hasDual

