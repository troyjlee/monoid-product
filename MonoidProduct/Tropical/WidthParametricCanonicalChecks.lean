import MonoidProduct.Tropical.WidthParametricCanonical

set_option linter.style.header false

namespace MonoidProduct.Tropical.GenericScalar

example {S : Type} [Fintype S] [DecidableEq S] {k : ℕ}
    (letter : S → TMat (k + 3)) (x : Fin 0 → S) :
    (matrixTopRecords letter x).1 = linProd letter 0 x := rfl

example {k : ℕ} (F : Factors k) :
    (scalarDualConstant F + (k + 2 : ℕ)) * Real.sqrt (0 : ℕ) = 0 := by simp

end MonoidProduct.Tropical.GenericScalar

/-- info: 'MonoidProduct.Tropical.GenericScalar.canonicalTop_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.canonicalTop_hasDual

/-- info: 'MonoidProduct.Tropical.GenericScalar.matrixTopRecords_hasDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.matrixTopRecords_hasDual

/-- info: 'MonoidProduct.Tropical.GenericScalar.matrixTopRecords_hasDual_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.matrixTopRecords_hasDual_affine

/-- info: 'MonoidProduct.Tropical.GenericScalar.matrixTopRecords_qQueryOn_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.GenericScalar.matrixTopRecords_qQueryOn_upper

