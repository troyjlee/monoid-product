import MonoidProduct.Tropical.PaidThresholdAllLengths

set_option linter.style.header false

/-! Unconditional threshold regressions at zero and non-dyadic lengths. -/
namespace MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths
open QuantumQueryComplexity PaidThresholdPadding

example (letter : Bool → TMat 4) (τ : ℝ) :
    qQueryOn (id : (Fin 0 → Bool) → Fin 0 → Bool)
      (threshold letter τ) (1 / 3) = 0 := qQueryOn_zero letter id τ

example (letter : Bool → TMat 4) (hL : ∀ s, IsPure (letter s)) (τ : ℝ) :
    HasDual (threshold letter τ (n := 3)) (dualConstant * Real.sqrt 3) :=
  hasDual hL τ 3

example (letter : Bool → TMat 4) (hL : ∀ s, IsPure (letter s)) (τ : ℝ) :
    (qQueryOn (id : (Fin 5 → Bool) → Fin 5 → Bool)
      (threshold letter τ) (1 / 3) : ℝ) ≤
      (16384 * dualConstant) * Real.sqrt 5 := qQueryOn_upper hL id τ

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.dualConstant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.dualConstant_nonneg
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.hasDual
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.profile
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.hasDualOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.hasDualOn
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.qQueryOn_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.qQueryOn_upper
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.qQueryOn_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths.qQueryOn_zero

end MonoidProduct.Tropical.LocalQuery.PaidThresholdAllLengths
