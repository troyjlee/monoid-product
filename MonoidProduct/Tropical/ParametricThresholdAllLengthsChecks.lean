import MonoidProduct.Tropical.ParametricThresholdAllLengths

set_option linter.style.header false

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.dualConstant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.dualConstant_nonneg

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.hasDual

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.profile

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.hasDualOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.hasDualOn

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.qQueryOn_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.qQueryOn_upper

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.qQueryOn_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths.qQueryOn_zero


namespace MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths
open QuantumQueryComplexity ParametricThresholdPadding WidthParametricPayload

-- Zero-length targets need no smaller solver or purity assumption.
example {k : ℕ} (letter : Bool → TMat (k + 4)) (τ : ℝ) :
    qQueryOn (id : (Fin 0 → Bool) → Fin 0 → Bool)
      (threshold letter τ) (1 / 3) = 0 := qQueryOn_zero letter id τ

-- A non-dyadic arbitrary-width regression uses the identity-extended alphabet.
example {k : ℕ} (H : SmallerOutput (Option Bool) k) (D : PathReadout H)
    (letter : Bool → TMat (k + 4)) (hL : ∀ s, IsPure (letter s)) (τ : ℝ) :
    HasDual (threshold letter τ (n := 3)) (dualConstant H * Real.sqrt 3) :=
  hasDual H D hL τ 3

example {k : ℕ} (H : SmallerOutput (Option Bool) k) (D : PathReadout H)
    (letter : Bool → TMat (k + 4)) (hL : ∀ s, IsPure (letter s)) (τ : ℝ) :
    (qQueryOn (id : (Fin 5 → Bool) → Fin 5 → Bool)
      (threshold letter τ) (1 / 3) : ℝ) ≤
      (16384 * dualConstant H) * Real.sqrt 5 := qQueryOn_upper H D hL id τ

end MonoidProduct.Tropical.LocalQuery.ParametricThresholdAllLengths
