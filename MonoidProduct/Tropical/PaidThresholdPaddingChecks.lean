import MonoidProduct.Tropical.PaidThresholdPadding

set_option linter.style.header false

/-! Empty, singleton, and non-power-of-two padding regressions and axiom guards. -/
namespace MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding
open QuantumQueryComplexity

example (letter : Bool → TMat 4) (τ : ℝ) :
    HasDual (threshold letter τ (n := 0)) 0 := hasDual_zero letter τ

example (letter : Bool → TMat 4) (x : Fin 3 → Bool) :
    linProd (optLetter letter) 4 (padWord 4 x) = linProd letter 3 x :=
  linProd_padWord letter (by omega) x

example (letter : Bool → TMat 4) (τ : ℝ) (x : Fin 5 → Bool) :
    PaidRootComposition.threshold (optLetter letter) τ (padWord (2 ^ 3) x) =
      threshold letter τ x := threshold_padWord letter τ (by norm_num) x

example (x : Fin 3 → Bool) : padWord 4 x 3 = none := by
  simp [padWord]

example (x : Fin 3 → Bool) : padWord 4 x 2 = some (x 2) := by
  simp [padWord]

example : Real.sqrt ((2 ^ (Nat.log 2 1 + 1) : ℕ) : ℝ) ≤ 2 * Real.sqrt 1 :=
  by simpa only [Nat.cast_one] using sqrt_dyadic_envelope (n := 1) Nat.zero_lt_one

example : Real.sqrt ((2 ^ (Nat.log 2 7 + 1) : ℕ) : ℝ) ≤ 2 * Real.sqrt 7 :=
  by simpa using sqrt_dyadic_envelope (n := 7) (by norm_num)

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.pure_optLetter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.pure_optLetter
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.linProd_padWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.linProd_padWord
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.threshold_padWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.threshold_padWord
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.hasDual_of_padded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.hasDual_of_padded
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.threshold_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.threshold_zero
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.hasDual_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.hasDual_zero
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.dyadic_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.dyadic_envelope
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.sqrt_dyadic_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.sqrt_dyadic_envelope
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.hasDual_all_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.hasDual_all_lengths
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.profile_all_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding.profile_all_lengths

end MonoidProduct.Tropical.LocalQuery.PaidThresholdPadding
