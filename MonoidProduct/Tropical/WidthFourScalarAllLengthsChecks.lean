import MonoidProduct.Tropical.WidthFourScalarAllLengths

set_option linter.style.header false

/-! Length and empty-output regressions for the actual scalar construction. -/
namespace MonoidProduct.Tropical.WidthFourScalar
open QuantumQueryComplexity

example : 3 ≤ 256 ^ (Nat.log 256 3 + 1) ∧
    256 ^ (Nat.log 256 3 + 1) ≤ 256 * 3 := power_envelope (by decide)

example : 257 ≤ 256 ^ (Nat.log 256 257 + 1) ∧
    256 ^ (Nat.log 256 257 + 1) ≤ 256 * 257 := power_envelope (by decide)

example {S : Type} [Fintype S] [DecidableEq S] (letter : S → TMat 4)
    (x : Fin 0 → S) : linProd letter 0 x 0 3 = ⊥ := rfl

-- The zero-length theorem has a literal zero dual budget.
example {S : Type} [Fintype S] [DecidableEq S] {letter : S → TMat 4}
    (hL : ∀ s, IsPure (letter s)) :
    HasDual (fun x : Fin 0 → S => linProd letter 0 x 0 3) 0 := by
  simpa only [Nat.cast_zero, Real.sqrt_zero, mul_zero] using scalar_hasDual hL 0

end MonoidProduct.Tropical.WidthFourScalar
