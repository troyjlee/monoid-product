import MonoidProduct.Tropical.WidthFourFullProduct

set_option linter.style.header false

/-! Exact matrix reconstruction and zero-word query-factor regressions. -/
namespace MonoidProduct.Tropical.WidthFourFullProduct
open QuantumQueryComplexity LocalQuery

-- Reconstruction is a kernel identity even for matrices that are not triangular.
example (M N : TMat 4) (hp : properEntries M = properEntries N)
    (ht : M 0 3 = N 0 3) : M = N := (matrix_eq_iff_proper_top M N).mpr ⟨hp, ht⟩

example (M : TMat 4) : properEntries M 0 3 = ⊥ := by simp [properEntries]

example {S : Type} [Fintype S] [DecidableEq S] {letter : S → TMat 4}
    (hL : ∀ s, IsPure (letter s)) : HasDual (linProd letter 0) 0 := by
  simpa only [Nat.cast_zero, Real.sqrt_zero, mul_zero] using hasDual hL 0

end MonoidProduct.Tropical.WidthFourFullProduct
