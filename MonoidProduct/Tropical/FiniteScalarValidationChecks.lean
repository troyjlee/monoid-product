import MonoidProduct.Tropical.FiniteScalarValidation

set_option linter.style.header false

/-! Scalar cut regressions cover gaps, unattained proposals and bottom. -/
namespace MonoidProduct.Tropical.FiniteScalarValidation

-- A public midpoint distinguishes adjacent possible negative outputs exactly.
example (x : Bool) :
    (((-199 / 2 : ℝ) : Trop) < (if x then ((-99 : ℝ) : Trop) else ((-100 : ℝ) : Trop)) ∧
      ¬ ((-99 : ℝ) : Trop) < (if x then ((-99 : ℝ) : Trop) else ((-100 : ℝ) : Trop))) ↔
      (if x then ((-99 : ℝ) : Trop) else ((-100 : ℝ) : Trop)) = ((-99 : ℝ) : Trop) := by
  cases x <;> norm_num

-- A proposal need not belong to the possible output alphabet.
example (x : Bool) :
    (if x then ((-99 : ℝ) : Trop) else ((-100 : ℝ) : Trop)) ≠ (0 : ℝ) := by
  cases x <;> norm_num

-- A bottom output cannot pass a finite lower-cut test.
example (a b : ℝ) : ¬ ((b : Trop) < ⊥ ∧ ¬ (a : Trop) < ⊥) := by simp

end MonoidProduct.Tropical.FiniteScalarValidation
