import MonoidProduct.Tropical.FiniteThresholdBottom

set_option linter.style.header false

/-! Public floors include all-bottom and empty domains without oracle advice. -/
namespace MonoidProduct.Tropical.FiniteThresholdBottom

example : lowerFloor (fun _ : Empty => (⊥ : Trop)) = -1 := by
  simp [lowerFloor]

example : lowerFloor (fun _ : Bool => (⊥ : Trop)) = -1 := by
  simp [lowerFloor]

-- Arbitrarily negative finite values remain distinguishable from missing output.
example (x : Bool) :
    (lowerFloor (fun b : Bool => if b then ((-1000000 : ℝ) : Trop) else (⊥ : Trop)) : Trop) <
      (if x then ((-1000000 : ℝ) : Trop) else (⊥ : Trop)) ↔ x = true := by
  rw [lowerFloor_iff]
  cases x <;> simp

end MonoidProduct.Tropical.FiniteThresholdBottom
