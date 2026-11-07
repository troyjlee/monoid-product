import MonoidProduct.Dyck.FixedHeight.GeneralHeightInductionStep

set_option linter.style.header false
namespace MonoidProduct.FixedHeight

/-- Restrict simultaneous data to fewer retained heights without changing any
physical construction or its common bound. -/
noncomputable def HeightData.truncate {h t u : ℕ} {H : ℝ} (P : HeightData h u H)
    (htu : t ≤ u) : HeightData h t H where
  coefficient_one := P.coefficient_one
  product r hr := P.product r (hr.trans htu)
  product_bound r hr := P.product_bound r (hr.trans htu)
  block r hr := P.block r (hr.trans htu)
  block_bound r hr := P.block_bound r (hr.trans htu)
  eligible r h1 hr := P.eligible r h1 (hr.trans htu)
  negative r h1 hr := P.negative r h1 (hr.trans htu)
  positive r h1 hr := P.positive r h1 (hr.trans htu)
  exponent r h1 hr := P.exponent r h1 (hr.trans htu)

/-- Explicit finite common-coefficient recurrence. Index j corresponds to
retaining all physical data through height j+1. The final construction uses
its actual augmented-raw coefficient for C. -/
noncomputable def heightIterateCoefficient (A : ℝ) (C : ℕ → ℕ → ℝ) (h : ℕ) : ℕ → ℝ
  | 0 => A*(carrierTierLower h 1:ℝ)
  | j+1 => heightStepCoefficient h (j+1) (C h (j+1))*heightIterateCoefficient A C h j

/-- Every stage retains the primitive unit budget. -/
theorem heightIterateCoefficient_one_le (A : ℝ) (C : ℕ → ℕ → ℝ)
    (hA : 1 ≤ A) (hC : ∀ h t, 0 ≤ C h t) (h j : ℕ) :
    1 ≤ heightIterateCoefficient A C h j := by
  induction j with
  | zero =>
    change 1 ≤ A*(carrierTierLower h 1:ℝ)
    apply one_le_mul_of_one_le_of_one_le hA
    have hh := carrierTierLower_ge h 1
    exact_mod_cast (show 1 ≤ carrierTierLower h 1 by omega)
  | succ j ih =>
    exact one_le_mul_of_one_le_of_one_le
      (heightStepCoefficient_one_le h (j+1) (hC h (j+1))) ih

/-- The finite recurrence makes the full product of step multipliers explicit. -/
theorem heightIterateCoefficient_eq_product (A : ℝ) (C : ℕ → ℕ → ℝ) (h j : ℕ) :
    heightIterateCoefficient A C h j =
      (∏ i ∈ Finset.range j, heightStepCoefficient h (i+1) (C h (i+1)))*
        (A*(carrierTierLower h 1:ℝ)) := by
  induction j with
  | zero => simp [heightIterateCoefficient]
  | succ j ih =>
    rw [heightIterateCoefficient,ih,Finset.prod_range_succ]
    ring
end MonoidProduct.FixedHeight
