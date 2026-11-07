import MonoidProduct.Dyck.FixedHeight.GeneralHeightCoefficientRaw
import MonoidProduct.Dyck.FixedHeight.GeneralHeightInduction

set_option linter.style.header false

/-! # Absolute quadratic step exponent for the actual physical induction -/
namespace MonoidProduct.FixedHeight

/-- The actual normalized augmented sampler on the descending horizon tier
has an explicit absolute dyadic coefficient bound. -/
theorem heightRawCoefficient_dyadic (h t : ℕ) (ht : t ≤ h) :
    heightRawCoefficient h t ≤ (2:ℝ)^(2048*(h+(t+1)^2)) :=
  rawCoefficient_dyadic h t _ _ ht
    (generalHeightGapTier_le h (t+1)) (generalHeightDensityTier_le h (t+1))

/-- The full implemented simultaneous induction step, including physical
sampler, potential, product and native-block costs, has this absolute budget. -/
theorem heightStepCoefficient_actual_dyadic (h t : ℕ) (ht : t ≤ h) :
    heightStepCoefficient h t (heightRawCoefficient h t) ≤
      (2:ℝ)^(18496*(h+(t+1)^2)) := by
  exact heightStepCoefficient_dyadic h t 2048 _ ht
    (heightRawCoefficient_nonneg h t) (heightRawCoefficient_dyadic h t ht)

/-- A single absolute constant bounds all actual height-step coefficients.
There are no analytic or physical cost hypotheses in this statement. -/
theorem exists_heightStepCoefficient_bound :
    ∃ c : ℕ, ∀ h t : ℕ, 1 ≤ t → t ≤ h →
      heightStepCoefficient h t (heightRawCoefficient h t) ≤
        (2:ℝ)^(c*(h+(t+1)^2)) := by
  exact ⟨18496, fun h t _ ht => heightStepCoefficient_actual_dyadic h t ht⟩

end MonoidProduct.FixedHeight
