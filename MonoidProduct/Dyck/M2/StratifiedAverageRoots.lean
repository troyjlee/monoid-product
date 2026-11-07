import MonoidProduct.Dyck.M2.StratifiedPhysical

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Unconditional root-moment bounds over fresh stratified masks -/
namespace MonoidProduct.M2

/-- Cauchy--Schwarz bounds the mean square root by the square root of the mean. -/
theorem stratifiedAverage_sqrt_le {k b : ℕ} (hb : 0 < b)
    (f : StratifiedMask k b → ℝ) (hf : ∀ σ, 0 ≤ f σ) :
    stratifiedAverage (fun σ => Real.sqrt (f σ)) ≤ Real.sqrt (stratifiedAverage f) := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : StratifiedMask k b => (1 : ℝ)) (fun σ => Real.sqrt (f σ))
  simp only [one_mul, one_pow, Real.sq_sqrt (hf _)] at h
  change (stratifiedAverage (fun σ => Real.sqrt (f σ))) ^ 2 ≤
    stratifiedAverage (fun _ : StratifiedMask k b => (1 : ℝ)) * stratifiedAverage f at h
  rw [stratifiedAverage_const hb, one_mul] at h
  exact Real.le_sqrt_of_sq_le h

/-- Applying Cauchy--Schwarz twice gives the fourth-root mean bound. -/
theorem stratifiedAverage_fourthRoot_le {k b : ℕ} (hb : 0 < b)
    (f : StratifiedMask k b → ℝ) (hf : ∀ σ, 0 ≤ f σ) :
    stratifiedAverage (fun σ => Real.sqrt (Real.sqrt (f σ))) ≤
      Real.sqrt (Real.sqrt (stratifiedAverage f)) :=
  (stratifiedAverage_sqrt_le hb (fun σ => Real.sqrt (f σ))
    (fun σ => Real.sqrt_nonneg _)).trans
    (Real.sqrt_le_sqrt (stratifiedAverage_sqrt_le hb f hf))

/-- The finder's pointwise physical-volume work is averaged before imposing
any successful-mask or isolation condition. -/
theorem stratifiedAverage_fourthRoot_volume {k b : ℕ} (hb : 0 < b)
    (x : M2Word (k * b)) (n W : ℝ) (hn : 0 ≤ n) (hW : 0 ≤ W) :
    stratifiedAverage (fun σ : StratifiedMask k b =>
      Real.sqrt (Real.sqrt (n * (W +
        (eligibleVolume (extendWord x) (hostWindow (k * b)) (stratifiedPhysicalMask σ) : ℝ))))) ≤
      Real.sqrt (Real.sqrt (n * (W + k))) := by
  apply (stratifiedAverage_fourthRoot_le hb _ (fun σ => by positivity)).trans
  apply Real.sqrt_le_sqrt
  apply Real.sqrt_le_sqrt
  rw [stratifiedAverage_mul, stratifiedAverage_add, stratifiedAverage_const hb]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (stratifiedPhysicalVolume_average hb x)) hn

end MonoidProduct.M2
