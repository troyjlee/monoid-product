import MonoidProduct.Dyck.M2.EligibleThresholdDetectorMask

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual fresh uniform mixtures of finite stratified detector preparations -/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- Uniform finite mask weights sum to one for a positive block size. -/
theorem stratifiedUniform_sum {k b : ℕ} (hb : 0 < b) :
    (∑ _σ : StratifiedMask k b, (Fintype.card (StratifiedMask k b) : ℝ)⁻¹) = 1 := by
  let : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have hc : (Fintype.card (StratifiedMask k b) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc]

/-- A fresh independent classical mask followed by its actual finite detector. -/
noncomputable def stratifiedPreparationMixture {k b n : ℕ} (hb : 0 < b)
    (P : StratifiedMask k b → Preparation (Fin n) LazyLetter (Option Unit)) :
    Preparation (Fin n) LazyLetter (Option Unit) :=
  Preparation.mixture (fun _ => (Fintype.card (StratifiedMask k b) : ℝ)⁻¹)
    (fun _ => by positivity) (stratifiedUniform_sum hb) P

/-- The actual mixture's measured distribution is exactly the unconditional mask average. -/
theorem stratifiedPreparationMixture_prob {k b n : ℕ} (hb : 0 < b)
    (P : StratifiedMask k b → Preparation (Fin n) LazyLetter (Option Unit))
    (x : M2Word n) (o : Option Unit) :
    (stratifiedPreparationMixture hb P).prob x o = stratifiedAverage (fun σ => (P σ).prob x o) := by
  rw [stratifiedPreparationMixture, Preparation.mixture_prob]
  rw [stratifiedAverage, Fintype.expect_eq_sum_div_card, ← Finset.mul_sum]
  ring

/-- Its actual expected cost is exactly the unconditional mask average. -/
theorem stratifiedPreparationMixture_cost {k b n : ℕ} (hb : 0 < b)
    (P : StratifiedMask k b → Preparation (Fin n) LazyLetter (Option Unit))
    (x : M2Word n) :
    (stratifiedPreparationMixture hb P).cost x = stratifiedAverage (fun σ => (P σ).cost x) := by
  rw [stratifiedPreparationMixture, Preparation.mixture_cost]
  rw [stratifiedAverage, Fintype.expect_eq_sum_div_card, ← Finset.mul_sum]
  ring

end MonoidProduct.M2
