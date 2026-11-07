import MonoidProduct.Dyck.FixedHeight.GeneralProductTransferPivot
import MonoidProduct.Dyck.FixedHeight.HeightCoefficientPotential

set_option linter.style.header false
namespace MonoidProduct.FixedHeight.GeneralTerminal
open QuantumQueryComplexity

/-- Explicit bounded-potential coefficient for the concrete sampler's fixed
validity/progress mass and fixed terminal cap512. -/
noncomputable def productBoundaryBudget (C ε : ℝ) : ℝ :=
  C*5000000 + C*25000000000000*513/ε

/-- The actual fixed progress mass pays the bounded potential with a coefficient
linear in the raw sampler charge and one reciprocal count exponent. -/
theorem productBoundaryBudget_payment (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    C/(1/5000000) ≤ (1/5000000)*(C*25000000000000*513/ε)*countEnvelopeGain ε 512 := by
  have hg := countEnvelopeGain_lower hε.le 512 (by decide)
  norm_num only [Nat.cast_ofNat] at hg
  have hm := mul_le_mul_of_nonneg_left hg
    (show 0 ≤ (1/5000000:ℝ)*(C*25000000000000*513/ε) by positivity)
  have he : (1/5000000:ℝ)*(C*25000000000000*513/ε)*(ε/513) = C/(1/5000000) := by
    field_simp
    <;> ring
  exact he ▸ hm

/-- Construct actual full native product circuits from the concrete sampler's
uniform separator Grams. All bounded-potential payment is discharged explicitly. -/
theorem exists_nativeProduct_of_fixed_separator {q : ℕ} (C ε : ℝ)
    (hC : 0 ≤ C) (hε : 0 < ε)
    (hsep : ∀ n, 0 < n → Nonempty (GeneralBoundary.SeparatorGramData (k:=q+1)
      (finiteEventCount q) n 512 ε (C/(1/5000000)) (1/5000000))) :
    ∀ n, ∃ A : GeneralBoundary.NativeProductCircuit (q+1) n,
      A.Correct (1/3) ∧ (A.queries:ℝ) ≤
        (8192*(1+12*(q+2:ℝ)^2*atomicWidth (q+1)*productBoundaryBudget C ε))*Real.sqrt (n:ℝ) := by
  let β := C*25000000000000*513/ε
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hα : β + C/(1/5000000) ≤ productBoundaryBudget C ε := by
    unfold productBoundaryBudget β
    ring_nf
    exact le_rfl
  have hz := GeneralBoundary.hasDual_lazyZero_sqrt_of_profileData
    512 (C/(1/5000000)) (1/5000000) (productBoundaryBudget C ε) β
    hε.le (by decide) hβ (by positivity) (by norm_num) hα
    (productBoundaryBudget_payment C ε hC hε) hsep
  have hbudget : 0 ≤ productBoundaryBudget C ε := by unfold productBoundaryBudget; positivity
  intro n
  obtain ⟨A,hA,hcap⟩ := GeneralBoundary.exists_nativeProduct_of_lazyZero n
    (productBoundaryBudget C ε) hbudget (hz _)
  refine ⟨A,hA,?_⟩
  convert hcap using 1 <;> push_cast <;> ring

/-- The same constructed root gives an exact native product dual, retained for
the next height rather than discarded after circuit extraction. -/
theorem product_hasDual_of_fixed_separator {q : ℕ} (C ε : ℝ)
    (hC : 0 ≤ C) (hε : 0 < ε)
    (hsep : ∀ n, 0 < n → Nonempty (GeneralBoundary.SeparatorGramData (k:=q+1)
      (finiteEventCount q) n 512 ε (C/(1/5000000)) (1/5000000))) :
    ∀ n, HasDual (orderedProd : (Fin n → DyckNF (q+1)) → DyckNF (q+1))
      ((12*(q+2:ℝ)^2*atomicWidth (q+1)*productBoundaryBudget C ε)*Real.sqrt (n:ℝ)) := by
  let β := C*25000000000000*513/ε
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hα : β + C/(1/5000000) ≤ productBoundaryBudget C ε := by
    unfold productBoundaryBudget β
    ring_nf
    exact le_rfl
  have hz := GeneralBoundary.hasDual_lazyZero_sqrt_of_profileData
    512 (C/(1/5000000)) (1/5000000) (productBoundaryBudget C ε) β
    hε.le (by decide) hβ (by positivity) (by norm_num) hα
    (productBoundaryBudget_payment C ε hC hε) hsep
  have hbudget : 0 ≤ productBoundaryBudget C ε := by unfold productBoundaryBudget; positivity

  intro n
  have hd := GeneralBoundary.product_hasDual_sqrt_of_lazyZero (k:=q+1) n
    (productBoundaryBudget C ε) hbudget (hz _)
  convert hd using 1 <;> push_cast <;> ring

/-- The explicitly paid bounded potential is exactly linear in the raw charge. -/
theorem productBoundaryBudget_mul (C H ε : ℝ) :
    productBoundaryBudget (C*H) ε = productBoundaryBudget C ε*H := by
  unfold productBoundaryBudget
  ring

end MonoidProduct.FixedHeight.GeneralTerminal
