import MonoidProduct.Dyck.FixedHeight.EligibleOneSamplerChargeEmpty
import MonoidProduct.Dyck.FixedHeight.EligibleOneSamplerChargeProfiles

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # One unchanged original EMPTY verifier across sparse and dense carriers -/
namespace MonoidProduct.FixedHeight.EligibleOneIsolation
open MonoidProduct.M2 CarrierBase MonoidProduct.ColoredInversion
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped CarrierDetectorStage
attribute [local instance] Classical.propDecidable

/-- Setting the EMPTY coefficient to zero leaves all nonempty physical loads unchanged. -/
theorem emptyOneValidityCost_zero {n : ℕ} (b : ℕ) (J : Window) (S : PublicMask)
    (x : M2Word n) : emptyOneValidityCost 0 b J S x = 0 := by
  unfold emptyOneValidityCost
  split_ifs <;> simp

/-- Changing the EMPTY factor changes the raw charge by exactly its measured
EMPTY mass; the nonempty physical verifier is identical in every branch. -/
theorem preparationCharge_original_empty {n : ℕ}
    (P : Preparation (Fin n) LazyLetter (EligibleLiftOutput n)) (x : M2Word n)
    (J : Window) (b b₀ : ℕ) (S S₀ : PublicMask) (K : ℝ) :
    preparationCharge P x (finalValidityCost K b J S x) =
      preparationCharge P x (finalValidityCost 0 b₀ J S₀ x) +
        P.prob x .empty * emptyOneValidityCost K b J S x := by
  have hf (o : EligibleLiftOutput n) : finalValidityCost K b J S x o =
      finalValidityCost 0 b₀ J S₀ x o +
        if o = .empty then emptyOneValidityCost K b J S x else 0 := by
    by_cases ho : o = .empty <;>
      simp [finalValidityCost,ho,emptyOneValidityCost_zero]
  unfold preparationCharge
  simp_rw [hf,mul_add]
  rw [Finset.sum_add_distrib]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

/-- A sampler run on any public carrier can pay the fixed original-carrier
EMPTY factor, without changing or renormalizing its actual output law. -/
theorem sampler_charge_with_original_empty {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (hden : CarrierDensity p.b p.J p.S)
    (D : ℕ) (hD : 0 < D) (hk : 0 < p.k) (ha : 0 < p.a)
    (K : ℝ) (b : ℕ) (S : PublicMask) (x : M2Word n) :
    preparationCharge (sampler p hJ D) x (finalValidityCost K b p.J S x) ≤
      samplerCoefficient p.C D p.e p.a * volumeScale p.b p.k p.W *
        rootEnvelope (CarrierBase.localResetCount x p.J p.S) +
      (sampler p hJ D).prob x .empty * emptyOneValidityCost K b p.J S x := by
  rw [preparationCharge_original_empty (b₀ := p.b) (S₀ := p.S)]
  apply add_le_add _ le_rfl
  have h := sampler_charge_separated p hJ hden D hD hk ha 0 x
  simpa only [emptyOneValidityCost_zero,mul_zero,add_zero] using h

/-- The publicly empty-carrier branch has the same exact transfer identity. -/
theorem sampler_charge_empty_carrier_original {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) (hk : p.k = 0)
    (K : ℝ) (b : ℕ) (S : PublicMask) (x : M2Word n) :
    preparationCharge (sampler p hJ D) x (finalValidityCost K b p.J S x) =
      emptyOneValidityCost K b p.J S x := by
  rw [preparationCharge_original_empty (b₀ := p.b) (S₀ := p.S),
    sampler_charge_empty_carrier p hJ D hk,sampler_empty_probability,
    firstNo_empty_carrier concreteFamily p D hk,emptyOneValidityCost_zero,zero_add,one_mul]

end MonoidProduct.FixedHeight.EligibleOneIsolation
