import MonoidProduct.Dyck.FixedHeight.GeneralSamplerPivotProfile
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerFinishAverage
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostCoefficient
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostDense

set_option linter.style.header false
namespace MonoidProduct.FixedHeight.GeneralFinish
open MonoidProduct.M2 CarrierBase GeneralSamplerStage GeneralIsolation
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
attribute [local instance] Classical.propDecidable Classical.decEq
variable {q G Δ n : ℕ}

/-- Actual configured sampler charge, separating the original-family EMPTY
ledger and exposing all three explicit physical contributions. The scale
estimator's count logarithms are already absorbed at the residual exponent. -/
theorem sampler_charge_dense_configured (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi)
    (outer_b t d : ℕ) (hb : 0 < outer_b) (hphysical : p.b=1) (ht : 1 ≤ t) (hd : d ≤ 2*t) (hk : 0 < p.k)
    (H : ℝ) (hH : 1 ≤ H) (hC : p.C=64) (he : p.e=samplerAccuracy outer_b) (ha : p.a=8)
    (hδ : A.exponent=heightDelta t)
    (hAn : ∀ b, 0 < b → A.negative b=H*(b:ℝ)^heightTheta t*(1+Real.log (b:ℝ))^d)
    (hAp : ∀ b, 0 < b → A.positive b=H*(1+Real.log (b:ℝ))^d)
    (hB : ∀ r hr, (B r hr).coefficient ≤ H)
    (hFn : ∀ b, 0 < b → ∀ r hr, (F r hr).negative b ≤ H*(b:ℝ)^heightTheta t*(1+Real.log (b:ℝ))^d)
    (hFp : ∀ b, 0 < b → ∀ r hr, (F r hr).positive b ≤ H*(1+Real.log (b:ℝ))^d)
    (T : GeneralTerminal.LowerProductDual q) (E : EligibleLiftFamily n q p.J p.S) (x : Word n) :
    preparationCharge (sampler A B F p hJ 1024) x (generalSamplerValidityCost E T x) ≤
      2*(2:ℝ)^(88*(t+1)^2)*H*((p.k:ℝ)*(p.k+p.W))^(1/4:ℝ)*(1+Real.log (outer_b:ℝ))*
        ((liftCount q p.J p.S x:ℝ)+1)^(-(samplerNu t/2)) +
      32*freshProfileCoefficient (q:=q) p 1024 t (inheritedFinderCoefficient q Δ H)*
        ((liftCount q p.J p.S x:ℝ)+1)^(-(samplerNu t/2))*
        (1+Real.log ((1024:ℝ)*p.b))^d*((d.factorial:ℝ)*(4/samplerAlpha (t+1))^(d+1)) +
      (24*successorCoefficient G 1024 (B q le_rfl) T/(1-stageEnvelopeRatio))*
        CarrierDetectorStage.volumeScale p.b p.k p.W*rootEnvelope (liftCount q p.J p.S x) +
      (boundedScalePreparation A p 1024).prob x 0*(2*E.load x) := by
  have hapos : 0 < p.a := by omega
  have hc := sampler_charge_separated A B F p hJ 1024 (by decide) hk hapos T E x
  have hnu : samplerNu t/2 ≤ 1 := by
    have hh := (samplerNu_le_alpha ht).trans (samplerAlpha_le_one t)
    linarith [samplerNu_pos t]
  have hpiv := pivotSampler_cost_from_duals A B F p hJ 1024 t d (by decide) hk hapos H
    (samplerNu t/2) hH (heightTheta_nonneg ht) (by positivity [samplerNu_pos t]) hnu
    (by linarith [samplerNu_le_alpha ht]) hB hFn hFp x
  have hs := boundedScalePreparation_cost_dense A p outer_b t d hb ht H (by linarith) hk hphysical hC he ha hδ hAn hAp x
  have hz : (1:ℝ) ≤ (liftCount q p.J p.S x:ℝ)+1 := by have := Nat.cast_nonneg (α:=ℝ) (liftCount q p.J p.S x); linarith
  have hl := configured_sampler_count_profile_dyadic hz t d hd
  have hf : 0 ≤ H*((p.k:ℝ)*(p.k+p.W))^(1/4:ℝ)*(1+Real.log (outer_b:ℝ)) := by
    have := Real.log_nonneg (show (1:ℝ) ≤ outer_b by exact_mod_cast hb)
    positivity
  have hmul := mul_le_mul_of_nonneg_left hl hf
  have hscale : (boundedScalePreparation A p 1024).cost x ≤
      (2:ℝ)^(88*(t+1)^2)*H*((p.k:ℝ)*(p.k+p.W))^(1/4:ℝ)*(1+Real.log (outer_b:ℝ))*
        ((liftCount q p.J p.S x:ℝ)+1)^(-(samplerNu t/2)) := by
    apply hs.trans
    convert hmul using 1 <;> ring
  linarith
end MonoidProduct.FixedHeight.GeneralFinish
