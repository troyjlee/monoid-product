import MonoidProduct.Dyck.FixedHeight.GeneralSamplerFinishNormalize
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerFinishDenseConfigured

set_option linter.style.header false
namespace MonoidProduct.FixedHeight.GeneralFinish
open MonoidProduct.M2 CarrierBase GeneralSamplerStage GeneralIsolation
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
attribute [local instance] Classical.propDecidable Classical.decEq
variable {q G Δ n : ℕ}

/-- Complete actual per-volume charge from inherited exact duals. All nonempty
work is linear in H on the required physical and residual count profiles.
The sole EMPTY term is exactly the original-family first-NO validity ledger. -/
theorem sampler_charge_dense_profile (A : DetectorFamily q (4*G) (Δ+2))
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
    (T : GeneralTerminal.LowerProductDual q) (hT : T.coefficient ≤ H) (E : EligibleLiftFamily n q p.J p.S) (x : Word n) :
    preparationCharge (sampler A B F p hJ 1024) x (generalSamplerValidityCost E T x) ≤
      samplerChargeCoefficient q G Δ t d*H*perVolumeScale p t d*(1+Real.log (outer_b:ℝ))*
        ((liftCount q p.J p.S x:ℝ)+1)^(-(samplerNu t/2)) +
      (boundedScalePreparation A p 1024).prob x 0*(2*E.load x) := by
  have hc := sampler_charge_dense_configured A B F p hJ outer_b t d hb hphysical ht hd hk H hH hC he ha hδ
    hAn hAp hB hFn hFp T E x
  have hf := fresh_charge_normalized (q:=q) p t d H (by linarith) (liftCount q p.J p.S x)
  have hs := successor_charge_normalized p t d ht (B q le_rfl) T H hH (hB q le_rfl) hT
    (liftCount q p.J p.S x)
  have hL : 1 ≤ 1+Real.log (outer_b:ℝ) := by
    have := Real.log_nonneg (show (1:ℝ) ≤ outer_b by exact_mod_cast hb); linarith
  have hfc : 0 ≤ freshChargeCoefficient q G Δ t d := by
    unfold freshChargeCoefficient inheritedFinderCoefficient
    positivity [finderRoot_nonneg (2*(Δ+2)) 2,samplerAlpha_pos (t+1),
      Real.log_nonneg (by norm_num : (1:ℝ) ≤ 1024)]
  have hsc : 0 ≤ successorChargeCoefficient G := by
    unfold successorChargeCoefficient
    positivity [show 0 < 1-stageEnvelopeRatio by linarith [stageEnvelopeRatio_mem.2]]
  have hps : 0 ≤ perVolumeScale p t d :=
    (CarrierDetectorStage.volumeScale_nonneg p.b p.k p.W).trans (volumeScale_le_perVolumeScale p t d ht)
  have hf' := le_mul_of_one_le_right
    (show 0 ≤ freshChargeCoefficient q G Δ t d*H*perVolumeScale p t d*
      ((liftCount q p.J p.S x:ℝ)+1)^(-(samplerNu t/2)) by positivity) hL
  have hs' := le_mul_of_one_le_right
    (show 0 ≤ successorChargeCoefficient G*H*perVolumeScale p t d*
      ((liftCount q p.J p.S x:ℝ)+1)^(-(samplerNu t/2)) by positivity) hL
  have heq : perVolumeScale p t d = ((p.k:ℝ)*(p.k+p.W))^(1/4:ℝ) := by
    unfold perVolumeScale
    simp only [hphysical,Nat.cast_one,Real.one_rpow,one_mul,Real.log_one,add_zero,one_pow,mul_one]
  rw [← heq] at hc
  unfold samplerChargeCoefficient
  nlinarith

end MonoidProduct.FixedHeight.GeneralFinish
