import MonoidProduct.Dyck.FixedHeight.GeneralSamplerFinishNormalize

set_option linter.style.header false
namespace MonoidProduct.FixedHeight.GeneralFinish
open MonoidProduct.M2 CarrierBase GeneralSamplerStage GeneralIsolation
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
attribute [local instance] Classical.propDecidable Classical.decEq
variable {q G Δ n : ℕ}

/-- Complete actual per-volume charge from inherited exact duals. All nonempty
work is linear in H on the required physical and residual count profiles.
The sole EMPTY term is exactly the original-family first-NO validity ledger. -/
theorem sampler_charge_profile (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi)
    (t d : ℕ) (ht : 1 ≤ t) (hd : d ≤ 2*t) (hk : 0 < p.k)
    (H : ℝ) (hH : 1 ≤ H) (hC : p.C=64) (he : p.e=samplerAccuracy p.b) (ha : p.a=8)
    (hδ : A.exponent=heightDelta t)
    (hAn : ∀ b, 0 < b → A.negative b=H*(b:ℝ)^heightTheta t*(1+Real.log (b:ℝ))^d)
    (hAp : ∀ b, 0 < b → A.positive b=H*(1+Real.log (b:ℝ))^d)
    (hB : ∀ r hr, (B r hr).coefficient ≤ H)
    (hFn : ∀ b, 0 < b → ∀ r hr, (F r hr).negative b ≤ H*(b:ℝ)^heightTheta t*(1+Real.log (b:ℝ))^d)
    (hFp : ∀ b, 0 < b → ∀ r hr, (F r hr).positive b ≤ H*(1+Real.log (b:ℝ))^d)
    (T : GeneralTerminal.LowerProductDual q) (hT : T.coefficient ≤ H) (E : EligibleLiftFamily n q p.J p.S) (x : Word n) :
    preparationCharge (sampler A B F p hJ 1024) x (generalSamplerValidityCost E T x) ≤
      samplerChargeCoefficient q G Δ t d*H*perVolumeScale p t d*
        ((liftCount q p.J p.S x:ℝ)+1)^(-(samplerNu t/2)) +
      (boundedScalePreparation A p 1024).prob x 0*(2*E.load x) := by
  have hc := sampler_charge_configured A B F p hJ t d ht hd hk H hH hC he ha hδ
    hAn hAp hB hFn hFp T E x
  have hf := fresh_charge_normalized (q:=q) p t d H (by linarith) (liftCount q p.J p.S x)
  have hs := successor_charge_normalized p t d ht (B q le_rfl) T H hH (hB q le_rfl) hT
    (liftCount q p.J p.S x)
  unfold samplerChargeCoefficient perVolumeScale at *
  nlinarith

end MonoidProduct.FixedHeight.GeneralFinish
