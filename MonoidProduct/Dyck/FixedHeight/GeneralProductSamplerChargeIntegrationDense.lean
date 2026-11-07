import MonoidProduct.Dyck.FixedHeight.GeneralProductSamplerChargeIntegration
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostCoefficient

set_option linter.style.header false
namespace MonoidProduct.FixedHeight.GeneralTerminal
open MonoidProduct.M2 CarrierBase GeneralSamplerStage GeneralIsolation
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped MonoidProduct.ColoredInversion
open CarrierDetectorStage (volumeScale)
attribute [local instance] Classical.decEq Classical.propDecidable
variable {q G Δ n : ℕ}

/-- At the dense physical root the fourth-root volume cost is a square root of length. -/
theorem dense_volumeScale_le (n v : ℕ) :
    volumeScale 1 n (v*n) ≤ ((v:ℝ)+1)*Real.sqrt (n:ℝ) := by
  unfold volumeScale
  simp only [Nat.cast_one,Real.one_rpow,one_mul,Nat.cast_mul]
  rw [show (n:ℝ)*((n:ℝ)+(v:ℝ)*n) = ((v:ℝ)+1)*((n:ℝ)^2) by ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity)]
  norm_num only [Nat.cast_ofNat,show (2:ℝ)*(1/4)=1/2 by norm_num]
  rw [← Real.sqrt_eq_rpow]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  calc
    ((v:ℝ)+1)^(1/4:ℝ) ≤ ((v:ℝ)+1)^(1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by have := Nat.cast_nonneg (α:=ℝ) v; linarith) (by norm_num)
    _ = _ := Real.rpow_one _

/-- The residual height exponent always fits the verified hull/terminal envelope. -/
theorem samplerNu_half_le_eighth {t : ℕ} (ht : 1 ≤ t) : samplerNu t/2 ≤ 1/8 := by
  have h : samplerNu t ≤ (1/4:ℝ)^1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
  norm_num at h
  linarith

/-- Uniform absolute terminal coefficient for every cap at most512. -/
noncomputable def fixedProductTerminalCoefficient : ℝ :=
  3*(2*8192*10601+2*10600)*(5:ℝ)^512

/-- Fixed bounded-count native terminal and exact verification remain linear
in the preceding full-product and block coefficient. -/
theorem productTerminalChargeConstant_linear (B : NativeBlockFamily q)
    (D : LowerProductDual q) (M : ℕ) (hM : M ≤ 512) (H : ℝ)
    (hH : 1 ≤ H) (hB : B.coefficient ≤ H) (hD : D.coefficient ≤ H) :
    productTerminalChargeConstant B D M ≤ fixedProductTerminalCoefficient * H := by
  have hp := boundedTerminalPreparationConstant_le_fixed B D M hM
  have hd := boundedTerminalConstant_le_fixed B D M hM
  have hs : B.coefficient + D.coefficient + 1 ≤ 3*H := by linarith
  have hm := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ (2*8192*10601+2*10600)*(5:ℝ)^512 by positivity)
  have hh := add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))
  apply hh.trans
  convert hm using 1 <;> (try simp only [fixedProductTerminalCoefficient]) <;> ring

/-- Explicit dense-root finishing coefficient; it is independent of the prior cost H. -/
noncomputable def denseProductFinishCoefficient (G cap v : ℕ) : ℝ :=
  24*fixedProductTerminalCoefficient +
    (24*40*(((G:ℝ)+1)*(1+(1073741824:ℝ)+3*(2048*cap)))/(1-stageEnvelopeRatio))*((v:ℝ)+1)

/-- All actual root terminal/hull finishing work obeys the residual count profile,
with an explicit coefficient linear in the preceding induction constant. -/
theorem productFinish_dense_linear (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (hk : 0 < p.k)
    (ha : 0 < p.a) (D : LowerProductDual q) (hq : 0 < q)
    (M v : ℕ) (hM : M ≤ 512) (hb : p.b = 1) (hkn : p.k = n) (hW : p.W = v*n)
    (H : ℝ) (hH : 1 ≤ H) (hB : (B q le_rfl).coefficient ≤ H) (hD : D.coefficient ≤ H)
    (t : ℕ) (ht : 1 ≤ t) (x : Word n) :
    prepExpectation (pivotSampler A B F p hJ 1024) x
      (fun h => preparationCharge (pivotProductFinish hq (B q le_rfl) D M p (p.scaleDepth 1024) h) x
        (finalValidityCost (B q le_rfl) D M)) ≤
      denseProductFinishCoefficient G 1024 v * H * Real.sqrt (n:ℝ) *
        countEnvelope (samplerNu t/2) (liftCount q p.J p.S x) := by
  have hf := productFinish_count_envelope A B F p hJ 1024 (by decide) hk ha D hq M
    (samplerNu t/2) (samplerNu_half_le_eighth ht) x
  rw [hb,hkn,hW] at hf
  have hterm := productTerminalChargeConstant_linear (B q le_rfl) D M hM H hH hB hD
  have hevent : eventValidityConstant D ≤ 40*H := by
    unfold eventValidityConstant
    linarith
  let K : ℝ := ((G:ℝ)+1)*(1+(1073741824:ℝ)+3*(2048*1024))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hden : 0 < 1-stageEnvelopeRatio := sub_pos.mpr stageEnvelopeRatio_mem.2
  have hhull : 24*productHullCoefficient G 1024 D/(1-stageEnvelopeRatio) ≤
      24*40*K/(1-stageEnvelopeRatio)*H := by
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hevent hK)
      (show 0 ≤ 24/(1-stageEnvelopeRatio) by positivity)
    convert hh using 1 <;> (try simp only [productHullCoefficient, K]) <;> ring
  have hleft := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hterm (by norm_num : (0:ℝ) ≤ 24)) (Real.sqrt_nonneg (n:ℝ))
  have hright := mul_le_mul hhull (dense_volumeScale_le n v)
    (CarrierDetectorStage.volumeScale_nonneg 1 n (v*n))
    (show 0 ≤ 24*40*K/(1-stageEnvelopeRatio)*H by positivity)
  apply hf.trans
  have hadd := add_le_add hleft hright
  have hm := mul_le_mul_of_nonneg_right hadd
    (countEnvelope_pos (samplerNu t/2) (liftCount q p.J p.S x)).le
  convert hm using 1 <;> (try simp only [denseProductFinishCoefficient, K]) <;> ring

/-- The actual dense first-NO estimator has the half-count exponent after
logarithm absorption, with a quadratic binary loss and linear prior coefficient. -/
theorem productScale_dense_linear (A : DetectorFamily q (4*G) (Δ+2))
    (p : Parameters G Δ n) (t d v : ℕ) (ht : 1 ≤ t) (hd : d ≤ 2*t)
    (H : ℝ) (hH : 0 ≤ H) (hk : 0 < p.k) (hb : p.b = 1)
    (hkn : p.k = n) (hW : p.W = v*n) (hC : p.C = 64) (he : p.e = 8) (ha : p.a = 8)
    (hδ : A.exponent = heightDelta t)
    (hnegative : ∀ b, 0 < b → A.negative b =
      H*(b:ℝ)^heightTheta t*(1+Real.log (b:ℝ))^d)
    (hpositive : ∀ b, 0 < b → A.positive b = H*(1+Real.log (b:ℝ))^d) (x : Word n) :
    (boundedScalePreparation A p 1024).cost x ≤
      ((2:ℝ)^(88*(t+1)^2)*((v:ℝ)+1))*H*Real.sqrt (n:ℝ)*
        countEnvelope (samplerNu t/2) (liftCount q p.J p.S x) := by
  have hac : p.e = samplerAccuracy p.b := by simp [hb,he,samplerAccuracy]
  have hc := boundedScalePreparation_cost_configured A p t d ht H hH hk hC hac ha
    hδ hnegative hpositive x
  rw [hb,hkn,hW] at hc
  simp only [Nat.cast_one,Real.one_rpow,Real.log_one,add_zero,one_pow,mul_one] at hc
  have hlog := configured_sampler_count_profile_dyadic
    (show (1:ℝ) ≤ (liftCount q p.J p.S x:ℝ)+1 by
      have := Nat.cast_nonneg (α:=ℝ) (liftCount q p.J p.S x); linarith) t d hd
  have hvol := dense_volumeScale_le n v
  simp only [volumeScale,Nat.cast_one,Real.one_rpow,one_mul] at hvol
  have hmul := mul_le_mul hlog hvol (by positivity)
    (show 0 ≤ (2:ℝ)^(88*(t+1)^2)*((liftCount q p.J p.S x:ℝ)+1)^(-(samplerNu t/2)) by positivity)
  have hm := mul_le_mul_of_nonneg_right hmul hH
  apply hc.trans
  convert hm using 1 <;> (try simp only [countEnvelope]) <;> ring

end MonoidProduct.FixedHeight.GeneralTerminal
