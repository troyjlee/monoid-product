import MonoidProduct.Dyck.FixedHeight.GeneralSamplerFinishConfigured

set_option linter.style.header false
namespace MonoidProduct.FixedHeight.GeneralFinish
open MonoidProduct.M2 CarrierBase GeneralSamplerStage GeneralIsolation
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
variable {q G Δ n : ℕ}

/-- The total nonempty verifier is linear in the lower full-product dual. -/
theorem generalLiftValidityConstant_le (T : GeneralTerminal.LowerProductDual q)
    (H : ℝ) (hH : 1 ≤ H) (hT : T.coefficient ≤ H) :
    generalLiftValidityConstant T ≤ 264*H := by
  unfold generalLiftValidityConstant GeneralTerminal.eventValidityConstant generalEventWindowConstant
  linarith

/-- The successor and verifier coefficient is linear in the inherited budget. -/
theorem successorCoefficient_le (G D : ℕ) (B : NativeBlockFamily q)
    (T : GeneralTerminal.LowerProductDual q) (H : ℝ) (hH : 1 ≤ H)
    (hB : B.coefficient ≤ H) (hT : T.coefficient ≤ H) :
    successorCoefficient G D B T ≤
      6024*(((G:ℝ)+1)*(1+(1073741824:ℝ)+3*(2048*D)))*H := by
  have hs : generalEventSearchConstant B ≤ 80*H := by
    unfold generalEventSearchConstant; linarith
  have hv := generalLiftValidityConstant_le T H hH hT
  have hh : 72*generalEventSearchConstant B+generalLiftValidityConstant T ≤ 6024*H := by linarith
  have hm := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ ((G:ℝ)+1)*(1+(1073741824:ℝ)+3*(2048*D)) by positivity)
  unfold successorCoefficient
  convert hm using 1 <;> ring

/-- Residual source count decay dominates the fixed successor envelope. -/
theorem rootEnvelope_le_residual (t s : ℕ) (ht : 1 ≤ t) :
    rootEnvelope s ≤ ((s:ℝ)+1)^(-(samplerNu t/2)) := by
  have hν : samplerNu t ≤ 1/4 := by
    have hh := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num : (1/4:ℝ) ≤ 1) ht
    simpa [samplerNu] using hh
  unfold rootEnvelope
  apply Real.rpow_le_rpow_of_exponent_le (by have := Nat.cast_nonneg (α:=ℝ) s; linarith)
  linarith

/-- Constant enlargement of the physical scale costs only a public logarithmic factor. -/
theorem stronger_log_le (b d : ℕ) (hb : 0 < b) :
    (1+Real.log ((1024:ℝ)*b))^d ≤
      (1+Real.log (1024:ℝ))^d*(1+Real.log (b:ℝ))^(d+1) := by
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hbLog := Real.log_nonneg hb1
  have hh := pow_le_pow_left₀
    (show 0 ≤ 1+Real.log ((1024:ℝ)*b) by
      have := Real.log_nonneg (show (1:ℝ) ≤ 1024*b by linarith); linarith)
    (one_add_log_mul_le (by norm_num : (1:ℝ) ≤ 1024) hb1) d
  rw [mul_pow] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 1+Real.log (b:ℝ)) (Nat.le_succ d))
  positivity [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 1024)]

/-- The required common physical per-volume scale. -/
noncomputable def perVolumeScale (p : Parameters G Δ n) (t d : ℕ) : ℝ :=
  (p.b:ℝ)^(heightTheta t/2+1/4)*((p.k:ℝ)*(p.k+p.W))^(1/4:ℝ)*
    (1+Real.log (p.b:ℝ))^(d+1)

noncomputable def freshChargeCoefficient (q G Δ t d : ℕ) : ℝ :=
  32*inheritedFinderCoefficient q Δ 1*((GeneralFinder.finderRounds (Δ+2) q:ℝ)+64)*
    (((G:ℝ)+1)*(1+(1073741824:ℝ)+3*(2048*1024)))*
    (1024:ℝ)^(heightTheta t/2)*(1+Real.log (1024:ℝ))^d*
    ((d.factorial:ℝ)*(4/samplerAlpha (t+1))^(d+1))

/-- The fresh finder term has the common scale with no loss of count decay. -/
theorem fresh_charge_normalized (p : Parameters G Δ n) (t d : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (s : ℕ) :
    32*freshProfileCoefficient (q:=q) p 1024 t (inheritedFinderCoefficient q Δ H)*
      ((s:ℝ)+1)^(-(samplerNu t/2))*(1+Real.log ((1024:ℝ)*p.b))^d*
      ((d.factorial:ℝ)*(4/samplerAlpha (t+1))^(d+1)) ≤
    freshChargeCoefficient q G Δ t d * H * perVolumeScale p t d *
      ((s:ℝ)+1)^(-(samplerNu t/2)) := by
  have hh := stronger_log_le p.b d p.density.scale_pos
  have hc : 0 ≤ 32*freshProfileCoefficient (q:=q) p 1024 t (inheritedFinderCoefficient q Δ H)*
      ((s:ℝ)+1)^(-(samplerNu t/2))*
      ((d.factorial:ℝ)*(4/samplerAlpha (t+1))^(d+1)) := by
    unfold freshProfileCoefficient inheritedFinderCoefficient
    positivity [finderRoot_nonneg (2*(Δ+2)) 2,CarrierDetectorStage.volumeScale_nonneg p.b p.k p.W,
      samplerAlpha_pos (t+1)]
  have hm := mul_le_mul_of_nonneg_left hh hc
  have hb : (0:ℝ) < p.b := by exact_mod_cast p.density.scale_pos
  unfold freshChargeCoefficient freshProfileCoefficient inheritedFinderCoefficient perVolumeScale
    CarrierDetectorStage.volumeScale at *
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1024) hb.le] at hm ⊢
  rw [Real.rpow_add hb]
  convert hm using 1 <;> norm_num only [mul_one,Nat.cast_add,Nat.cast_ofNat] <;> ring

/-- The common scale also pays the fixed successor fourth root. -/
theorem volumeScale_le_perVolumeScale (p : Parameters G Δ n) (t d : ℕ) (ht : 1 ≤ t) :
    CarrierDetectorStage.volumeScale p.b p.k p.W ≤ perVolumeScale p t d := by
  have hb : (1:ℝ) ≤ p.b := by exact_mod_cast p.density.scale_pos
  have hp : 1 ≤ (p.b:ℝ)^(heightTheta t/2) :=
    Real.one_le_rpow hb (by linarith [heightTheta_nonneg ht])
  have hl : 1 ≤ (1+Real.log (p.b:ℝ))^(d+1) := one_le_pow₀ (by linarith [Real.log_nonneg hb])
  have hs := CarrierDetectorStage.volumeScale_nonneg p.b p.k p.W
  have hh : CarrierDetectorStage.volumeScale p.b p.k p.W ≤
      (p.b:ℝ)^(heightTheta t/2)*CarrierDetectorStage.volumeScale p.b p.k p.W*
        (1+Real.log (p.b:ℝ))^(d+1) := by
    exact (le_mul_of_one_le_left hs hp).trans
      (le_mul_of_one_le_right (mul_nonneg (by linarith) hs) hl)
  unfold perVolumeScale CarrierDetectorStage.volumeScale at *
  rw [Real.rpow_add (by linarith : (0:ℝ) < p.b)]
  convert hh using 1 <;> ring

noncomputable def successorChargeCoefficient (G : ℕ) : ℝ :=
  24*6024*(((G:ℝ)+1)*(1+(1073741824:ℝ)+3*(2048*1024)))/(1-stageEnvelopeRatio)

theorem successor_charge_normalized (p : Parameters G Δ n) (t d : ℕ) (ht : 1 ≤ t)
    (B : NativeBlockFamily q) (T : GeneralTerminal.LowerProductDual q)
    (H : ℝ) (hH : 1 ≤ H) (hB : B.coefficient ≤ H) (hT : T.coefficient ≤ H) (s : ℕ) :
    (24*successorCoefficient G 1024 B T/(1-stageEnvelopeRatio))*
      CarrierDetectorStage.volumeScale p.b p.k p.W*rootEnvelope s ≤
      successorChargeCoefficient G*H*perVolumeScale p t d*((s:ℝ)+1)^(-(samplerNu t/2)) := by
  have hden : 0 < 1-stageEnvelopeRatio := by linarith [stageEnvelopeRatio_mem.2]
  have hc := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (successorCoefficient_le G 1024 B T H hH hB hT) (by norm_num : (0:ℝ) ≤ 24)) hden.le
  have hcoef : 0 ≤ 24*(6024*(((G:ℝ)+1)*(1+(1073741824:ℝ)+3*(2048*1024)))*H)/(1-stageEnvelopeRatio) := by positivity
  have hv := mul_le_mul hc (volumeScale_le_perVolumeScale p t d ht)
    (CarrierDetectorStage.volumeScale_nonneg p.b p.k p.W) hcoef
  have hn : 0 ≤ perVolumeScale p t d :=
    (CarrierDetectorStage.volumeScale_nonneg p.b p.k p.W).trans (volumeScale_le_perVolumeScale p t d ht)
  have hh := mul_le_mul hv (rootEnvelope_le_residual t s ht)
    (by unfold rootEnvelope; positivity) (mul_nonneg hcoef hn)
  unfold successorChargeCoefficient
  convert hh using 1 <;> ring

/-- Explicit per-volume nonempty charge coefficient; it does not contain the
inherited dual coefficient, physical scale, carrier size or input count. -/
noncomputable def samplerChargeCoefficient (q G Δ t d : ℕ) : ℝ :=
  2*(2:ℝ)^(88*(t+1)^2)+freshChargeCoefficient q G Δ t d+successorChargeCoefficient G

end MonoidProduct.FixedHeight.GeneralFinish
