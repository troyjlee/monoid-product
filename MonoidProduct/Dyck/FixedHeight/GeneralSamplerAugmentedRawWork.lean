import MonoidProduct.Dyck.FixedHeight.GeneralSamplerAugmentedRawScalar

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual augmented nonempty work on every physical input -/
namespace MonoidProduct.FixedHeight.GeneralAugmented
open MonoidProduct.M2 CarrierBase GeneralSamplerStage
open MonoidProduct.Infix.CappedQueryStopped

/-- Canonically configured raw preparation, with no input-dependent choices. -/
noncomputable def RawInputs.preparation {q G Δ n b : ℕ} {H : ℝ} (R : RawInputs q G Δ H)
    (J : Window) (S : PublicMask) (hG : 1 ≤ G) (hΔ : 1 ≤ Δ)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : GeneralCarrier G Δ b J S) :=
  sampler R.source R.blocks R.finders J S b hG hΔ hJ hhi hD
    (1/2) (rawAlpha q) (by norm_num) (by norm_num) (rawAlpha_pos q).le

/-- Exact weighted physical work of all volume guesses and the dense fallback,
including erroneous outputs, fits the next public exponent and log degree. -/
theorem RawInputs.nonempty_work {q G Δ n b : ℕ} {H : ℝ} (R : RawInputs q G Δ H)
    (J : Window) (S : PublicMask) (hG : 1 ≤ G) (hΔ : 1 ≤ Δ)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : GeneralCarrier G Δ b J S)
    (hk : 0 < carrierSize J S) (x : M2Word n) :
    preparationCharge (R.preparation J S hG hΔ hJ hhi hD) x (nonemptyValidity J R.product) ≤
      rawWorkCoefficient q G Δ*H*(b:ℝ)^heightTheta (q+1)*Real.sqrt (carrierSize J S)*
        (heightLog b^heightLogDegree (q+1)*countEnvelope (heightDelta (q+1)) (liftCount q J S x)) := by
  let K := GeneralFinish.samplerChargeCoefficient q G Δ q (heightLogDegree q)
  let Z := countEnvelope (heightDelta (q+1)) (liftCount q J S x)
  have hK : 0 ≤ K := samplerChargeCoefficient_nonneg q G Δ
  have hH : 0 ≤ H := by linarith [R.coefficient_one]
  have hZ : 0 ≤ Z := (countEnvelope_pos _ _).le
  have hb : (1:ℝ) ≤ b := by exact_mod_cast hD.scale_pos
  have hlogone := heightLog_one_le b
  have hper (j : Fin (GeneralMixture.budgetDepth q G b+1)) :
      preparationCharge (branch R.source R.blocks R.finders J S b b (2^j.val*carrierSize J S) hJ hhi hD) x
        (nonemptyValidity J R.product) ≤
        (K*H*(b:ℝ)^heightTheta (q+1)*heightLog b^(heightLogDegree q+1)*Z)*
          finderRoot (carrierSize J S) (carrierSize J S+2^j.val*carrierSize J S:ℕ) := by
    have hh := R.branch_nonempty J S (2^j.val*carrierSize J S) hJ hhi hD hk x
    apply hh.trans_eq
    rw [finderRoot_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    unfold GeneralFinish.perVolumeScale parameters Parameters.k
    simp only [Nat.cast_add, ← heightTheta_succ, heightLog, heightScale_eq hD.scale_pos]
    dsimp [K,Z]
    ring
  have hs := GeneralMixture.sampler_charge_root_profile q G b (carrierSize J S) (carrierSize J S)
    (fun W => branch R.source R.blocks R.finders J S b b W hJ hhi hD) x
    (nonemptyValidity J R.product) (by positivity : 0 ≤ K*H*(b:ℝ)^heightTheta (q+1)*heightLog b^(heightLogDegree q+1)*Z) hper
  rw [finderRoot_self (Nat.cast_nonneg _)] at hs
  have hlog := budgetDepth_real_log (q:=q) (by omega : 0<G) hD.scale_pos
  have hm := mul_le_mul_of_nonneg_right hlog
    (show 0 ≤ 2*(K*H*(b:ℝ)^heightTheta (q+1)*heightLog b^(heightLogDegree q+1)*Z)*Real.sqrt (carrierSize J S) by positivity)
  have hsparse : preparationCharge (sparse R.source R.blocks R.finders J S b hJ hhi hD) x
      (nonemptyValidity J R.product) ≤
      (40*(Nat.log 2 (GeneralMixture.volumeFactor q*G)+3:ℕ))*K*H*
        (b:ℝ)^heightTheta (q+1)*Real.sqrt (carrierSize J S)*heightLog b^(heightLogDegree (q+1))*Z := by
    change preparationCharge (GeneralMixture.sampler _ _ _ _ _) _ _ ≤ _
    apply hs.trans
    rw [heightLogDegree_succ R.height_pos, pow_succ]
    convert hm using 1 <;> push_cast <;> ring
  have hd := R.dense_nonempty J S hD.scale_pos hG hΔ hJ hhi
    (hk.trans_le (carrierSize_le_length J S)) x
  have hdroot := dense_root_le q J.length
  have hdr := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdroot (mul_nonneg hK hH))
      (show 0 ≤ heightLog b by linarith)) hZ
  have hden : preparationCharge (dense R.source R.blocks R.finders J S b hG hΔ hJ hhi) x
      (nonemptyValidity J R.product) ≤
      (GeneralMixture.volumeFactor q+1:ℕ)*K*H*Real.sqrt J.length*heightLog b*Z := by
    apply hd.trans
    convert hdr using 1 <;> dsimp [K,Z] <;> ring
  have hlen : (J.length:ℝ) ≤ G*b*carrierSize J S := by
    exact_mod_cast hD.lower J ⟨le_rfl,le_rfl⟩ hk
  have hw := GeneralDense.weighted_sqrt_length (c:=(1/2:ℝ)) (α:=rawAlpha q)
    (by norm_num) hD.scale_pos (hD.lower J ⟨le_rfl,le_rfl⟩ hk)
  have hprob : 0 ≤ GeneralDense.probability (1/2) (rawAlpha q) b := by
    unfold GeneralDense.probability; positivity
  have hdw := mul_le_mul_of_nonneg_left hden hprob
  have hww := mul_le_mul_of_nonneg_right hw
    (show 0 ≤ (GeneralMixture.volumeFactor q+1:ℕ)*K*H*heightLog b*Z by positivity)
  have hlpow : heightLog b ≤ heightLog b^heightLogDegree (q+1) := by
    have he : 1 ≤ heightLogDegree (q+1) := by unfold heightLogDegree; have := R.height_pos; omega
    simpa only [pow_one] using pow_le_pow_right₀ hlogone he
  have hweighted : GeneralDense.probability (1/2) (rawAlpha q) b*
      preparationCharge (dense R.source R.blocks R.finders J S b hG hΔ hJ hhi) x (nonemptyValidity J R.product) ≤
      (GeneralMixture.volumeFactor q+1:ℕ)*Real.sqrt G*K*H*(b:ℝ)^heightTheta (q+1)*
        Real.sqrt (carrierSize J S)*heightLog b^heightLogDegree (q+1)*Z := by
    have he : 1/2-rawAlpha q=heightTheta (q+1) := by unfold rawAlpha; ring
    rw [he] at hww
    have hp := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlpow
        (show 0 ≤ (GeneralMixture.volumeFactor q+1:ℕ)*Real.sqrt G*K*H*(b:ℝ)^heightTheta (q+1)*Real.sqrt (carrierSize J S) by positivity)) hZ
    have hn : 0 ≤ (GeneralMixture.volumeFactor q+1:ℕ)*Real.sqrt G*K*H*(b:ℝ)^heightTheta (q+1)*Real.sqrt (carrierSize J S)*heightLog b*Z := by positivity
    nlinarith only [hdw,hww,hp,hn]
  have ha := GeneralDense.augmented_charge_le (c:=(1/2:ℝ)) (α:=rawAlpha q) (b:=(b:ℝ))
    (by norm_num) (by norm_num) (rawAlpha_pos q).le hb
    (sparse R.source R.blocks R.finders J S b hJ hhi hD)
    (dense R.source R.blocks R.finders J S b hG hΔ hJ hhi) x (nonemptyValidity J R.product)
    (by positivity : 0 ≤ (40*(Nat.log 2 (GeneralMixture.volumeFactor q*G)+3:ℕ))*K*H*(b:ℝ)^heightTheta (q+1)*Real.sqrt (carrierSize J S)*heightLog b^heightLogDegree (q+1)*Z)
    hsparse hweighted
  apply ha.trans_eq
  unfold rawWorkCoefficient
  dsimp [K,Z]
  ring

end MonoidProduct.FixedHeight.GeneralAugmented
