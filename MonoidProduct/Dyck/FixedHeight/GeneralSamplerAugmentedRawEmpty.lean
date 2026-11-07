import MonoidProduct.Dyck.FixedHeight.GeneralSamplerAugmentedRawWork

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Original-family EMPTY funding in the actual augmented sampler -/
namespace MonoidProduct.FixedHeight.GeneralAugmented
open MonoidProduct.M2 CarrierBase GeneralSamplerStage
open MonoidProduct.Infix.CappedQueryStopped

/-- A uniform per-branch probability bound survives an actual finite mixture. -/
theorem mixture_prob_le {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (P : ι → Preparation (Fin n) LazyLetter (EligibleLiftOutput n))
    (x : M2Word n) (o : EligibleLiftOutput n) {K : ℝ} (h : ∀ i, (P i).prob x o ≤ K) :
    (Preparation.mixture w hw hs P).prob x o ≤ K := by
  rw [Preparation.mixture_prob]
  calc
    _ ≤ ∑ i, w i*K := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))
    _ = K := by rw [← Finset.sum_mul,hs,one_mul]

/-- All sparse and dense branches use the same outer precision, so the actual
augmented false-EMPTY mass retains its inverse-square original-scale saving. -/
theorem RawInputs.false_empty {q G Δ n b : ℕ} {H : ℝ} (R : RawInputs q G Δ H)
    (J : Window) (S : PublicMask) (hG : 1 ≤ G) (hΔ : 1 ≤ Δ)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : GeneralCarrier G Δ b J S)
    (x : M2Word n) (hs : 0 < liftCount q J S x) :
    (R.preparation J S hG hΔ hJ hhi hD).prob x .empty ≤
      4/((b:ℝ)^2*((liftCount q J S x:ℝ)+1)^8) := by
  have hb (W : ℕ) := GeneralFinish.sampler_false_empty_probability R.source R.blocks R.finders
    (parameters J S b b W hhi hD) hJ 1024 b (liftCount q J S x) hD.scale_pos hs rfl rfl x le_rfl
  have hd := GeneralFinish.sampler_false_empty_probability R.source R.blocks R.finders
    (parameters J (GeneralDense.mask J S) 1 b (GeneralMixture.volumeFactor q*J.length) hhi
      ((GeneralDense.density J S).mono hG hΔ)) hJ 1024 b (liftCount q J S x)
      hD.scale_pos hs rfl rfl x le_rfl
  have hsp : (sparse R.source R.blocks R.finders J S b hJ hhi hD).prob x .empty ≤
      4/((b:ℝ)^2*((liftCount q J S x:ℝ)+1)^8) := by
    unfold sparse GeneralMixture.sampler volumeMixture
    apply mixture_prob_le
    intro j
    exact hb _
  unfold RawInputs.preparation sampler GeneralDense.augmented denseAugmented
  apply mixture_prob_le
  intro i
  fin_cases i
  · exact hsp
  · exact hd

/-- Positive-source original verification contributes only eight inherited
coefficients on the final normalized physical work profile. -/
theorem RawInputs.empty_positive {q G Δ n b : ℕ} {H : ℝ} (R : RawInputs q G Δ H)
    (J : Window) (S : PublicMask) (hG : 1 ≤ G) (hΔ : 1 ≤ Δ)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : GeneralCarrier G Δ b J S)
    (x : M2Word n) (hs : 0 < liftCount q J S x) :
    (R.preparation J S hG hΔ hJ hhi hD).prob x .empty*(2*(R.original J S hhi hD).load x) ≤
      8*H*(b:ℝ)^heightTheta (q+1)*Real.sqrt (carrierSize J S)*
        (heightLog b^heightLogDegree (q+1)*countEnvelope (heightDelta (q+1)) (liftCount q J S x)) := by
  have hH : 0 ≤ H := by linarith [R.coefficient_one]
  have hb : (1:ℝ) ≤ b := by exact_mod_cast hD.scale_pos
  have hload := R.source.positive_load n b J S hhi (sourceCarrier hD) x (eventPredicate_true.mpr hs)
  rw [R.source_positive,R.source_exponent] at hload
  have hload' : (R.original J S hhi hD).load x ≤ H*(1+Real.log (b:ℝ))^heightLogDegree q*
      Real.sqrt ((b:ℝ)*carrierSize J S)*(liftCount q J S x:ℝ)^(-heightDelta q) := by
    simpa only [RawInputs.original,heightPositive,heightLog,heightScale_eq hD.scale_pos,multiplicityEnvelope] using hload
  have hh := original_empty_charge_scalar
    ((R.preparation J S hG hΔ hJ hhi hD).prob_nonneg x .empty) hH hb
    (Nat.cast_nonneg (carrierSize J S)) hs (heightDelta_pos q).le
    (show heightDelta (q+1) ≤ 8 by linarith [heightDelta_half_le (Nat.succ_pos q)])
    (R.false_empty J S hG hΔ hJ hhi hD x hs) hload'
  have hdiv : 8*H/(b:ℝ) ≤ 8*H := by
    exact div_le_self (by positivity) hb
  have hlog := pow_le_pow_right₀ (heightLog_one_le b) (heightLogDegree_mono (Nat.le_succ q))
  have hpower : 1 ≤ (b:ℝ)^heightTheta (q+1) := Real.one_le_rpow hb (heightTheta_nonneg (Nat.succ_pos q))
  have hcoeff : (8*H/(b:ℝ))*heightLog b^heightLogDegree q ≤
      8*H*(b:ℝ)^heightTheta (q+1)*heightLog b^heightLogDegree (q+1) := by
    have hm := mul_le_mul hdiv hlog (by positivity [heightLog_one_le b] : 0 ≤ heightLog b^heightLogDegree q) (by positivity : 0 ≤ 8*H)
    have hz := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpower (by positivity : 0 ≤ 8*H))
      (show 0 ≤ heightLog b^heightLogDegree (q+1) by positivity [heightLog_one_le b])
    nlinarith only [hm,hz]
  have hc := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg (carrierSize J S:ℝ)))
    (countEnvelope_pos (heightDelta (q+1)) (liftCount q J S x)).le
  apply hh.trans
  convert hc using 1 <;> simp only [heightLog,heightScale_eq hD.scale_pos] <;> ring

/-- Source-zero original verification is paid by its exact useful mass. The
previous negative profile is dominated by the scheduled next negative profile. -/
theorem RawInputs.empty_zero {q G Δ n b : ℕ} {H : ℝ} (R : RawInputs q G Δ H)
    (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (hD : GeneralCarrier G Δ b J S)
    (x : M2Word n) (hs : liftCount q J S x=0) :
    2*(R.original J S hhi hD).load x ≤ 2*H*rawScale q b J S x := by
  have hn := R.source.negative_load n b J S hhi (sourceCarrier hD) x (eventPredicate_false.mpr hs)
  rw [R.source_negative] at hn
  have hm := (heightProfiles_mono (show 0 ≤ H by linarith [R.coefficient_one]) (Nat.le_succ q) b).1
  have hv := GeneralFinder.liftVolume_mono_level (Nat.le_succ q) J S x
  have hr : Real.sqrt ((carrierSize J S:ℝ)+liftVolume q J S x) ≤
      Real.sqrt ((carrierSize J S:ℝ)+liftVolume (q+1) J S x) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.add_le_add_left hv (carrierSize J S)
  have hh := mul_le_mul hm hr (Real.sqrt_nonneg _) (heightNegative_pos (by linarith [R.coefficient_one]) (q+1) b).le
  have he : eventPredicate (q+1) J S x=false := lift_empty_negative (show (EligibleLiftOutput.empty (n:=n)).Valid q J S x from hs)
  unfold rawScale
  rw [he]
  simp only [Bool.false_eq_true,ite_false]
  dsimp [RawInputs.original] at hn ⊢
  have hfinal := hn.trans hh
  unfold heightNegative at hfinal ⊢
  nlinarith

end MonoidProduct.FixedHeight.GeneralAugmented
