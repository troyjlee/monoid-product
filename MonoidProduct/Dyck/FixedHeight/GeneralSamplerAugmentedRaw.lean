import MonoidProduct.Dyck.FixedHeight.GeneralSamplerAugmentedRawEmpty

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual arbitrary-height eligible raw data with no sampler premises

All matrices come from the finite physical preparation and the original
same-family total validity factors. Lower-level duals and native routines are
explicit inputs. Cost and success are proved, including zero-source inputs.
-/
namespace MonoidProduct.FixedHeight.GeneralAugmented
open MonoidProduct.M2 CarrierBase GeneralSamplerStage
open MonoidProduct.Infix.CappedQueryStopped

/-- Fully explicit next-level funding coefficient, independent of input length,
physical scale, source count and inherited coefficient. -/
noncomputable def rawCoefficient (q G Δ : ℕ) : ℝ :=
  rawFundingCoefficient (rawWorkCoefficient q G Δ+8)+2

theorem rawCoefficient_nonneg (q G Δ : ℕ) : 0 ≤ rawCoefficient q G Δ := by
  unfold rawCoefficient
  have hh := rawFundingCoefficient_nonneg (C:=rawWorkCoefficient q G Δ+8)
    (by linarith [rawWorkCoefficient_nonneg q G Δ])
  linarith

/-- Funding remains linear in the inherited coefficient, even after choosing
the larger of the positive and negative numerical constants. -/
theorem rawFundingCoefficient_mul {C H : ℝ} (hH : 0 ≤ H) :
    rawFundingCoefficient (C*H)=rawFundingCoefficient C*H := by
  unfold rawFundingCoefficient
  have hh := max_mul_of_nonneg (a:=C/((1-GeneralMixture.ratio)/40000000)) (b:=20000000*C) hH
  convert hh.symm using 1 <;> ring

/-- Actual raw funding at the exact next scheduled exponents, with no raw-cost
or progress premise. The same original witness is verified in every branch. -/
theorem RawInputs.funding {q G Δ n b : ℕ} {H : ℝ} (R : RawInputs q G Δ H)
    (J : Window) (S : PublicMask) (hG : 1 ≤ G) (hΔ : 1 ≤ Δ)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : GeneralCarrier G Δ b J S)
    (hk : 0 < carrierSize J S) (x : M2Word n) :
    preparationCharge (R.preparation J S hG hΔ hJ hhi hD) x
      (validity (R.original J S hhi hD) R.product x) ≤
      prepEventMass (R.preparation J S hG hΔ hJ hhi hD) x
        (fun o => o.Valid q J S x ∧ EligibleLiftProgress q 4 J S x o)*
      (rawCoefficient q G Δ*H)*rawScale q b J S x*
        countEnvelope (heightDelta (q+1)) (liftCount q J S x) := by
  let P := R.preparation J S hG hΔ hJ hhi hD
  let g := prepEventMass P x (fun o => o.Valid q J S x ∧ EligibleLiftProgress q 4 J S x o)
  let Z := countEnvelope (heightDelta (q+1)) (liftCount q J S x)
  let C := rawWorkCoefficient q G Δ+8
  have hH : 0 ≤ H := by linarith [R.coefficient_one]
  have hC : 0 ≤ C := by dsimp [C]; linarith [rawWorkCoefficient_nonneg q G Δ]
  have hg : 0 ≤ g := (prepEventMass_bounds _ _ _).1
  have hZ : 0 ≤ Z := (countEnvelope_pos _ _).le
  have hscale := rawScale_nonneg q b J S x
  have hwork := R.nonempty_work J S hG hΔ hJ hhi hD hk x
  have hrest : 0 ≤ H*(b:ℝ)^heightTheta (q+1)*Real.sqrt (carrierSize J S)*
      (heightLog b^heightLogDegree (q+1)*Z) := by positivity [heightLog_one_le b]
  have hbase : preparationCharge P x (nonemptyValidity J R.product) ≤
      (C*H)*(b:ℝ)^heightTheta (q+1)*Real.sqrt (carrierSize J S)*
        (heightLog b^heightLogDegree (q+1)*Z) := by
    have hm := mul_le_mul_of_nonneg_right (show rawWorkCoefficient q G Δ ≤ C by dsimp [C]; linarith) hrest
    apply hwork.trans
    convert hm using 1 <;> dsimp [Z] <;> ring
  have hfund (V : EligibleLiftOutput n → ℝ)
      (hv : preparationCharge P x V ≤ (C*H)*(b:ℝ)^heightTheta (q+1)*Real.sqrt (carrierSize J S)*
        (heightLog b^heightLogDegree (q+1)*Z)) :
      preparationCharge P x V ≤ g*(rawFundingCoefficient C*H)*rawScale q b J S x*Z := by
    have hh := raw_funding R.source R.blocks R.finders J S b hG hΔ hJ hhi hD hk x V
      (mul_nonneg hC hH) hv
    rw [rawFundingCoefficient_mul hH] at hh
    exact hh
  by_cases hs : liftCount q J S x=0
  · have hf := hfund _ hbase
    have he := mul_le_mul_of_nonneg_left (R.empty_zero J S hhi hD x hs) hg
    have heq := validity_charge_zero (M:=4) (R.original J S hhi hD) R.product P x hs
    change preparationCharge P x (validity (R.original J S hhi hD) R.product x) ≤ _
    rw [heq]
    have hz : Z=1 := by simp [Z,hs,countEnvelope]
    change preparationCharge P x (nonemptyValidity J R.product)+g*(2*(R.original J S hhi hD).load x) ≤
      g*(rawCoefficient q G Δ*H)*rawScale q b J S x*Z
    rw [hz] at hf ⊢
    simp only [mul_one] at hf ⊢
    dsimp [rawCoefficient,C] at *
    nlinarith only [hf,he]
  · have he := R.empty_positive J S hG hΔ hJ hhi hD x (Nat.pos_of_ne_zero hs)
    have hc : preparationCharge P x (validity (R.original J S hhi hD) R.product x) ≤
        (C*H)*(b:ℝ)^heightTheta (q+1)*Real.sqrt (carrierSize J S)*
          (heightLog b^heightLogDegree (q+1)*Z) := by
      rw [validity_charge_split]
      have hh := add_le_add hwork he
      apply hh.trans_eq
      dsimp [C,Z]
      ring
    have hf := hfund _ hc
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (show rawFundingCoefficient C*H ≤ rawCoefficient q G Δ*H by
            unfold rawCoefficient; dsimp [C]; nlinarith) hg) hscale) hZ
    exact hf.trans hm

/-- The actual finite sampler and original total validity Grams populate all
raw-data fields at the exact next scheduled budget. No preparation hypothesis
remains, including on source-zero or empty-public-carrier inputs. -/
theorem RawInputs.exists_rawData {q G Δ : ℕ} {H : ℝ} (R : RawInputs q G Δ H)
    (hG : 1 ≤ G) (hΔ : 1 ≤ Δ) (n b : ℕ) (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (hD : GeneralCarrier G Δ b J S) :
    Nonempty (EligibleLiftRawData n q J S
      (generalLiftBudget b q (rawCoefficient q G Δ*H)
        (mul_nonneg (rawCoefficient_nonneg q G Δ) (by linarith [R.coefficient_one])))) := by
  let Q := generalLiftBudget b q (rawCoefficient q G Δ*H)
    (mul_nonneg (rawCoefficient_nonneg q G Δ) (by linarith [R.coefficient_one]))
  by_cases hk : carrierSize J S=0
  · exact ⟨EligibleLiftRawData.emptyCarrier Q hk⟩
  have hk' : 0 < carrierSize J S := Nat.pos_of_ne_zero hk
  have hJ : J.lo ≤ J.hi := by
    have hh := hk'.trans_le (carrierSize_le_length J S)
    dsimp [Window.length] at hh
    omega
  let P := R.preparation J S hG hΔ hJ hhi hD
  let E := R.original J S hhi hD
  obtain ⟨V,hV,hVR,hVC⟩ := exists_generalSamplerValidityGrams E
    (R.source.feasible n b J S hhi (sourceCarrier hD)) R.product hhi
  refine ⟨EligibleLiftRawData.ofPreparation Q P V hV hVR
    (fun o x => generalSamplerValidityCost E R.product x o) hVC ?_ ?_⟩
  · intro x
    exact sampler_valid_pos R.source R.blocks R.finders J S b hG hΔ hJ hhi hD
      (1/2) (rawAlpha q) (by norm_num) (by norm_num) (rawAlpha_pos q).le hk' x
  · intro x
    exact R.funding J S hG hΔ hJ hhi hD hk' x

end MonoidProduct.FixedHeight.GeneralAugmented
