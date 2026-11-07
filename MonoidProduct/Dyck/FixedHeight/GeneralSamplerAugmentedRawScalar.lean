import MonoidProduct.Dyck.FixedHeight.GeneralSamplerAugmentedRawInputs

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Explicit scalar normalization of the actual finite volume mixture -/
namespace MonoidProduct.FixedHeight.GeneralAugmented
open MonoidProduct.M2 CarrierBase GeneralSamplerStage
open MonoidProduct.Infix.CappedQueryStopped

/-- The physical fourth root agrees with its nonnegative real-power notation. -/
theorem finderRoot_rpow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    finderRoot a b = (a*b)^(1/4:ℝ) := by
  unfold finderRoot
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg ha hb)]
  norm_num

/-- Equal arguments yield exactly the square-root physical cost. -/
theorem finderRoot_self {a : ℝ} (ha : 0 ≤ a) : finderRoot a a = Real.sqrt a := by
  simp [finderRoot, ← pow_two, Real.sqrt_sq ha]

/-- A deliberately generous polynomial dense allowance loss. -/
theorem dense_root_le (q L : ℕ) :
    ((L:ℝ)*(L+GeneralMixture.volumeFactor q*L))^(1/4:ℝ) ≤
      (GeneralMixture.volumeFactor q+1:ℕ)*Real.sqrt L := by
  let f : ℝ := GeneralMixture.volumeFactor q+1
  have hf : 1 ≤ f := by dsimp [f]; have := Nat.cast_nonneg (α:=ℝ) (GeneralMixture.volumeFactor q); linarith
  have hL : 0 ≤ (L:ℝ) := Nat.cast_nonneg _
  have hh := finderRoot_mono hL (show 0 ≤ f*L by positivity)
    (show (L:ℝ) ≤ f*L by nlinarith) (le_refl (f*(L:ℝ)))
  rw [finderRoot_self (by positivity)] at hh
  have hs : Real.sqrt f ≤ f := by
    have := Real.sq_sqrt (show 0 ≤ f by linarith)
    have := Real.sqrt_nonneg f
    nlinarith
  rw [Real.sqrt_mul (by linarith : 0 ≤ f)] at hh
  have hm := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (L:ℝ))
  convert hh.trans hm using 1
  · rw [finderRoot_rpow hL (by positivity)]
    dsimp [f]
    ring
  · dsimp [f]
    push_cast
    rfl

/-- The mixture contributes exactly one additional natural logarithm. -/
theorem budgetDepth_real_log {q G b : ℕ} (hG : 0 < G) (hb : 0 < b) :
    (GeneralMixture.budgetDepth q G b+1:ℕ) ≤
      (20*(Nat.log 2 (GeneralMixture.volumeFactor q*G)+3:ℕ):ℝ)*heightLog b := by
  have hh : ((GeneralMixture.budgetDepth q G b+1:ℕ):ℝ) ≤
      (Nat.log 2 (GeneralMixture.volumeFactor q*G)+3:ℕ)*(Nat.log 2 b+1:ℕ) := by
    exact_mod_cast GeneralMixture.budgetDepth_log hG hb
  have ha := samplerAccuracy_add_eight_le b hb
  have hl : (Nat.log 2 b+1:ℕ) ≤ (20:ℝ)*heightLog b := by
    unfold samplerAccuracy at ha
    rw [max_eq_right hb] at ha
    dsimp [heightLog]
    rw [heightScale_eq hb]
    push_cast at *
    linarith
  have hm := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ ((Nat.log 2 (GeneralMixture.volumeFactor q*G)+3:ℕ):ℝ) by positivity)
  apply hh.trans
  convert hm using 1 <;> push_cast <;> ring

/-- A reusable explicit nonnegative coefficient for inherited finished work. -/
theorem samplerChargeCoefficient_nonneg (q G Δ : ℕ) :
    0 ≤ GeneralFinish.samplerChargeCoefficient q G Δ q (heightLogDegree q) := by
  unfold GeneralFinish.samplerChargeCoefficient GeneralFinish.freshChargeCoefficient
    GeneralFinish.successorChargeCoefficient GeneralIsolation.inheritedFinderCoefficient
  positivity [finderRoot_nonneg (2*(Δ+2)) 2, samplerAlpha_pos (q+1),
    Real.log_nonneg (by norm_num : (1:ℝ) ≤ 1024),
    show 0 < 1-stageEnvelopeRatio by linarith [stageEnvelopeRatio_mem.2]]

/-- The exact common profile after finite-volume averaging and dense weighting. -/
noncomputable def rawWorkCoefficient (q G Δ : ℕ) : ℝ :=
  (40*(Nat.log 2 (GeneralMixture.volumeFactor q*G)+3:ℕ)+
    (GeneralMixture.volumeFactor q+1:ℕ)*Real.sqrt G)*
      GeneralFinish.samplerChargeCoefficient q G Δ q (heightLogDegree q)

theorem rawWorkCoefficient_nonneg (q G Δ : ℕ) : 0 ≤ rawWorkCoefficient q G Δ := by
  unfold rawWorkCoefficient
  positivity [samplerChargeCoefficient_nonneg q G Δ]

end MonoidProduct.FixedHeight.GeneralAugmented
