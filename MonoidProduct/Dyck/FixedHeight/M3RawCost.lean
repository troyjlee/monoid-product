import MonoidProduct.Dyck.FixedHeight.M3FinalHullScale

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

/-! # Complete all-history raw charge of the concrete M₃ root sampler -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase CarrierThinning EligibleOneIsolation EligibleTwoPhysicalStage
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
attribute [local instance] Classical.propDecidable

/-- Fixed public parameters for the final dense physical host. -/
def m3RootParameters (n : ℕ) : Parameters n :=
  denseParameters (hostWindow n) le_rfl 64 8 4

/-- The actual final finite measured sampler: native E₂ stages, fresh stronger
physical masks, a capped physical hull finder and the bounded-count terminal. -/
noncomputable def m3RootPreparation (n : ℕ) : Preparation (Fin n) LazyLetter (M3.HullOutput n) :=
  m3FinalConcreteSampler 512 (m3RootParameters n) 1024 (Nat.zero_le n) 20

/-- The dense physical source count is the actual recursive level-two count. -/
theorem m3Root_count {n : ℕ} (x : Word n) :
    liftCount 2 (hostWindow n) (denseMask (hostWindow n)) x = finiteEventCount 2 x := by
  rw [finiteEventCount_eq_eventCount]
  simp [liftCount,denseMask,hostWindow,Window.positions,Nat.Ico_zero_eq_range]

/-- The fixed-count terminal's real first-NO probability has the same summable
count envelope, even when a positive input is sent there in error. -/
theorem m3Root_terminal_weight {n : ℕ} (x : Word n) :
    (boundedScalePreparation concreteEligibleTwoDetectorFamily (m3RootParameters n) 1024).prob x 0 ≤
      countEnvelope (1/32) (finiteEventCount 2 x) := by
  by_cases hm : finiteEventCount 2 x = 0
  · simp only [hm,countEnvelope,Nat.cast_zero,zero_add,Real.one_rpow]
    exact Preparation.prob_le_one _ _ _
  · have hpos : 0 < liftCount 2 (hostWindow n) (denseMask (hostWindow n)) x := by
      rw [m3Root_count]
      exact Nat.pos_of_ne_zero hm
    rw [boundedScalePreparation_first_prob]
    have h := first_stage_no concreteEligibleTwoDetectorFamily (m3RootParameters n) x hpos
    change _ ≤ (2:ℝ)^4 * eligibleTargetError 8 4
      (liftCount 2 (hostWindow n) (denseMask (hostWindow n)) x) at h
    rw [m3Root_count] at h
    have hbase : (1:ℝ) ≤ (finiteEventCount 2 x:ℝ)+1 := by
      have := Nat.cast_nonneg (α:=ℝ) (finiteEventCount 2 x)
      linarith
    have hp : 1 / ((finiteEventCount 2 x:ℝ)+1)^4 ≤
        countEnvelope (1/32) (finiteEventCount 2 x) := by
      unfold countEnvelope
      rw [one_div,← Real.rpow_natCast,← Real.rpow_neg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hbase (by norm_num)
    unfold eligibleTargetError at h
    norm_num at h
    have hnon : 0 ≤ 1 / ((finiteEventCount 2 x:ℝ)+1)^4 := by positivity
    norm_num [div_eq_mul_inv] at h hp
    have hinv : 0 ≤ (((finiteEventCount 2 x:ℝ)+1)^4)⁻¹ := by positivity
    nlinarith

/-- Separating the real terminal branch and tested hull branches never discards
an erroneous measured history. Exhaustion contributes zero. -/
theorem m3FinalSampler_charge_separated {n : ℕ} (M : ℕ) (F : EligibleTwoDetectorFamily)
    (p : Parameters n) (D : ℕ)
    (hulls : Fin (p.scaleDepth D) → Preparation (Fin n) LazyLetter (Option (SourceHull n)))
    (w : Fin (p.scaleDepth D) → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : Word n) (hH : ∀ i, preparationCharge (m3FinalHulls (hulls i)) x (m3FinalValidityCost M) ≤ w i) :
    preparationCharge (m3FinalSampler M F p D hulls) x (m3FinalValidityCost M) ≤
      2*(boundedScalePreparation F p D).cost x +
      (boundedScalePreparation F p D).prob x 0 * (m3FinalTerminalChargeConstant M*Real.sqrt n) +
      ∑ i, (boundedScalePreparation F p D).prob x i.castSucc * w i := by
  let P := boundedScalePreparation F p D
  let T := m3FinalTerminalChargeConstant M*Real.sqrt n
  have ht : 0 < p.scaleDepth D := by unfold Parameters.scaleDepth; omega
  have hlast : preparationCharge (m3FinalFinish M hulls (Fin.last (p.scaleDepth D))) x
      (m3FinalValidityCost M) = 0 := by
    simp [m3FinalFinish,ht.ne',preparationCharge,m3FinalValidityCost,Preparation.pure_prob]
    rfl
  have hterm (i : Fin (p.scaleDepth D)) :
      preparationCharge (m3FinalFinish M hulls i.castSucc) x (m3FinalValidityCost M) ≤
        (if i.val=0 then T else 0)+w i := by
    by_cases hi : i.val=0
    · simp only [m3FinalFinish,Fin.val_castSucc,hi,ite_true]
      exact (m3FinalTerminal_charge M n x).trans (le_add_of_nonneg_right (hw i))
    · simp only [m3FinalFinish,Fin.val_castSucc,hi,ite_false,dite_eq_left i.isLt,zero_add]
      exact hH i
  rw [m3FinalSampler_charge,Fin.sum_univ_castSucc,hlast,mul_zero,add_zero]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hterm i) (P.prob_nonneg x i.castSucc))
  simp only [mul_add,Finset.sum_add_distrib] at hs
  have hz : (∑ i : Fin (p.scaleDepth D), P.prob x i.castSucc*(if i.val=0 then T else 0)) =
      P.prob x 0*T := by
    let z : Fin (p.scaleDepth D) := ⟨0,ht⟩
    rw [Finset.sum_eq_single z]
    · simp [z]
    · intro i _ hi
      have hv : i.val≠0 := fun h => hi (Fin.ext h)
      simp [hv]
    · simp
  rw [hz] at hs
  change 2*P.cost x+_ ≤ _
  dsimp only [P,T] at hs
  linarith

/-- A uniform coefficient charging the actual measured scale, bounded terminal,
and every fresh hull, with no input-dependent constant. -/
noncomputable def m3RootChargeConstant : ℝ :=
  2 * (6 * scaleCoefficient concreteEligibleTwoDetectorFamily 64 (2*1024) 8 4) +
    m3FinalTerminalChargeConstant 512 +
    (726 * m3HullChargeCoefficient (2^30) (2048*1024) 20) *
      24 / (1-twoStageEnvelopeRatio)^5 + 1

/-- Nonnegativity of the actual terminal query-and-verification coefficient. -/
theorem m3FinalTerminalChargeConstant_nonneg (M : ℕ) :
    0 ≤ m3FinalTerminalChargeConstant M := by
  have := boundedTerminalConstant_nonneg M
  unfold m3FinalTerminalChargeConstant boundedTerminalPreparationConstant
  positivity

/-- The full raw-charge coefficient is strictly positive. -/
theorem m3RootChargeConstant_pos : 0 < m3RootChargeConstant := by
  have hs := scaleCoefficient_nonneg concreteEligibleTwoDetectorFamily 64 (2*1024) 8 4
  have hh := m3HullChargeCoefficient_nonneg (2^30) (2048*1024) 20
  have ht := m3FinalTerminalChargeConstant_nonneg 512
  have hr : 0 < 1-twoStageEnvelopeRatio := sub_pos.mpr twoStageEnvelopeRatio_mem.2
  unfold m3RootChargeConstant
  positivity

/-- Every actual history, including wrong early scales, incorrect hulls and
false terminal labels, is charged by a uniform summable count profile. -/
theorem m3RootPreparation_charge {n : ℕ} (hn : 0 < n) (x : Word n) :
    preparationCharge (m3RootPreparation n) x (m3FinalValidityCost 512) ≤
      m3RootChargeConstant * Real.sqrt n * countEnvelope (1/32) (finiteEventCount 2 x) := by
  let p := m3RootParameters n
  let P := boundedScalePreparation concreteEligibleTwoDetectorFamily p 1024
  let S := 6 * scaleCoefficient concreteEligibleTwoDetectorFamily 64 (2*1024) 8 4
  let H := 726 * m3HullChargeCoefficient (2^30) (2048*1024) 20
  let T := m3FinalTerminalChargeConstant 512
  let e := countEnvelope (1/32) (finiteEventCount 2 x)
  let w : Fin (p.scaleDepth 1024) → ℝ := fun i =>
    H * Real.sqrt n * (levelTwoLog (2^i.val) * ((2^i.val:ℕ):ℝ)^(-1/8:ℝ))
  have hH : 0 ≤ H := by
    have := m3HullChargeCoefficient_nonneg (2^30) (2048*1024) 20
    dsimp [H]; positivity
  have hT : 0 ≤ T := m3FinalTerminalChargeConstant_nonneg 512
  have he : 0 ≤ e := (countEnvelope_pos _ _).le
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    have := (levelTwoLog_pos (2^i.val)).le
    dsimp [w]; positivity
  have hh (i : Fin (p.scaleDepth 1024)) :=
    m3FinalHulls_dense_charge 512 (hostWindow n) le_rfl 64 8 4 (Nat.zero_le n)
      20 1024 (by decide) hn i x
  have hraw := m3FinalSampler_charge_separated 512 concreteEligibleTwoDetectorFamily p 1024
    (fun i => m3FinalSampledHulls (m3FinalHullParameters p i.val) (Nat.zero_le n) 20)
    w hw x (fun i => by simpa only [p,m3RootParameters,hostWindow,Window.length,Nat.sub_zero,w,H] using hh i)
  have hs := denseScalePreparation_cost concreteEligibleTwoDetectorFamily (hostWindow n)
    le_rfl 64 1024 8 4 (by decide) (by decide) x
  rw [m3Root_count x] at hs
  change P.cost x ≤ S * Real.sqrt n * e at hs
  have ht := mul_le_mul_of_nonneg_right (m3Root_terminal_weight x)
    (show 0 ≤ T*Real.sqrt n by positivity)
  have hsum := scale_stop_log_weight_sum concreteEligibleTwoDetectorFamily p
    (by norm_num [p,m3RootParameters,denseParameters]) (p.scaleDepth 1024) x
  change (∑ i : Fin (p.scaleDepth 1024), P.prob x i.castSucc *
    (levelTwoLog (2^i.val)*((2^i.val:ℕ):ℝ)^(-1/8:ℝ))) ≤
      24 * countEnvelope (1/32) (liftCount 2 (hostWindow n) (denseMask (hostWindow n)) x) /
        (1-twoStageEnvelopeRatio)^5 at hsum
  rw [m3Root_count x] at hsum
  have hsum' : (∑ i, P.prob x i.castSucc*w i) ≤
      H*Real.sqrt n*(24*e/(1-twoStageEnvelopeRatio)^5) := by
    have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ H*Real.sqrt n by positivity)
    convert h using 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [w]
    ring
  change preparationCharge (m3RootPreparation n) x (m3FinalValidityCost 512) ≤
    2*P.cost x+P.prob x 0*(T*Real.sqrt n)+∑ i, P.prob x i.castSucc*w i at hraw
  apply hraw.trans
  calc
    _ ≤ 2*(S*Real.sqrt n*e)+e*(T*Real.sqrt n)+
        H*Real.sqrt n*(24*e/(1-twoStageEnvelopeRatio)^5) := by linarith
    _ ≤ m3RootChargeConstant*Real.sqrt n*e := by
      dsimp [m3RootChargeConstant,S,H,T]
      ring_nf
      nlinarith [mul_nonneg (Real.sqrt_nonneg (n:ℝ)) he]

end MonoidProduct.FixedHeight
