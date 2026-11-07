import MonoidProduct.Dyck.FixedHeight.EligibleTwoPhysicalStage

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Unconditional count-sensitive laws for actual fresh carrier stages

Positive detector promises are volume-free. Chebyshev charges all low-count
masks at their full public cap. Late YES bounds use the exact unconditional
physical volume mean, never a conditional expectation over successful seeds.
-/

namespace MonoidProduct.FixedHeight.EligibleTwoPhysicalStage
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- The physical event starts expressed in fixed public slots, for analysis only. -/
noncomputable def marked {n : ℕ} (p : Parameters n) (x : M2Word n) :
    Finset (StratifiedSite (blockCount (denseMask p.J).carrier p.B) p.B) :=
  markedSites (denseMask p.J).carrier p.thinning_pos (eligibleEventStarts (extendWord x) p.J (denseMask p.J).starts 2)

/-- The analysis-only marked-slot set has exactly the actual input event count. -/
theorem marked_card {n : ℕ} (p : Parameters n) (x : M2Word n) :
    (marked p x).card = liftCount 2 p.J (denseMask p.J) x := by
  unfold marked
  rw [markedSites_card (R := eligibleEventStarts (extendWord x) p.J (denseMask p.J).starts 2)
    p.thinning_pos (fun i hi => (denseMask p.J).subset (Finset.mem_inter.mp hi).2)]
  rfl

/-- Selected marked-slot counts equal the actual physical event count seen by the detector. -/
theorem marked_selected_count {n : ℕ} (p : Parameters n) (x : M2Word n) (σ : p.Seed) :
    stratifiedResetCount (marked p x) σ = liftCount 2 p.J (p.selected σ) x := by
  unfold marked
  rw [← selected_card_eq_resetCount (R := eligibleEventStarts (extendWord x) p.J (denseMask p.J).starts 2)
    p.thinning_pos
    (fun i hi => (denseMask p.J).subset (Finset.mem_inter.mp hi).2), ← eligibleEventStarts_thin]
  rfl

/-- Exact mean of the actual selected event count. -/
theorem selected_count_average {n : ℕ} (p : Parameters n) (x : M2Word n) :
    stratifiedAverage (fun σ : p.Seed => (liftCount 2 p.J (p.selected σ) x : ℝ)) =
      liftCount 2 p.J (denseMask p.J) x / (p.B : ℝ) := by
  simpa only [liftCount, Parameters.selected] using
    CarrierThinning.eventCount_average (extendWord x) p.J (denseMask p.J) p.thinning_pos 2

/-- Exact mean of the actual selected closed-successor volume, equal to `U₁/B`. -/
theorem selected_volume_average {n : ℕ} (p : Parameters n) (x : M2Word n) :
    stratifiedAverage (fun σ : p.Seed => (liftVolume 2 p.J (p.selected σ) x : ℝ)) =
      liftVolume 2 p.J (denseMask p.J) x / (p.B : ℝ) := by
  simpa only [liftVolume, Parameters.selected] using
    CarrierThinning.lowerEventVolume_average (extendWord x) p.J (denseMask p.J) p.thinning_pos 2

/-- Any useful positive threshold necessarily occurs in the branch's public dyadic schedule. -/
theorem threshold_mem_of_count {n : ℕ} (p : Parameters n) (σ : p.Seed)
    (x : M2Word n) {j : ℕ} (hr : 2 ^ j ≤ liftCount 2 p.J (p.selected σ) x) :
    0 < carrierSize p.J (p.selected σ) ∧
      j < eligibleThresholdDepth (carrierSize p.J (p.selected σ)) := by
  have hsize := hr.trans (liftCount_le_carrierSize (q := 2) p.J (p.selected σ) x)
  refine ⟨(pow_pos (by decide : 0 < 2) j).trans_le hsize, ?_⟩
  have := Nat.le_log_of_pow_le (by decide : 1 < 2) hsize
  unfold eligibleThresholdDepth
  omega

/-- A useful threshold supplies the complete seed branch's NO bound, without
any volume condition on that positive word. -/
theorem maskPreparation_positive_failure (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (σ : p.Seed) (x : M2Word n) (j : ℕ)
    (hr : 2 ^ j ≤ liftCount 2 p.J (p.selected σ) x) :
    (maskPreparation F p σ).prob x none ≤ eligibleTargetError p.e p.a (2 ^ j) := by
  obtain ⟨hk, hj⟩ := threshold_mem_of_count p σ x hr
  rw [maskPreparation, dite_eq_left hk]
  exact (maskSystem F p σ hk).positive_failure j hj x hr

/-- The useful-threshold stage factor, retaining both stopped-query work and
actual circuit failure probability. -/
noncomputable def thresholdFactor {n : ℕ} (p : Parameters n) (j : ℕ) : ℝ :=
  ((j : ℝ) + 1) * (liftThresholdRatio (1 / 8)) ^ j + eligibleTargetError p.e p.a (2 ^ j)

/-- Useful-threshold factors are nonnegative. -/
theorem thresholdFactor_nonneg {n : ℕ} (p : Parameters n) (j : ℕ) :
    0 ≤ thresholdFactor p j := by
  unfold thresholdFactor eligibleTargetError
  have := (liftThresholdRatio_mem (by norm_num : (0 : ℝ) < 1 / 8)).1
  positivity

/-- The actual seed branch has the positive count-sensitive expected cost,
while all tests at larger thresholds remain unrestricted off promise. -/
theorem maskPreparation_positive_cost (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (σ : p.Seed) (x : M2Word n) (j : ℕ)
    (hr : 2 ^ j ≤ liftCount 2 p.J (p.selected σ) x) :
    (maskPreparation F p σ).cost x ≤ capBound F p * thresholdFactor p j := by
  obtain ⟨hk, hj⟩ := threshold_mem_of_count p σ x hr
  rw [maskPreparation, dite_eq_left hk]
  have h := (maskSystem F p σ hk).positive_cost (eligibleTwo_prefactors_one_le F.coefficient_ge_one p.scale_pos).1
    (eligibleTwo_prefactors_one_le F.coefficient_ge_one p.scale_pos).2
    (by norm_num) (by norm_num) p.scale_pos hk j hj x hr
  have hm := scheduleConstant_mono
    (N := eligibleTwoNegative F.coefficient p.scale)
    (P := eligibleTwoPositive F.coefficient p.scale)
    (by linarith [(eligibleTwo_prefactors_one_le F.coefficient_ge_one p.scale_pos).1])
    (by linarith [(eligibleTwo_prefactors_one_le F.coefficient_ge_one p.scale_pos).2])
    p.scale p.volumeBudget p.e p.a (p.selected_size_le σ)
  have hmul := mul_le_mul_of_nonneg_right hm (thresholdFactor_nonneg p j)
  have hdiv := div_le_div_of_nonneg_right hmul (sq_nonneg (1 - (liftThresholdRatio (1 / 8))))
  apply h.trans
  simpa only [thresholdFactor, capBound, scheduleBound, div_mul_eq_mul_div] using hdiv

/-- All-input YES bound for a single branch; positive inputs are charged by
count and high-volume negatives are charged only through their volume ratio. -/
theorem maskPreparation_yes (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (ha : 0 < p.a) (σ : p.Seed) (x : M2Word n) :
    (maskPreparation F p σ).prob x (some ()) ≤
      (liftCount 2 p.J (p.selected σ) x : ℝ) +
        (liftVolume 2 p.J (p.selected σ) x : ℝ) / p.volumeBudget +
          2 * (1 / 2 : ℝ) ^ p.e := by
  unfold maskPreparation
  split_ifs with hk
  · exact (maskSystem F p σ hk).yes_le_count_volume p.volumeBudget_pos ha x
  · rw [Preparation.never_prob]
    simp only [Option.some_ne_none, ite_false]
    positivity

/-- The fresh-stage early-NO tail is the count's Chebyshev lower tail plus
one actual useful-threshold circuit error, with no volume assumption. -/
theorem preparation_no (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n) (x : M2Word n)
    (hs : 0 < liftCount 2 p.J (denseMask p.J) x) (j : ℕ)
    (ht : ((2 ^ j : ℕ) : ℝ) ≤ ((liftCount 2 p.J (denseMask p.J) x : ℝ) / p.B) / 2) :
    (preparation F p).prob x none ≤
      4 / ((liftCount 2 p.J (denseMask p.J) x : ℝ) / p.B) +
        eligibleTargetError p.e p.a (2 ^ j) := by
  rw [preparation_prob]
  have h := stratifiedPreparation_average_no p.thinning_pos (marked p x)
    (by simpa only [marked_card] using hs) (maskPreparation F p) x (2 ^ j)
    (eligibleTargetError p.e p.a (2 ^ j)) (by unfold eligibleTargetError; positivity)
    (by simpa only [marked_card] using ht)
    (fun σ hr => maskPreparation_positive_failure F p σ x j (by
      simpa only [marked_selected_count] using hr))
  simpa only [marked_card] using h

/-- The input-sensitive fresh-stage expected cost includes every bad mask
and error path, paying the public cap only on the Chebyshev exceptional set. -/
theorem preparation_cost_count (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n) (x : M2Word n)
    (hs : 0 < liftCount 2 p.J (denseMask p.J) x) (j : ℕ)
    (ht : ((2 ^ j : ℕ) : ℝ) ≤ ((liftCount 2 p.J (denseMask p.J) x : ℝ) / p.B) / 2) :
    (preparation F p).cost x ≤ capBound F p *
      (4 / ((liftCount 2 p.J (denseMask p.J) x : ℝ) / p.B) + thresholdFactor p j) := by
  rw [preparation_cost]
  have h := stratifiedPreparation_average_cost p.thinning_pos (marked p x)
    (by simpa only [marked_card] using hs) (maskPreparation F p) x (2 ^ j)
    (capBound F p) (capBound F p * thresholdFactor p j) (capBound_nonneg F p)
    (mul_nonneg (capBound_nonneg F p) (thresholdFactor_nonneg p j))
    (by simpa only [marked_card] using ht) (fun σ => maskPreparation_cost_cap F p σ x)
    (fun σ hr => maskPreparation_positive_cost F p σ x j (by
      simpa only [marked_selected_count] using hr))
  simp only [marked_card] at h
  convert h using 1; ring

/-- Exact unconditional late-YES bound in the actual selected volume mean. -/
theorem preparation_yes (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (ha : 0 < p.a) (x : M2Word n) :
    (preparation F p).prob x (some ()) ≤
      (liftCount 2 p.J (denseMask p.J) x : ℝ) / p.B +
        ((liftVolume 2 p.J (denseMask p.J) x : ℝ) / p.B) / p.volumeBudget +
          2 * (1 / 2 : ℝ) ^ p.e := by
  rw [preparation_prob]
  have hp := stratifiedAverage_mono (fun σ : p.Seed => maskPreparation_yes F p ha σ x)
  simp_rw [div_eq_mul_inv, mul_comm (liftVolume 2 p.J (p.selected _) x : ℝ)] at hp
  rw [stratifiedAverage_add, stratifiedAverage_add, stratifiedAverage_mul,
    stratifiedAverage_const p.thinning_pos, selected_count_average, selected_volume_average] at hp
  convert hp using 1; ring

/-- The integer negative-volume budget dominates the intended real ratio. -/
theorem Parameters.volumeBudget_mul_ge {n : ℕ} (p : Parameters n) :
    p.C * (p.k + p.W) ≤ p.B * p.volumeBudget := by
  have hmod := Nat.mod_lt (p.C * (p.k + p.W)) p.thinning_pos
  have hdiv := Nat.mod_add_div (p.C * (p.k + p.W)) p.B
  dsimp [Parameters.volumeBudget]
  nlinarith

/-- The late-YES volume term is `U₁/(C(k+W))`, not a conditional-volume bound. -/
theorem preparation_yes_budget (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (ha : 0 < p.a) (hC : 0 < p.C) (hkW : 0 < p.k + p.W) (x : M2Word n) :
    (preparation F p).prob x (some ()) ≤
      (liftCount 2 p.J (denseMask p.J) x : ℝ) / p.B +
        (liftVolume 2 p.J (denseMask p.J) x : ℝ) / (p.C * (p.k + p.W) : ℕ) +
          2 * (1 / 2 : ℝ) ^ p.e := by
  have hb := preparation_yes F p ha x
  have hden : (0 : ℝ) < (p.C * (p.k + p.W) : ℕ) := by
    exact_mod_cast Nat.mul_pos hC hkW
  have hmul : ((p.C * (p.k + p.W) : ℕ) : ℝ) ≤ (p.B : ℝ) * p.volumeBudget := by
    exact_mod_cast p.volumeBudget_mul_ge
  have hv := div_le_div_of_nonneg_left
    (show (0 : ℝ) ≤ liftVolume 2 p.J (denseMask p.J) x by positivity) hden hmul
  rw [div_div] at hb
  linarith

/-- On the stated original volume promise, sufficiently sparse fresh masks
have YES probability at most their mean count plus `1/C` and detector error. -/
theorem preparation_yes_of_volume (F : EligibleTwoDetectorFamily) {n : ℕ} (p : Parameters n)
    (ha : 0 < p.a) (hC : 0 < p.C) (hkW : 0 < p.k + p.W) (x : M2Word n)
    (hV : liftVolume 2 p.J (denseMask p.J) x ≤ p.W) :
    (preparation F p).prob x (some ()) ≤
      (liftCount 2 p.J (denseMask p.J) x : ℝ) / p.B + 1 / (p.C : ℝ) +
        2 * (1 / 2 : ℝ) ^ p.e := by
  have h := preparation_yes_budget F p ha hC hkW x
  have hnum : (liftVolume 2 p.J (denseMask p.J) x : ℝ) ≤ (p.k + p.W : ℕ) := by
    exact_mod_cast hV.trans (Nat.le_add_left _ _)
  have hd : (0 : ℝ) < (p.C * (p.k + p.W) : ℕ) := by exact_mod_cast Nat.mul_pos hC hkW
  have hv := div_le_div_of_nonneg_right hnum hd.le
  have he : ((p.k + p.W : ℕ) : ℝ) / (p.C * (p.k + p.W) : ℕ) = 1 / (p.C : ℝ) := by
    push_cast
    have hsum : (p.k : ℝ) + p.W ≠ 0 := by exact_mod_cast hkW.ne'
    field_simp
  rw [he] at hv
  linarith

end MonoidProduct.FixedHeight.EligibleTwoPhysicalStage
