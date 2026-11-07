import MonoidProduct.Dyck.FixedHeight.CarrierDetectorStage

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Unconditional count-sensitive laws for actual fresh carrier stages

Positive detector promises are volume-free. Chebyshev charges all low-count
masks at their full public cap. Late YES bounds use the exact unconditional
physical volume mean, never a conditional expectation over successful seeds.
-/

namespace MonoidProduct.FixedHeight.CarrierDetectorStage
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- The physical event starts expressed in fixed public slots, for analysis only. -/
noncomputable def marked {n : ℕ} (p : Parameters n) (x : M2Word n) :
    Finset (StratifiedSite (blockCount p.S.carrier p.B) p.B) :=
  markedSites p.S.carrier p.thinning_pos (eligibleEventStarts (extendWord x) p.J p.S.starts 1)

/-- The analysis-only marked-slot set has exactly the actual input event count. -/
theorem marked_card {n : ℕ} (p : Parameters n) (x : M2Word n) :
    (marked p x).card = CarrierBase.localResetCount x p.J p.S := by
  unfold marked
  rw [markedSites_card (R := eligibleEventStarts (extendWord x) p.J p.S.starts 1)
    p.thinning_pos (fun i hi => p.S.subset (Finset.mem_inter.mp hi).2)]
  exact eventCount_one _ _ _

/-- Selected marked-slot counts equal the actual physical event count seen by the detector. -/
theorem marked_selected_count {n : ℕ} (p : Parameters n) (x : M2Word n) (σ : p.Seed) :
    stratifiedResetCount (marked p x) σ = CarrierBase.localResetCount x p.J (p.selected σ) := by
  unfold marked
  rw [← selected_card_eq_resetCount (R := eligibleEventStarts (extendWord x) p.J p.S.starts 1)
    p.thinning_pos
    (fun i hi => p.S.subset (Finset.mem_inter.mp hi).2), ← eligibleEventStarts_thin]
  exact eventCount_one _ _ _

/-- Exact mean of the actual selected event count. -/
theorem selected_count_average {n : ℕ} (p : Parameters n) (x : M2Word n) :
    stratifiedAverage (fun σ : p.Seed => (CarrierBase.localResetCount x p.J (p.selected σ) : ℝ)) =
      CarrierBase.localResetCount x p.J p.S / (p.B : ℝ) := by
  simpa only [eventCount_one, Parameters.selected] using
    CarrierThinning.eventCount_average (extendWord x) p.J p.S p.thinning_pos 1

/-- Exact mean of the actual selected closed-successor volume, equal to `U₁/B`. -/
theorem selected_volume_average {n : ℕ} (p : Parameters n) (x : M2Word n) :
    stratifiedAverage (fun σ : p.Seed => (localClosedVolume x p.J (p.selected σ) : ℝ)) =
      localClosedVolume x p.J p.S / (p.B : ℝ) := by
  simpa only [eventVolume_zero, Parameters.selected] using
    CarrierThinning.eventVolume_average (extendWord x) p.J p.S p.thinning_pos 0

/-- Any useful positive threshold necessarily occurs in the branch's public dyadic schedule. -/
theorem threshold_mem_of_count {n : ℕ} (p : Parameters n) (σ : p.Seed)
    (x : M2Word n) {j : ℕ} (hr : 2 ^ j ≤ CarrierBase.localResetCount x p.J (p.selected σ)) :
    0 < carrierSize p.J (p.selected σ) ∧
      j < eligibleThresholdDepth (carrierSize p.J (p.selected σ)) := by
  have hsize := hr.trans (CarrierBase.localResetCount_le_carrierSize x p.J (p.selected σ))
  refine ⟨(pow_pos (by decide : 0 < 2) j).trans_le hsize, ?_⟩
  have := Nat.le_log_of_pow_le (by decide : 1 < 2) hsize
  unfold eligibleThresholdDepth
  omega

/-- A useful threshold supplies the complete seed branch's NO bound, without
any volume condition on that positive word. -/
theorem maskPreparation_positive_failure (F : DetectorFamily) {n : ℕ} (p : Parameters n)
    (σ : p.Seed) (x : M2Word n) (j : ℕ)
    (hr : 2 ^ j ≤ CarrierBase.localResetCount x p.J (p.selected σ)) :
    (maskPreparation F p σ).prob x none ≤ eligibleTargetError p.e p.a (2 ^ j) := by
  obtain ⟨hk, hj⟩ := threshold_mem_of_count p σ x hr
  rw [maskPreparation, dite_eq_left hk]
  exact (maskSystem F p σ hk).positive_failure j hj x hr

/-- The useful-threshold stage factor, retaining both stopped-query work and
actual circuit failure probability. -/
noncomputable def thresholdFactor {n : ℕ} (p : Parameters n) (j : ℕ) : ℝ :=
  ((j : ℝ) + 1) * thresholdRatio ^ j + eligibleTargetError p.e p.a (2 ^ j)

/-- Useful-threshold factors are nonnegative. -/
theorem thresholdFactor_nonneg {n : ℕ} (p : Parameters n) (j : ℕ) :
    0 ≤ thresholdFactor p j := by
  unfold thresholdFactor eligibleTargetError
  have := thresholdRatio_mem.1
  positivity

/-- The actual seed branch has the positive count-sensitive expected cost,
while all tests at larger thresholds remain unrestricted off promise. -/
theorem maskPreparation_positive_cost (F : DetectorFamily) {n : ℕ} (p : Parameters n)
    (σ : p.Seed) (x : M2Word n) (j : ℕ)
    (hr : 2 ^ j ≤ CarrierBase.localResetCount x p.J (p.selected σ)) :
    (maskPreparation F p σ).cost x ≤ capBound F p * thresholdFactor p j := by
  obtain ⟨hk, hj⟩ := threshold_mem_of_count p σ x hr
  rw [maskPreparation, dite_eq_left hk]
  have h := (maskSystem F p σ hk).positive_cost F.coefficient_ge_one p.scale_pos hk j hj x hr
  have hm := scheduleConstant_mono (K := F.coefficient) (by linarith [F.coefficient_ge_one])
    p.scale p.volumeBudget p.e p.a (p.selected_size_le σ)
  have hmul := mul_le_mul_of_nonneg_right hm (thresholdFactor_nonneg p j)
  have hdiv := div_le_div_of_nonneg_right hmul (sq_nonneg (1 - thresholdRatio))
  apply h.trans
  simpa only [thresholdFactor, capBound, scheduleBound, div_mul_eq_mul_div] using hdiv

/-- All-input YES bound for a single branch; positive inputs are charged by
count and high-volume negatives are charged only through their volume ratio. -/
theorem maskPreparation_yes (F : DetectorFamily) {n : ℕ} (p : Parameters n)
    (ha : 0 < p.a) (σ : p.Seed) (x : M2Word n) :
    (maskPreparation F p σ).prob x (some ()) ≤
      (CarrierBase.localResetCount x p.J (p.selected σ) : ℝ) +
        (localClosedVolume x p.J (p.selected σ) : ℝ) / p.volumeBudget +
          2 * (1 / 2 : ℝ) ^ p.e := by
  unfold maskPreparation
  split_ifs with hk
  · exact (maskSystem F p σ hk).yes_le_count_volume p.volumeBudget_pos ha x
  · rw [Preparation.never_prob]
    simp only [Option.some_ne_none, ite_false]
    positivity

/-- The fresh-stage early-NO tail is the count's Chebyshev lower tail plus
one actual useful-threshold circuit error, with no volume assumption. -/
theorem preparation_no (F : DetectorFamily) {n : ℕ} (p : Parameters n) (x : M2Word n)
    (hs : 0 < CarrierBase.localResetCount x p.J p.S) (j : ℕ)
    (ht : ((2 ^ j : ℕ) : ℝ) ≤ ((CarrierBase.localResetCount x p.J p.S : ℝ) / p.B) / 2) :
    (preparation F p).prob x none ≤
      4 / ((CarrierBase.localResetCount x p.J p.S : ℝ) / p.B) +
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
theorem preparation_cost_count (F : DetectorFamily) {n : ℕ} (p : Parameters n) (x : M2Word n)
    (hs : 0 < CarrierBase.localResetCount x p.J p.S) (j : ℕ)
    (ht : ((2 ^ j : ℕ) : ℝ) ≤ ((CarrierBase.localResetCount x p.J p.S : ℝ) / p.B) / 2) :
    (preparation F p).cost x ≤ capBound F p *
      (4 / ((CarrierBase.localResetCount x p.J p.S : ℝ) / p.B) + thresholdFactor p j) := by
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
theorem preparation_yes (F : DetectorFamily) {n : ℕ} (p : Parameters n)
    (ha : 0 < p.a) (x : M2Word n) :
    (preparation F p).prob x (some ()) ≤
      (CarrierBase.localResetCount x p.J p.S : ℝ) / p.B +
        ((localClosedVolume x p.J p.S : ℝ) / p.B) / p.volumeBudget +
          2 * (1 / 2 : ℝ) ^ p.e := by
  rw [preparation_prob]
  have hp := stratifiedAverage_mono (fun σ : p.Seed => maskPreparation_yes F p ha σ x)
  simp_rw [div_eq_mul_inv, mul_comm (localClosedVolume x p.J (p.selected _) : ℝ)] at hp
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
theorem preparation_yes_budget (F : DetectorFamily) {n : ℕ} (p : Parameters n)
    (ha : 0 < p.a) (hC : 0 < p.C) (hkW : 0 < p.k + p.W) (x : M2Word n) :
    (preparation F p).prob x (some ()) ≤
      (CarrierBase.localResetCount x p.J p.S : ℝ) / p.B +
        (localClosedVolume x p.J p.S : ℝ) / (p.C * (p.k + p.W) : ℕ) +
          2 * (1 / 2 : ℝ) ^ p.e := by
  have hb := preparation_yes F p ha x
  have hden : (0 : ℝ) < (p.C * (p.k + p.W) : ℕ) := by
    exact_mod_cast Nat.mul_pos hC hkW
  have hmul : ((p.C * (p.k + p.W) : ℕ) : ℝ) ≤ (p.B : ℝ) * p.volumeBudget := by
    exact_mod_cast p.volumeBudget_mul_ge
  have hv := div_le_div_of_nonneg_left
    (show (0 : ℝ) ≤ localClosedVolume x p.J p.S by positivity) hden hmul
  rw [div_div] at hb
  linarith

/-- On the stated original volume promise, sufficiently sparse fresh masks
have YES probability at most their mean count plus `1/C` and detector error. -/
theorem preparation_yes_of_volume (F : DetectorFamily) {n : ℕ} (p : Parameters n)
    (ha : 0 < p.a) (hC : 0 < p.C) (hkW : 0 < p.k + p.W) (x : M2Word n)
    (hV : localClosedVolume x p.J p.S ≤ p.W) :
    (preparation F p).prob x (some ()) ≤
      (CarrierBase.localResetCount x p.J p.S : ℝ) / p.B + 1 / (p.C : ℝ) +
        2 * (1 / 2 : ℝ) ^ p.e := by
  have h := preparation_yes_budget F p ha hC hkW x
  have hnum : (localClosedVolume x p.J p.S : ℝ) ≤ (p.k + p.W : ℕ) := by
    exact_mod_cast hV.trans (Nat.le_add_left _ _)
  have hd : (0 : ℝ) < (p.C * (p.k + p.W) : ℕ) := by exact_mod_cast Nat.mul_pos hC hkW
  have hv := div_le_div_of_nonneg_right hnum hd.le
  have he : ((p.k + p.W : ℕ) : ℝ) / (p.C * (p.k + p.W) : ℕ) = 1 / (p.C : ℝ) := by
    push_cast
    have hsum : (p.k : ℝ) + p.W ≠ 0 := by exact_mod_cast hkW.ne'
    field_simp
  rw [he] at hv
  linarith

end MonoidProduct.FixedHeight.CarrierDetectorStage
