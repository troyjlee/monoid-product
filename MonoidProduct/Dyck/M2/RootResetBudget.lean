import MonoidProduct.Dyck.M2.RootResetPreparation
import MonoidProduct.Dyck.M2.EligibleFinderAverage
import MonoidProduct.Dyck.M2.ResetOutputValidity

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # All-input expected query and exact-validity budget of the complete reset preparation -/
namespace MonoidProduct.M2
open MonoidProduct.Infix MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation MonoidProduct.ColoredInversion

/-- The quantity charged by exact validity purification, including every erroneous output. -/
noncomputable def resetPreparationBudget {n : ℕ} (M : ℕ)
    (P : Preparation (Fin n) LazyLetter (ResetOutput n)) (x : M2Word n) : ℝ :=
  2 * P.cost x + prepExpectation P x (resetOutputValidityCost M)

/-- Query and validity work are nonnegative on every input. -/
theorem resetPreparationBudget_nonneg {n : ℕ} (M : ℕ)
    (P : Preparation (Fin n) LazyLetter (ResetOutput n)) (x : M2Word n) :
    0 ≤ resetPreparationBudget M P x :=
  add_nonneg (mul_nonneg (by norm_num) (P.cost_nonneg x))
    (Finset.sum_nonneg fun p _ => mul_nonneg (P.prob_nonneg x p)
      (resetOutputValidityCost_nonneg M p))

/-- The complete budget composes with exact retained-history probabilities. -/
theorem resetPreparationBudget_bind {n : ℕ} {O : Type} [Fintype O] [DecidableEq O]
    (M : ℕ) (P : Preparation (Fin n) LazyLetter O)
    (Q : O → Preparation (Fin n) LazyLetter (ResetOutput n)) (x : M2Word n) :
    resetPreparationBudget M (P.bind Q) x =
      2 * P.cost x + ∑ o, P.prob x o * resetPreparationBudget M (Q o) x := by
  simp only [resetPreparationBudget, bind_cost, prepExpectation_bind, mul_add,
    Finset.sum_add_distrib]
  have he : (∑ o, P.prob x o * (2 * (Q o).cost x)) =
      2 * ∑ o, P.prob x o * (Q o).cost x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    ring
  rw [he]
  ring

/-- Failure carries neither query work nor a validity charge. -/
theorem resetPreparationBudget_failure {n : ℕ} (M : ℕ) (x : M2Word n) :
    resetPreparationBudget M (Preparation.pure none) x = 0 := by
  rw [resetPreparationBudget, prepExpectation_pure]
  change (2 : ℝ) * 0 + 0 = 0
  ring

/-- Total output clipping never increases a signed pair's verification span. -/
theorem unpadResetOutput_validityCost {n N : ℕ} (M : ℕ) (p : EligibleLabel N) :
    resetOutputValidityCost M (unpadResetOutput n p) ≤ 16 * eligiblePairScale p := by
  cases p with
  | zero => simp only [unpadResetOutput, resetOutputValidityCost, eligiblePairScale, mul_zero, le_refl]
  | fail => simp only [unpadResetOutput, resetOutputValidityCost, eligiblePairScale, mul_zero, le_refl]
  | split i j => exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  | pair i j a =>
    dsimp [unpadResetOutput]
    split_ifs <;> simp only [resetOutputValidityCost, eligiblePairScale, pairWidth] <;>
      first | exact le_rfl | positivity

/-- Arbitrary nonnegative output charges commute with the unconditional fresh-mask mixture. -/
theorem stratifiedPreparation_expectation {k b n : ℕ} {O : Type} [Fintype O] [DecidableEq O]
    (hb : 0 < b) (P : StratifiedMask k b → Preparation (Fin n) LazyLetter O)
    (x : M2Word n) (f : O → ℝ) :
    prepExpectation (stratifiedPreparation hb P) x f =
      stratifiedAverage (fun σ => prepExpectation (P σ) x f) := by
  unfold prepExpectation
  rw [stratifiedAverage_sum]
  apply Finset.sum_congr rfl
  intro o _
  rw [stratifiedPreparation_prob]
  simpa only [mul_comm] using (stratifiedAverage_mul (f o) (fun σ => (P σ).prob x o)).symm

/-- The isolated finder retains the exact unconditional expected query-plus-span work. -/
theorem stratifiedIsolationFinder_work {k b : ℕ} (hb : 0 < b) (W t : ℕ)
    (x : M2Word (k * b)) :
    finderWork (stratifiedIsolationFinder hb W t) x =
      stratifiedAverage (fun σ => finderWork (stratifiedEligibleFinder hb σ W t) x) := by
  unfold stratifiedIsolationFinder finderWork
  rw [stratifiedPreparation_cost, stratifiedPreparation_expectation, stratifiedAverage_add]

/-- Oracle simulation and total endpoint decoding cost at most sixteen times
the padded finder's query-plus-span work, without discarding invalid outputs. -/
theorem simulateUnpad_budget {n N : ℕ} (hn : 0 < n) (M : ℕ)
    (P : Preparation (Fin N) LazyLetter (EligibleLabel N)) (x : M2Word n) :
    resetPreparationBudget M ((simulatePaddedPreparation hn P).relabel (unpadResetOutput n)) x ≤
      16 * finderWork P (paddedWord N x) := by
  rw [resetPreparationBudget, prepExpectation_relabel]
  change 2 * (simulatePaddedPreparation hn P).cost x + _ ≤ _
  rw [simulatePaddedPreparation_cost]
  have hs : prepExpectation (simulatePaddedPreparation hn P) x
      (fun p => resetOutputValidityCost M (unpadResetOutput n p)) ≤
      16 * prepExpectation P (paddedWord N x) eligiblePairScale := by
    unfold prepExpectation
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    rw [simulatePaddedPreparation_prob]
    have h := mul_le_mul_of_nonneg_left (unpadResetOutput_validityCost (n := n) M p)
      (P.prob_nonneg (paddedWord N x) p)
    convert h using 1 <;> ring
  unfold finderWork
  simp only [Function.comp_def]
  nlinarith [P.cost_nonneg (paddedWord N x)]

/-- A reciprocal fourth root is exactly the negative quarter power. -/
theorem div_doubleSqrt_eq_mul_rpow {b : ℝ} (hb : 0 < b) (a : ℝ) :
    a / Real.sqrt (Real.sqrt b) = a * b ^ (-1 / 4 : ℝ) := by
  have hq : Real.sqrt (Real.sqrt b) = b ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hb.le]
    norm_num
  rw [hq, div_eq_mul_inv, show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.rpow_neg hb.le]

/-- A length-independent branch coefficient covers every scheduled isolation block. -/
noncomputable def isolatedResetBudgetConstant : ℝ :=
  16 * finderAverageConstant 1073741824 12 * Real.sqrt (2097153 : ℝ)

/-- The public isolated-branch coefficient is nonnegative. -/
theorem isolatedResetBudgetConstant_nonneg : 0 ≤ isolatedResetBudgetConstant := by
  unfold isolatedResetBudgetConstant finderAverageConstant
  positivity [finderWorkConstant_nonneg]

/-- Every actual isolation branch has the quarter-power block saving on all inputs. -/
theorem isolatedResetPreparation_budget {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    (hcap : b ≤ 2048 * n) (M : ℕ) (x : M2Word n) :
    resetPreparationBudget M (isolatedResetPreparation hn hb) x ≤
      isolatedResetBudgetConstant * Real.sqrt (n : ℝ) * (b : ℝ) ^ (-1 / 4 : ℝ) := by
  let B := isolationBlock b
  have hB : 0 < B := by dsimp [B, isolationBlock]; omega
  let k := paddingBlocks n B
  have hk : 0 < k := paddingBlocks_pos n B
  have hf := stratifiedEligibleFinder_work_sqrt_div hk hB 1073741824 (by norm_num) 12
    (paddedWord (k * B) x)
  rw [← stratifiedIsolationFinder_work] at hf
  have hs := simulateUnpad_budget hn M (stratifiedIsolationFinder (k := k) hB (1073741824 * k) 12) x
  change resetPreparationBudget M (isolatedResetPreparation hn hb) x ≤ _ at hs
  have hN : (k * B : ℕ) ≤ 2097153 * n := by
    apply blockPaddedLength_le_multiple n 2097152 hB
    dsimp [B, isolationBlock]
    omega
  have hsqrt := Real.sqrt_le_sqrt (show ((k * B : ℕ) : ℝ) ≤ 2097153 * n by exact_mod_cast hN)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2097153)] at hsqrt
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hbB : (b : ℝ) ≤ B := by exact_mod_cast (show b ≤ B by dsimp [B, isolationBlock]; omega)
  have hp := Real.rpow_le_rpow_of_nonpos hb0 hbB (by norm_num : (-1 / 4 : ℝ) ≤ 0)
  rw [div_doubleSqrt_eq_mul_rpow hB0] at hf
  have hF : 0 ≤ finderAverageConstant 1073741824 12 := by
    unfold finderAverageConstant
    positivity [finderWorkConstant_nonneg]
  calc
    _ ≤ 16 * finderWork (stratifiedIsolationFinder hB (1073741824 * k) 12)
        (paddedWord (k * B) x) := hs
    _ ≤ 16 * (finderAverageConstant 1073741824 12 * Real.sqrt (k * B : ℕ) *
        (B : ℝ) ^ (-1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hf (by norm_num)
    _ ≤ 16 * (finderAverageConstant 1073741824 12 *
        (Real.sqrt 2097153 * Real.sqrt (n : ℝ)) * (b : ℝ) ^ (-1 / 4 : ℝ)) := by gcongr
    _ = _ := by unfold isolatedResetBudgetConstant; ring

/-- All terminal outcomes, including false claims, have the fixed-cap square-root budget. -/
theorem terminalResetPreparation_budget {n : ℕ} (hn : 0 < n) (M : ℕ) (x : M2Word n) :
    resetPreparationBudget M (terminalResetPreparation M) x ≤
      (2 * terminalPreparationConstant M + 2 * terminalSummaryConstant M) * Real.sqrt (n : ℝ) := by
  rw [resetPreparationBudget, terminalResetPreparation, prepExpectation_relabel]
  change 2 * (terminalPreparation M).cost x + _ ≤ _
  have hs : prepExpectation (terminalPreparation M) x
      (fun p => resetOutputValidityCost (n := n) M (Option.map Sum.inr p)) ≤
      2 * terminalSummaryConstant M * Real.sqrt (n : ℝ) := by
    apply prepExpectation_le_of_support
    intro p _
    cases p
    · exact mul_nonneg (mul_nonneg (by norm_num) (terminalSummaryConstant_nonneg M))
        (Real.sqrt_nonneg _)
    · exact le_rfl
  have hc := terminalPreparation_cost M hn x
  simp only [Function.comp_def]
  nlinarith

/-- A reciprocal-density stopping tail converts quarter-power branch costs into
an eighth-power envelope, uniformly including the zero-reset case. -/
theorem resetStop_power_envelope (m b : ℕ) (hb : 0 < b) (p : ℝ) (hp : p ≤ 1)
    (htail : 2 ≤ (m : ℝ) / b → p ≤ 8 / ((m : ℝ) / b)) :
    p * (b : ℝ) ^ (-1 / 4 : ℝ) ≤
      16 * rootEnvelope m * (b : ℝ) ^ (-1 / 8 : ℝ) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hpw := Real.rpow_nonneg hb0.le (-1 / 8 : ℝ)
  by_cases hμ : 2 ≤ (m : ℝ) / b
  · have hm0 : (0 : ℝ) < m := by
      have h := (le_div_iff₀ hb0).mp hμ
      nlinarith
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast
      (show 0 < m by exact_mod_cast hm0)
    have he := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (m : ℝ) / b)
      (by norm_num : (-1 : ℝ) ≤ -1 / 8)
    rw [Real.rpow_neg_one] at he
    have ht : p ≤ 8 * ((m : ℝ) / b) ^ (-1 / 8 : ℝ) :=
      (htail hμ).trans (by simpa only [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 8))
    have hr : (m : ℝ) ^ (-1 / 8 : ℝ) ≤ 2 * rootEnvelope m :=
      reciprocal_eighth_compare hm0 (by positivity) (by norm_num) (by linarith)
    calc
      _ ≤ (8 * ((m : ℝ) / b) ^ (-1 / 8 : ℝ)) * (b : ℝ) ^ (-1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hb0.le _)
      _ = 8 * ((m : ℝ) ^ (-1 / 8 : ℝ) * (b : ℝ) ^ (-1 / 8 : ℝ)) := by
        rw [← stage_density_power_factor hm0 hb0]
        ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hr hpw]
  · have hm : (m : ℝ) + 1 ≤ 3 * b := by
      have h := (div_lt_iff₀ hb0).mp (lt_of_not_ge hμ)
      linarith
    have hr : (b : ℝ) ^ (-1 / 8 : ℝ) ≤ 3 * rootEnvelope m :=
      reciprocal_eighth_compare hb0 (by positivity) (by norm_num) hm
    have he : (b : ℝ) ^ (-1 / 4 : ℝ) =
        (b : ℝ) ^ (-1 / 8 : ℝ) * (b : ℝ) ^ (-1 / 8 : ℝ) := by
      rw [← Real.rpow_add hb0]
      norm_num
    calc
      _ ≤ (b : ℝ) ^ (-1 / 4 : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hb0.le _)
      _ = _ := he
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hr hpw
        nlinarith [rootEnvelope_pos m]

/-- The actual first-NO stopping law satisfies the summable branch-cost envelope. -/
theorem rootReset_stop_weight (F : StratifiedDetectorFamily) {n : ℕ} (hn : 0 < n)
    (x : M2Word n) (i : Fin (scaleScheduleLength n)) :
    (stratifiedScalePreparation F hn 64 8 4 (scaleScheduleLength n)).prob x i.castSucc *
      ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 4 : ℝ) ≤
      16 * rootEnvelope (resetCount x) * ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 8 : ℝ) := by
  apply resetStop_power_envelope (resetCount x) (2 ^ i.val) (Nat.two_pow_pos i.val) _
    ((stratifiedScalePreparation F hn 64 8 4 (scaleScheduleLength n)).prob_le_one x i.castSucc)
  intro hμ
  exact (firstNoPreparation_stop_le (scaleScheduleLength n) _ x i).trans
    (stratifiedDetectorStage_no_envelope F hn (Nat.two_pow_pos i.val) 64 8 (by norm_num) x hμ)

/-- The complete stopping law has a length-independent summable quarter-power mean. -/
theorem rootReset_stop_weight_sum (F : StratifiedDetectorFamily) {n : ℕ} (hn : 0 < n)
    (x : M2Word n) :
    (∑ i : Fin (scaleScheduleLength n),
      (stratifiedScalePreparation F hn 64 8 4 (scaleScheduleLength n)).prob x i.castSucc *
        ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 4 : ℝ)) ≤
      16 * rootEnvelope (resetCount x) / (1 - stageEnvelopeRatio) := by
  calc
    _ ≤ ∑ i : Fin (scaleScheduleLength n),
        16 * rootEnvelope (resetCount x) * ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 8 : ℝ) :=
      Finset.sum_le_sum (fun i _ => rootReset_stop_weight F hn x i)
    _ = (16 * rootEnvelope (resetCount x)) *
        ∑ i : Fin (scaleScheduleLength n), ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 8 : ℝ) := by
      rw [Finset.mul_sum]
    _ ≤ (16 * rootEnvelope (resetCount x)) * (1 / (1 - stageEnvelopeRatio)) :=
      mul_le_mul_of_nonneg_left (scale_eighth_sum_le _) (mul_nonneg (by norm_num) (rootEnvelope_pos (resetCount x)).le)
    _ = _ := by ring

/-- One universal coefficient covers both terminal and isolation continuations. -/
noncomputable def rootResetBranchBudgetConstant : ℝ :=
  2 * terminalPreparationConstant 512 + 2 * terminalSummaryConstant 512 +
    isolatedResetBudgetConstant

/-- The common branch coefficient is nonnegative. -/
theorem rootResetBranchBudgetConstant_nonneg : 0 ≤ rootResetBranchBudgetConstant := by
  unfold rootResetBranchBudgetConstant
  positivity [terminalPreparationConstant_pos 512, terminalSummaryConstant_nonneg 512,
    isolatedResetBudgetConstant_nonneg]

/-- Every tested stopping branch has a common physical quarter-power budget.
The first branch's block weight is one and charges its total terminal verifier. -/
theorem rootResetBranch_budget (F : StratifiedDetectorFamily) {n : ℕ} (hn : 0 < n)
    (x : M2Word n) (i : Fin (scaleScheduleLength n)) :
    resetPreparationBudget 512 (rootResetBranch F hn i.castSucc) x ≤
      rootResetBranchBudgetConstant * Real.sqrt (n : ℝ) *
        ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 4 : ℝ) := by
  by_cases hi : i.val = 0
  · rw [rootResetBranch, ite_eq_left (show i.castSucc.val = 0 from hi)]
    simp only [hi, pow_zero, Nat.cast_one, Real.one_rpow, mul_one]
    have h : 2 * terminalPreparationConstant 512 + 2 * terminalSummaryConstant 512 ≤
        rootResetBranchBudgetConstant := by
      unfold rootResetBranchBudgetConstant
      linarith [isolatedResetBudgetConstant_nonneg]
    exact (terminalResetPreparation_budget hn 512 x).trans
      (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))
  · rw [rootResetBranch, ite_eq_right (show ¬i.castSucc.val = 0 from hi),
      ite_eq_left (show i.castSucc.val < scaleScheduleLength n from i.isLt)]
    apply (isolatedResetPreparation_budget hn (Nat.two_pow_pos i.val)
      (scaleSchedule_block_cap hn i) 512 x).trans
    have h : isolatedResetBudgetConstant ≤ rootResetBranchBudgetConstant := by
      unfold rootResetBranchBudgetConstant
      linarith [terminalPreparationConstant_pos 512, terminalSummaryConstant_nonneg 512]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Schedule exhaustion has no continuation cost or validity charge. -/
theorem rootResetBranch_exhausted_budget (F : StratifiedDetectorFamily) {n : ℕ}
    (hn : 0 < n) (x : M2Word n) :
    resetPreparationBudget 512 (rootResetBranch F hn (Fin.last (scaleScheduleLength n))) x = 0 := by
  have hN : scaleScheduleLength n ≠ 0 := by unfold scaleScheduleLength; omega
  rw [rootResetBranch, ite_eq_right (show ¬(Fin.last (scaleScheduleLength n)).val = 0 from hN),
    ite_eq_right (by simp)]
  exact resetPreparationBudget_failure 512 x

/-- Every continuation is charged with its actual stopping probability, including
false early stops and erroneous final labels; the exhausted branch costs zero. -/
theorem rootResetBranch_weighted_budget (F : StratifiedDetectorFamily) {n : ℕ}
    (hn : 0 < n) (x : M2Word n) :
    (∑ i : Fin (scaleScheduleLength n + 1),
      (stratifiedScalePreparation F hn 64 8 4 (scaleScheduleLength n)).prob x i *
        resetPreparationBudget 512 (rootResetBranch F hn i) x) ≤
      (16 * rootResetBranchBudgetConstant / (1 - stageEnvelopeRatio)) *
        Real.sqrt (n : ℝ) * rootEnvelope (resetCount x) := by
  rw [Fin.sum_univ_castSucc, rootResetBranch_exhausted_budget, mul_zero, add_zero]
  have hC : 0 ≤ rootResetBranchBudgetConstant * Real.sqrt (n : ℝ) :=
    mul_nonneg rootResetBranchBudgetConstant_nonneg (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ i : Fin (scaleScheduleLength n),
        (stratifiedScalePreparation F hn 64 8 4 (scaleScheduleLength n)).prob x i.castSucc *
          (rootResetBranchBudgetConstant * Real.sqrt (n : ℝ) *
            ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 4 : ℝ)) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (rootResetBranch_budget F hn x i)
        ((stratifiedScalePreparation F hn 64 8 4 (scaleScheduleLength n)).prob_nonneg x i.castSucc))
    _ = (rootResetBranchBudgetConstant * Real.sqrt (n : ℝ)) *
        (∑ i : Fin (scaleScheduleLength n),
          (stratifiedScalePreparation F hn 64 8 4 (scaleScheduleLength n)).prob x i.castSucc *
            ((2 ^ i.val : ℕ) : ℝ) ^ (-1 / 4 : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (rootResetBranchBudgetConstant * Real.sqrt (n : ℝ)) *
        (16 * rootEnvelope (resetCount x) / (1 - stageEnvelopeRatio)) :=
      mul_le_mul_of_nonneg_left (rootReset_stop_weight_sum F hn x) hC
    _ = _ := by ring

/-- A universal coefficient for the full preparation's all-input expected budget. -/
noncomputable def rootResetBudgetConstant (F : StratifiedDetectorFamily) : ℝ :=
  1 + 2 * (3 * (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) *
    stageCapCoefficient F 64 2048 8 4 / (1 - stageEnvelopeRatio)) +
    16 * rootResetBranchBudgetConstant / (1 - stageEnvelopeRatio)

/-- The universal preparation coefficient is at least one. -/
theorem rootResetBudgetConstant_ge_one (F : StratifiedDetectorFamily) :
    1 ≤ rootResetBudgetConstant F := by
  have hr : 0 < 1 - stageEnvelopeRatio := sub_pos.mpr stageEnvelopeRatio_mem.2
  have hA := stageCapCoefficient_nonneg F 64 2048 8 4
  have hB := rootResetBranchBudgetConstant_nonneg
  have he : 0 ≤ 2 * (3 * (8 + 4 / (1 - stageEnvelopeRatio) ^ 2) *
      stageCapCoefficient F 64 2048 8 4 / (1 - stageEnvelopeRatio)) := by positivity
  have hb : 0 ≤ 16 * rootResetBranchBudgetConstant / (1 - stageEnvelopeRatio) := by positivity
  unfold rootResetBudgetConstant
  linarith

/-- The actual complete reset preparation, before purification, has the required
root-envelope budget on every input. No volume event, correctness event, or
valid-output restriction is used in this expected-cost bound. -/
theorem rootResetPreparation_budget (F : StratifiedDetectorFamily) {n : ℕ}
    (hn : 0 < n) (x : M2Word n) :
    resetPreparationBudget 512 (rootResetPreparation F hn) x ≤
      rootResetBudgetConstant F * Real.sqrt (n : ℝ) * rootEnvelope (resetCount x) := by
  have hc := stratifiedScalePreparation_cost_envelope F hn 64 2048 8
    (by norm_num : 0 < 4) (scaleScheduleLength n) (scaleSchedule_block_cap hn) x
  have hb := rootResetBranch_weighted_budget F hn x
  rw [rootResetPreparation, resetPreparationBudget_bind]
  have hr := rootEnvelope_pos (resetCount x)
  have hn0 := Real.sqrt_nonneg (n : ℝ)
  unfold rootResetBudgetConstant
  nlinarith

/-- The final preparation has a positive length-independent expected budget coefficient,
uniformly over physical lengths and every source input. -/
theorem exists_rootResetPreparation_budget (F : StratifiedDetectorFamily) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n) (x : M2Word n),
      resetPreparationBudget 512 (rootResetPreparation F hn) x ≤
        C * Real.sqrt (n : ℝ) * rootEnvelope (resetCount x) :=
  ⟨rootResetBudgetConstant F, lt_of_lt_of_le (by norm_num) (rootResetBudgetConstant_ge_one F),
    fun _ hn x => rootResetPreparation_budget F hn x⟩

end MonoidProduct.M2
