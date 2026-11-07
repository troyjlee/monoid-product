import MonoidProduct.Dyck.M2.EligibleThresholdDetectorLate
import MonoidProduct.Dyck.M2.PhysicalPadding

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual fresh-mask detector stages on the original input oracle -/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- A single absolute constant and actual native circuits for all public mask parameters. -/
structure StratifiedDetectorFamily where
  coefficient : ℝ
  coefficient_ge_one : 1 ≤ coefficient
  system : ∀ (k b : ℕ), 0 < k → 0 < b → ∀ W e a : ℕ,
    ∀ σ : StratifiedMask k b,
      EligibleDyadicSystem (k * b) b (hostWindow (k * b))
        (stratifiedPhysicalMask σ) coefficient W e a

/-- The detector family is constructed from proved physical adversary duals. -/
theorem exists_stratifiedDetectorFamily : Nonempty StratifiedDetectorFamily := by
  classical
  obtain ⟨K, hK, h⟩ := exists_stratifiedEligibleSystems
  exact ⟨⟨K, hK, fun k b hk hb W e a => (h k b hk hb W e a).some⟩⟩

/-- A fixed constructed family; no unproved detector or query theorem is postulated. -/
noncomputable def concreteStratifiedDetectorFamily : StratifiedDetectorFamily :=
  exists_stratifiedDetectorFamily.some

/-- One scale-estimation stage independently samples its mask, runs the actual
finite detector, and simulates all public identity padding by physical input queries. -/
noncomputable def stratifiedDetectorStage (F : StratifiedDetectorFamily)
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b) (C e a : ℕ) :
    Preparation (Fin n) LazyLetter (Option Unit) :=
  simulatePaddedPreparation hn (stratifiedPreparationMixture hb
    (fun σ => (F.system (paddingBlocks n b) b (paddingBlocks_pos n b) hb
      (C * paddingBlocks n b) e a σ).preparation))

/-- Every stage retains a finite input-independent expected-cost cap, including wrong answers. -/
theorem stratifiedDetectorStage_cost_cap (F : StratifiedDetectorFamily)
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b) (C e a : ℕ) (x : M2Word n) :
    (stratifiedDetectorStage F hn hb C e a).cost x ≤
      2 * (eligibleScheduleConstant F.coefficient b (paddingBlocks n b)
        (C * paddingBlocks n b) e a / (1 - thresholdRatio) ^ 2) := by
  rw [stratifiedDetectorStage, simulatePaddedPreparation_cost]
  exact mul_le_mul_of_nonneg_left
    (stratifiedPhysicalDetector_cost_cap (paddingBlocks_pos n b) hb F.coefficient_ge_one
      (F.system (paddingBlocks n b) b (paddingBlocks_pos n b) hb
      (C * paddingBlocks n b) e a) _) (by norm_num)

/-- The late-stage YES bound holds on the original input and after every earlier history. -/
theorem stratifiedDetectorStage_yes (F : StratifiedDetectorFamily)
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b) {C e a : ℕ} (hC : 0 < C) (ha : 0 < a)
    (x : M2Word n) :
    (stratifiedDetectorStage F hn hb C e a).prob x (some ()) ≤
      (resetCount x : ℝ) / b + 1 / (C : ℝ) + 2 * (1 / 2 : ℝ) ^ e := by
  rw [stratifiedDetectorStage, simulatePaddedPreparation_prob]
  have h := stratifiedPhysicalDetector_yes hb
    (Nat.mul_pos hC (paddingBlocks_pos n b)) ha
    (F.system (paddingBlocks n b) b (paddingBlocks_pos n b) hb
      (C * paddingBlocks n b) e a)
    (paddedWord (paddingBlocks n b * b) x)
  rw [resetCount_paddedWord (N := paddingBlocks n b * b) (blockPaddedLength_bounds n hb).1] at h
  have hk : (paddingBlocks n b : ℝ) ≠ 0 := by
    exact_mod_cast (paddingBlocks_pos n b).ne'
  have heq : (paddingBlocks n b : ℝ) / (C * paddingBlocks n b : ℕ) = 1 / (C : ℝ) := by
    push_cast
    field_simp
  simpa only [heq] using h

/-- A useful threshold proves the early-stage NO tail directly on the original word. -/
theorem stratifiedDetectorStage_no (F : StratifiedDetectorFamily)
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b) (C e a : ℕ)
    (x : M2Word n) (hm : 0 < resetCount x)
    (j : ℕ) (hj : j < eligibleThresholdDepth (paddingBlocks n b))
    (ht : ((2 ^ j : ℕ) : ℝ) ≤ ((resetCount x : ℝ) / b) / 2) :
    (stratifiedDetectorStage F hn hb C e a).prob x none ≤
      4 / ((resetCount x : ℝ) / b) + eligibleTargetError e a (2 ^ j) := by
  rw [stratifiedDetectorStage, simulatePaddedPreparation_prob]
  have hm' := resetCount_paddedWord (N := paddingBlocks n b * b) (blockPaddedLength_bounds n hb).1 x
  have h := stratifiedPhysicalDetector_no hb
    (F.system (paddingBlocks n b) b (paddingBlocks_pos n b) hb
      (C * paddingBlocks n b) e a)
    (paddedWord (paddingBlocks n b * b) x) (by rw [hm']; exact hm) j hj
    (by rw [hm']; exact ht)
  simpa only [hm'] using h

/-- The input-sensitive expected stage cost includes bad masks and all detector error paths. -/
theorem stratifiedDetectorStage_cost (F : StratifiedDetectorFamily)
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b) (C e a : ℕ)
    (x : M2Word n) (hm : 0 < resetCount x)
    (j : ℕ) (hj : j < eligibleThresholdDepth (paddingBlocks n b))
    (ht : ((2 ^ j : ℕ) : ℝ) ≤ ((resetCount x : ℝ) / b) / 2) :
    (stratifiedDetectorStage F hn hb C e a).cost x ≤
      2 * (eligibleScheduleConstant F.coefficient b (paddingBlocks n b)
        (C * paddingBlocks n b) e a *
        (4 / ((resetCount x : ℝ) / b) + ((j : ℝ) + 1) * thresholdRatio ^ j +
          eligibleTargetError e a (2 ^ j)) / (1 - thresholdRatio) ^ 2) := by
  rw [stratifiedDetectorStage, simulatePaddedPreparation_cost]
  have hm' := resetCount_paddedWord (N := paddingBlocks n b * b) (blockPaddedLength_bounds n hb).1 x
  have h := stratifiedPhysicalDetector_cost (paddingBlocks_pos n b) hb F.coefficient_ge_one
    (F.system (paddingBlocks n b) b (paddingBlocks_pos n b) hb
      (C * paddingBlocks n b) e a)
    (paddedWord (paddingBlocks n b * b) x) (by rw [hm']; exact hm) j hj
    (by rw [hm']; exact ht)
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [hm'] using h

end MonoidProduct.M2
