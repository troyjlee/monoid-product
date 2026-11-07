import MonoidProduct.Dyck.M2.StratifiedDetectorStage
import MonoidProduct.Dyck.M2.FirstNoPreparation

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # The actual finitely capped dyadic scale estimator -/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- Run fresh-mask detectors at scales `1,2,...,2^(t-1)` and retain the first
NO index. The label `t` means that the finite schedule was exhausted. -/
noncomputable def stratifiedScalePreparation (F : StratifiedDetectorFamily)
    {n : ℕ} (hn : 0 < n) (C e a t : ℕ) : Preparation (Fin n) LazyLetter (Fin (t + 1)) :=
  firstNoPreparation t (fun i => stratifiedDetectorStage F hn (Nat.two_pow_pos i.val) C e a)

/-- The actual finite scale estimator has the sum of its public stage caps as a uniform bound. -/
theorem stratifiedScalePreparation_cost_cap (F : StratifiedDetectorFamily)
    {n : ℕ} (hn : 0 < n) (C e a t : ℕ) (x : M2Word n) :
    (stratifiedScalePreparation F hn C e a t).cost x ≤
      ∑ i : Fin t, 2 * (eligibleScheduleConstant F.coefficient (2 ^ i.val)
        (paddingBlocks n (2 ^ i.val)) (C * paddingBlocks n (2 ^ i.val)) e a /
        (1 - thresholdRatio) ^ 2) := by
  apply (firstNoPreparation_cost_le t _ x).trans
  apply Finset.sum_le_sum
  intro i _
  exact stratifiedDetectorStage_cost_cap F hn (Nat.two_pow_pos i.val) C e a x

/-- A particular early stopping scale is charged only its own fresh detector's NO tail. -/
theorem stratifiedScalePreparation_stop_le (F : StratifiedDetectorFamily)
    {n : ℕ} (hn : 0 < n) (C e a t : ℕ) (x : M2Word n) (hm : 0 < resetCount x)
    (i : Fin t) (j : ℕ) (hj : j < eligibleThresholdDepth (paddingBlocks n (2 ^ i.val)))
    (ht : ((2 ^ j : ℕ) : ℝ) ≤ ((resetCount x : ℝ) / (2 ^ i.val : ℕ)) / 2) :
    (stratifiedScalePreparation F hn C e a t).prob x i.castSucc ≤
      4 / ((resetCount x : ℝ) / (2 ^ i.val : ℕ)) + eligibleTargetError e a (2 ^ j) :=
  (firstNoPreparation_stop_le t _ x i).trans
    (stratifiedDetectorStage_no F hn (Nat.two_pow_pos i.val) C e a x hm j hj ht)

/-- Every early-stop union bound applies to the actual dyadic estimator, including
all mistakes in preceding calls. -/
theorem stratifiedScalePreparation_early_le (F : StratifiedDetectorFamily)
    {n : ℕ} (hn : 0 < n) (C e a t r : ℕ) (hr : r ≤ t) (x : M2Word n) :
    prepEventMass (stratifiedScalePreparation F hn C e a t) x (fun i => i.val < r) ≤
      ∑ i : Fin t, if i.val < r then
        (stratifiedDetectorStage F hn (Nat.two_pow_pos i.val) C e a).prob x none else 0 :=
  firstNoPreparation_early_le t r hr _ x

/-- Once all tested densities are small, repeated fresh masks force geometric stopping.
This formulation permits any public starting dyadic exponent. -/
theorem stratifiedScale_tail_exhausted (F : StratifiedDetectorFamily)
    {n : ℕ} (hn : 0 < n) {C e a : ℕ} (hC : 0 < C) (ha : 0 < a)
    (s t : ℕ) (x : M2Word n) {q : ℝ} (hq : 0 ≤ q)
    (hd : ∀ i : Fin t,
      (resetCount x : ℝ) / (2 ^ (s + i.val) : ℕ) + 1 / (C : ℝ) +
        2 * (1 / 2 : ℝ) ^ e ≤ q) :
    (firstNoPreparation t (fun i => stratifiedDetectorStage F hn
      (Nat.two_pow_pos (s + i.val)) C e a)).prob x (Fin.last t) ≤ q ^ t := by
  apply firstNoPreparation_exhausted_le t _ x hq
  intro i
  exact (stratifiedDetectorStage_yes F hn (Nat.two_pow_pos (s + i.val)) hC ha x).trans (hd i)

end MonoidProduct.M2
