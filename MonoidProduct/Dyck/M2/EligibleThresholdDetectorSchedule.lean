import MonoidProduct.Dyck.M2.EligiblePromiseDetectorAccuracy

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# An actual finite stopped descending threshold procedure

Each threshold is a native capped Boolean circuit. The procedure visits
larger exponents first, returning immediately on YES. It has an actual native
fixed-cap implementation and a retained-history preparation with the exact
smaller stopped expected cost.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- Interpret a detector YES as success and a NO as continuation. -/
def EligibleBooleanCircuit.trial {n : ℕ} (D : EligibleBooleanCircuit n) :
    OTrial (Fin n) LazyLetter Unit where
  W := D.workspace
  alg := QAlg.mapOut (fun b => if b then some () else none) D.algorithm
  q := D.queries

theorem EligibleBooleanCircuit.trial_none {n : ℕ} (D : EligibleBooleanCircuit n)
    (x : M2Word n) : D.trial.pr x none = D.preparation.prob x false := by
  rw [EligibleBooleanCircuit.preparation, Preparation.ofQAlg_prob]
  change (QAlg.mapOut _ D.algorithm).prob x D.queries none = _
  rw [QAlg.mapOut_prob, Fintype.sum_bool]
  simp

theorem EligibleBooleanCircuit.trial_some {n : ℕ} (D : EligibleBooleanCircuit n)
    (x : M2Word n) : D.trial.pr x (some ()) = D.preparation.prob x true := by
  rw [EligibleBooleanCircuit.preparation, Preparation.ofQAlg_prob]
  change (QAlg.mapOut _ D.algorithm).prob x D.queries (some ()) = _
  rw [QAlg.mapOut_prob, Fintype.sum_bool]
  simp

/-- Finite native tests, ordered by decreasing threshold exponent. -/
def eligibleThresholdTrials {n : ℕ} (D : ℕ → EligibleBooleanCircuit n) :
    ℕ → List (OTrial (Fin n) LazyLetter Unit)
  | 0 => []
  | N + 1 => (D N).trial :: eligibleThresholdTrials D N

/-- The actual finite native procedure, with a deterministic cap on all words. -/
noncomputable def eligibleThresholdCircuit {n : ℕ} (D : ℕ → EligibleBooleanCircuit n) (N : ℕ) :
    OTrial (Fin n) LazyLetter Unit := OTrial.firstOf (eligibleThresholdTrials D N)

/-- The same stopped outcome law, retaining full histories and expected loads. -/
def eligibleThresholdPreparation {n : ℕ} (D : ℕ → EligibleBooleanCircuit n) (N : ℕ) :
    Preparation (Fin n) LazyLetter (Option Unit) := Preparation.firstOf (eligibleThresholdTrials D N)

/-- The preparation and native circuit have exactly the same output probabilities. -/
theorem eligibleThresholdPreparation_prob {n : ℕ} (D : ℕ → EligibleBooleanCircuit n)
    (N : ℕ) (x : M2Word n) (o : Option Unit) :
    (eligibleThresholdPreparation D N).prob x o = (eligibleThresholdCircuit D N).pr x o :=
  Preparation.firstOf_prob _ _ _

/-- All execution branches obey the sum of the public individual query caps. -/
theorem eligibleThresholdCircuit_cap {n : ℕ} (D : ℕ → EligibleBooleanCircuit n) (N : ℕ) :
    (eligibleThresholdCircuit D N).q = ∑ h ∈ Finset.range N, (D h).queries := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change (D N).queries + (eligibleThresholdCircuit D N).q = _
    rw [ih, Finset.sum_range_succ]
    omega

/-- Exact stopped cost recurrence, with fresh independent circuits after each NO. -/
theorem eligibleThresholdPreparation_cost_succ {n : ℕ} (D : ℕ → EligibleBooleanCircuit n)
    (N : ℕ) (x : M2Word n) :
    (eligibleThresholdPreparation D (N + 1)).cost x = (D N).queries +
      (D N).preparation.prob x false * (eligibleThresholdPreparation D N).cost x := by
  change (D N).queries + (Preparation.ofTrial (D N).trial).prob x none * _ = _
  rw [Preparation.ofTrial_prob, EligibleBooleanCircuit.trial_none]
  rfl

/-- The complete NO probability factors along the finite descending schedule. -/
theorem eligibleThresholdPreparation_none_succ {n : ℕ} (D : ℕ → EligibleBooleanCircuit n)
    (N : ℕ) (x : M2Word n) :
    (eligibleThresholdPreparation D (N + 1)).prob x none =
      (D N).preparation.prob x false * (eligibleThresholdPreparation D N).prob x none := by
  rw [eligibleThresholdPreparation_prob, eligibleThresholdCircuit, eligibleThresholdTrials,
    OTrial.firstOf, OTrial.pr_orElse_none, EligibleBooleanCircuit.trial_none,
    eligibleThresholdPreparation_prob]
  rfl

/-- Missing every threshold forces a false negative at any one useful threshold. -/
theorem eligibleThresholdPreparation_none_le {n : ℕ} (D : ℕ → EligibleBooleanCircuit n)
    (N j : ℕ) (hj : j < N) (x : M2Word n) :
    (eligibleThresholdPreparation D N).prob x none ≤ (D j).preparation.prob x false := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [eligibleThresholdPreparation_none_succ]
    by_cases he : j = N
    · subst j
      exact mul_le_of_le_one_right (Preparation.prob_nonneg _ _ _)
        (Preparation.prob_le_one _ _ _)
    · have hjN : j < N := by omega
      exact (mul_le_of_le_one_left (Preparation.prob_nonneg _ _ _)
        (Preparation.prob_le_one _ _ _)).trans (ih hjN)

/-- Negative false positives obey a union bound over the actual finite circuits. -/
theorem eligibleThresholdPreparation_some_le {n : ℕ} (D : ℕ → EligibleBooleanCircuit n)
    (N : ℕ) (x : M2Word n) :
    (eligibleThresholdPreparation D N).prob x (some ()) ≤
      ∑ h ∈ Finset.range N, (D h).preparation.prob x true := by
  induction N with
  | zero => simp [eligibleThresholdPreparation, eligibleThresholdTrials, Preparation.firstOf,
      Preparation.never_prob]
  | succ N ih =>
    have h := OTrial.pr_orElse_some (D N).trial
      (eligibleThresholdCircuit D N) x ()
    rw [EligibleBooleanCircuit.trial_some, EligibleBooleanCircuit.trial_none,
      ← eligibleThresholdPreparation_prob] at h
    change (eligibleThresholdCircuit D (N + 1)).pr x (some ()) = _ at h
    rw [eligibleThresholdPreparation_prob, h, Finset.sum_range_succ]
    have hm := mul_le_of_le_one_left
      ((eligibleThresholdPreparation D N).prob_nonneg x (some ()))
      ((D N).preparation.prob_le_one x false)
    linarith

/-- Even off promise, the expected cost never exceeds the deterministic finite cap. -/
theorem eligibleThresholdPreparation_cost_cap {n : ℕ} (D : ℕ → EligibleBooleanCircuit n)
    (N : ℕ) (x : M2Word n) :
    (eligibleThresholdPreparation D N).cost x ≤
      ∑ h ∈ Finset.range N, ((D h).queries : ℝ) := by
  induction N with
  | zero => simp [eligibleThresholdPreparation, eligibleThresholdTrials, Preparation.firstOf,
      Preparation.never]
  | succ N ih =>
    rw [eligibleThresholdPreparation_cost_succ, Finset.sum_range_succ]
    have hm := mul_le_of_le_one_left
      ((eligibleThresholdPreparation D N).cost_nonneg x)
      ((D N).preparation.prob_le_one x false)
    linarith

/-- After the useful exponent `j`, all remaining cost is multiplied by that
threshold's actual false-negative probability. Larger thresholds need no promise. -/
theorem eligibleThresholdPreparation_cost_at {n : ℕ} (D : ℕ → EligibleBooleanCircuit n)
    (N j : ℕ) (hj : j < N) (x : M2Word n) :
    (eligibleThresholdPreparation D N).cost x ≤
      (∑ h ∈ Finset.Ico j N, ((D h).queries : ℝ)) +
      (D j).preparation.prob x false * (∑ h ∈ Finset.range j, ((D h).queries : ℝ)) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [eligibleThresholdPreparation_cost_succ]
    by_cases he : j = N
    · subst j
      simp only [Nat.Ico_succ_singleton, Finset.sum_singleton]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (eligibleThresholdPreparation_cost_cap D N x)
        ((D N).preparation.prob_nonneg x false))
    · have hjN : j < N := by omega
      rw [Finset.sum_Ico_succ_top hjN.le]
      have hm := mul_le_of_le_one_left
        ((eligibleThresholdPreparation D N).cost_nonneg x)
        ((D N).preparation.prob_le_one x false)
      linarith [ih hjN]

end MonoidProduct.M2
