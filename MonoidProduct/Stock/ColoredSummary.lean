import MonoidProduct.Stock.ColoredExtrema
import MonoidProduct.Infix.CappedQueryRestriction

/-!
# Honest red/blue summaries and certified incompatibility tests

The summary always consists of two authentic full records. A record of the wrong
color is treated as the absent-color sentinel. The two independent extrema
preparations give an exact summary with probability at least 7/8, and every YES
answer is a genuine red-below-blue certificate, regardless of chronology.
-/
namespace MonoidProduct.ColoredInversion

open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {I V : Type} [Fintype I] [DecidableEq I] [LinearOrder I] [Nonempty I]
  [Fintype V] [LinearOrder V]

/-- Two authentic candidate records, intended as minimum red and maximum blue. -/
abbrev SummaryData (I V : Type) := (I × CRecord V) × (I × CRecord V)

/-- The exact canonical red-minimum / blue-maximum full records. -/
noncomputable def exactSummary (x : I → CRecord V) : SummaryData I V :=
  (extremumRecord (fun _ => redMinimumScore) x,
    extremumRecord (fun _ => blueMaximumScore) x)

/-- The source's honest partial summary, constructed from two actual independent
quantum extrema preparations. -/
noncomputable def honestSummary : Preparation I (CRecord V) (SummaryData I V) :=
  (authenticMaximum (fun _ => redMinimumScore)).bind fun a =>
    (authenticMaximum (fun _ => blueMaximumScore)).relabel fun b => (a, b)

/-- The two independent summary components have the exact product law. -/
theorem honestSummary_prob (x : I → CRecord V) (a b : I × CRecord V) :
    honestSummary.prob x (a, b) =
      (authenticMaximum (fun _ => redMinimumScore)).prob x a *
      (authenticMaximum (fun _ => blueMaximumScore)).prob x b := by
  classical
  simp [honestSummary, bind_prob, relabel_prob, Prod.mk.injEq, Finset.mul_sum, ite_and]

/-- Both output records are authentic, on every error branch as well as successful ones. -/
theorem honestSummary_verified (x : I → CRecord V) (s : SummaryData I V)
    (hs : 0 < honestSummary.prob x s) : x s.1.1 = s.1.2 ∧ x s.2.1 = s.2.2 := by
  rw [honestSummary_prob] at hs
  have hnonneg₁ := (authenticMaximum (fun _ => redMinimumScore)).prob_nonneg x s.1
  have hnonneg₂ := (authenticMaximum (fun _ => blueMaximumScore)).prob_nonneg x s.2
  have h₁ : 0 < (authenticMaximum (fun _ => redMinimumScore)).prob x s.1 := by nlinarith
  have h₂ : 0 < (authenticMaximum (fun _ => blueMaximumScore)).prob x s.2 := by nlinarith
  exact ⟨authenticMaximum_verified _ x s.1 h₁, authenticMaximum_verified _ x s.2 h₂⟩

/-- The exact summary is obtained with probability at least 7/8. -/
theorem honestSummary_correct (x : I → CRecord V) :
    (7 / 8 : ℝ) ≤ honestSummary.prob x (exactSummary x) := by
  rw [exactSummary, honestSummary_prob]
  have h₁ := authenticMaximum_correct (fun (_ : I) => redMinimumScore (V := V)) x
  have h₂ := authenticMaximum_correct (fun (_ : I) => blueMaximumScore (V := V)) x
  have hn := (authenticMaximum (fun (_ : I) => redMinimumScore (V := V))).prob_nonneg x
    (extremumRecord (fun _ => redMinimumScore) x)
  nlinarith

/-- Honest summaries retain a uniform square-root physical-query cost. -/
theorem honestSummary_cost (x : I → CRecord V) :
    honestSummary.cost x ≤ 2 * (49 * uniformExtractionConstant + 1) * Real.sqrt (Fintype.card I) := by
  classical
  rw [honestSummary, bind_cost]
  have h₁ := authenticMaximum_cost (fun (_ : I) => redMinimumScore (V := V)) x
  have h₂ := authenticMaximum_cost (fun (_ : I) => blueMaximumScore (V := V)) x
  change _ + (∑ o, (authenticMaximum (fun _ => redMinimumScore)).prob x o *
    (authenticMaximum (fun _ => blueMaximumScore)).cost x) ≤ _
  rw [← Finset.sum_mul, sum_prob, one_mul]
  linarith

/-- A chronological order is not needed to certify incompatibility. -/
def IncompatibleRecords (x : I → CRecord V) : Prop :=
  ∃ i j a b, x i = .red a ∧ x j = .blue b ∧ a < b

/-- YES is emitted only for an authentic red-below-blue pair. -/
def summaryIncompatible (s : SummaryData I V) : Bool :=
  match s.1.2, s.2.2 with
  | .red a, .blue b => decide (a < b)
  | _, _ => false

/-- A checked incompatible summary certifies actual incompatible records. -/
theorem summaryIncompatible_sound (x : I → CRecord V) (s : SummaryData I V)
    (ha : x s.1.1 = s.1.2) (hb : x s.2.1 = s.2.2)
    (hs : summaryIncompatible s = true) : IncompatibleRecords x := by
  rcases s with ⟨⟨i, u⟩, ⟨j, v⟩⟩
  cases u with
  | idle => simp [summaryIncompatible] at hs
  | blue a => simp [summaryIncompatible] at hs
  | red a =>
    cases v with
    | idle => simp [summaryIncompatible] at hs
    | red b => simp [summaryIncompatible] at hs
    | blue b => exact ⟨i, j, a, b, ha, hb, of_decide_eq_true hs⟩

/-- If a red record exists, the exact red candidate is a red of no greater value. -/
theorem exact_red_le (x : I → CRecord V) {i : I} {a : V} (ha : x i = .red a) :
    ∃ k b, extremumRecord (fun _ => redMinimumScore) x = (k, .red b) ∧ b ≤ a := by
  have h := extremumRecord_maximal (fun (_ : I) => redMinimumScore (V := V)) x i
  rw [ha] at h
  obtain ⟨k, s, he⟩ := Prod.exists.mp (show ∃ p : I × CRecord V,
      extremumRecord (fun _ => redMinimumScore) x = p from ⟨_, rfl⟩)
  rw [he] at h
  cases s with
  | idle => change (⊤ : WithTop V) ≤ (a : WithTop V) at h; simp at h
  | blue b => change (⊤ : WithTop V) ≤ (a : WithTop V) at h; simp at h
  | red b =>
      change (b : WithTop V) ≤ (a : WithTop V) at h
      exact ⟨k, b, he, WithTop.coe_le_coe.mp h⟩

/-- If a blue record exists, the exact blue candidate is a blue of no smaller value. -/
theorem le_exact_blue (x : I → CRecord V) {i : I} {a : V} (ha : x i = .blue a) :
    ∃ k b, extremumRecord (fun _ => blueMaximumScore) x = (k, .blue b) ∧ a ≤ b := by
  have h := extremumRecord_maximal (fun (_ : I) => blueMaximumScore (V := V)) x i
  rw [ha] at h
  obtain ⟨k, s, he⟩ := Prod.exists.mp (show ∃ p : I × CRecord V,
      extremumRecord (fun _ => blueMaximumScore) x = p from ⟨_, rfl⟩)
  rw [he] at h
  cases s with
  | idle => change (a : WithBot V) ≤ ⊥ at h; simp at h
  | red b => change (a : WithBot V) ≤ ⊥ at h; simp at h
  | blue b =>
      change (a : WithBot V) ≤ (b : WithBot V) at h
      exact ⟨k, b, he, WithBot.coe_le_coe.mp h⟩

/-- The exact summary detects every incompatible set of records. -/
theorem exactSummary_incompatible (x : I → CRecord V) (hx : IncompatibleRecords x) :
    summaryIncompatible (exactSummary x) = true := by
  obtain ⟨i, j, a, b, ha, hb, hab⟩ := hx
  obtain ⟨k, a', hk, hka⟩ := exact_red_le x ha
  obtain ⟨m, b', hm, hbm⟩ := le_exact_blue x hb
  simp only [exactSummary, hk, hm, summaryIncompatible, decide_eq_true_eq]
  exact hka.trans_lt (hab.trans_le hbm)

/-- A one-sided, physically certified incompatibility test. -/
noncomputable def incompatibilityTest : Preparation I (CRecord V) Bool :=
  honestSummary.relabel summaryIncompatible

/-- A compatible set can never produce a positive incompatibility certificate. -/
theorem incompatibilityTest_oneSided (x : I → CRecord V) (hx : ¬ IncompatibleRecords x) :
    incompatibilityTest.prob x true = 0 := by
  classical
  rw [incompatibilityTest, relabel_prob]
  apply Finset.sum_eq_zero
  intro s _
  split_ifs with hs
  · by_contra hne
    have hp : 0 < honestSummary.prob x s :=
      lt_of_le_of_ne (honestSummary.prob_nonneg x s) (Ne.symm hne)
    have hv := honestSummary_verified x s hp
    exact hx (summaryIncompatible_sound x s hv.1 hv.2 hs)
  · rfl

/-- An incompatible set is certified with probability at least 7/8. -/
theorem incompatibilityTest_correct (x : I → CRecord V) (hx : IncompatibleRecords x) :
    (7 / 8 : ℝ) ≤ incompatibilityTest.prob x true := by
  classical
  rw [incompatibilityTest, relabel_prob]
  apply (honestSummary_correct x).trans
  have hs := exactSummary_incompatible x hx
  have hp := Finset.single_le_sum (s := Finset.univ) (a := exactSummary x)
    (f := fun s : SummaryData I V =>
      if summaryIncompatible s = true then honestSummary.prob x s else 0)
    (fun s _ => by split_ifs; exact honestSummary.prob_nonneg x s; rfl)
    (Finset.mem_univ _)
  simpa only [if_pos hs] using hp

/-- The certified test costs an absolute constant times the square root of its size. -/
theorem incompatibilityTest_cost (x : I → CRecord V) :
    incompatibilityTest.cost x ≤ 2 * (49 * uniformExtractionConstant + 1) * Real.sqrt (Fintype.card I) :=
  honestSummary_cost x

end MonoidProduct.ColoredInversion
