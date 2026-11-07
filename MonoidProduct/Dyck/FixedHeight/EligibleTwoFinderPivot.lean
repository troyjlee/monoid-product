import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderDetector
import MonoidProduct.Dyck.FixedHeight.EligibleBaseFinderFirst

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Capped physical level-two hull finding at a public start

First authenticate a level-one hull at the public start, then search for its
true level-one successor beginning at START+1. Equal signs produce the level-two
hull; every other result is NONE. The physical oracle is never compressed.
-/
namespace MonoidProduct.FixedHeight.EligibleTwoFinder
open MonoidProduct.M2 CarrierBase
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
open MonoidProduct.ColoredInversion

/-- A certified equal-sign consecutive source pair names its enclosing target
hull. Other lift outcomes are not target witnesses at this start. -/
def targetHull {n : ℕ} : EligibleLiftOutput n → Option (SourceHull n)
  | .pair e f => some (e.1, f.2.1, e.2.2)
  | _ => none

/-- Concrete continuation after the first physical source hull is measured. -/
noncomputable def afterSource {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W t : ℕ) : EligibleLabel n → Preparation (Fin n) LazyLetter (Option (SourceHull n))
  | .pair i j b => (eventOneSuccessor J S hhi W t (i,j,b)).relabel targetHull
  | _ => Preparation.pure none

/-- Canonical comparison output of the same lower-height physical continuation. -/
noncomputable def afterSourceSpec {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W : ℕ) (x : M2Word n) : EligibleLabel n → Option (SourceHull n)
  | .pair i j b => targetHull (eventOneSuccessorSpec J S hhi W (i,j,b) x)
  | _ => none

/-- One actual capped E₂ pivot search using only unconditional lower-level
routines and exact endpoint queries. It requires no E₂ detector. -/
noncomputable def pivot {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W t : ℕ) (i : Fin n) : Preparation (Fin n) LazyLetter (Option (SourceHull n)) :=
  (cappedAfterPivot J S hhi W t i).bind (afterSource J S hhi W t)

/-- The canonical output is defined through the actual physical capped searches,
not through hidden event enumeration or compressed event ranks. -/
noncomputable def pivotSpec {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W : ℕ) (i : Fin n) (x : M2Word n) : Option (SourceHull n) :=
  afterSourceSpec J S hhi W x (cappedAfterPivotSpec J S hhi W i x)

/-- Public error of the two independently accurate lower-height searches. -/
noncomputable def pivotError (t : ℕ) : ℝ :=
  (1 / 6561 : ℝ) ^ (t + 1) + 6 * (1 / 4 : ℝ) ^ t

/-- All inputs, not just low-volume ones, attain their canonical capped pivot
output except for the explicit sum of the two physical-search errors. -/
theorem pivot_correct {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W t : ℕ) (i : Fin n) (x : M2Word n) :
    1 - pivotError t ≤ (pivot J S hhi W t i).prob x (pivotSpec J S hhi W i x) := by
  have hnext (o : EligibleLabel n) :
      1 - 6 * (1 / 4 : ℝ) ^ t ≤
        (afterSource J S hhi W t o).prob x (afterSourceSpec J S hhi W x o) := by
    cases o with
    | pair a b sign =>
        exact (eventOneSuccessor_correct J S hhi W t (a,b,sign) x).trans
          (relabel_prob_ge _ _ x _)
    | split a b =>
        simp only [afterSource, afterSourceSpec, Preparation.pure_prob, ite_true]
        have hn : 0 ≤ (1 / 4 : ℝ) ^ t := by positivity
        linarith
    | zero =>
        simp only [afterSource, afterSourceSpec, Preparation.pure_prob, ite_true]
        have hn : 0 ≤ (1 / 4 : ℝ) ^ t := by positivity
        linarith
    | fail =>
        simp only [afterSource, afterSourceSpec, Preparation.pure_prob, ite_true]
        have hn : 0 ≤ (1 / 4 : ℝ) ^ t := by positivity
        linarith
  have h := bind_correct_of_label (cappedAfterPivot J S hhi W t i) (afterSource J S hhi W t)
    x (cappedAfterPivotSpec J S hhi W i x) (pivotSpec J S hhi W i x)
    (by positivity) (cappedAfterPivot_correct J S hhi W t i x) (hnext _)
  simpa only [pivotError, sub_add_eq_sub_sub, pivot] using h

/-- Public all-path query cap of the concrete two-search pivot. -/
noncomputable def pivotCap (L W t : ℕ) : ℝ :=
  2 + ((t + 1 : ℕ) * 4718593 + 32 * cappedFinderLocalConstant 1 * ((t : ℝ) + 32)) *
    Real.sqrt (min L W : ℝ)

/-- A malformed, absent, or incorrectly measured source obeys the same cap as
a correct source; no successful-history or volume assumption enters the cost. -/
theorem pivot_cost {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W t : ℕ) (i : Fin n) (x : M2Word n) :
    (pivot J S hhi W t i).cost x ≤ pivotCap J.length W t := by
  have hcont (o : EligibleLabel n) : (afterSource J S hhi W t o).cost x ≤
      32 * cappedFinderLocalConstant 1 * ((t : ℝ) + 32) * Real.sqrt (min J.length W : ℝ) := by
    cases o with
    | pair a b sign => exact eventOneSuccessor_cost J S hhi W t (a,b,sign) x
    | split a b | zero | fail =>
        change (0 : ℝ) ≤ _
        have := cappedFinderLocalConstant_nonneg (C := 1) (by norm_num)
        positivity
  have h := bind_cost_le (cappedAfterPivot J S hhi W t i) (afterSource J S hhi W t) x
    (cappedAfterPivot_cost J S hhi W t i x) hcont
  apply h.trans
  unfold pivotCap
  exact le_of_eq (by push_cast; ring)

/-- The all-input physical pivot cap is nonnegative. -/
theorem pivotCap_nonneg (L W t : ℕ) : 0 ≤ pivotCap L W t := by
  have := cappedFinderLocalConstant_nonneg (C := 1) (by norm_num)
  unfold pivotCap
  positivity

end MonoidProduct.FixedHeight.EligibleTwoFinder
