import MonoidProduct.Dyck.FixedHeight.EligibleBaseFinderGeometry

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 1500

/-! # Actual capped carrier finder on arbitrary physical subwindows -/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2 MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.ColoredInversion

/-- A bounded scan of public pivots. Every successor uses the same public
node/span cap; only authenticated equal-sign pairs stop the scan. -/
noncomputable def cappedBase {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) : List (Fin n) →
    Preparation (Fin n) LazyLetter (EligibleLabel n)
  | [] => Preparation.pure .zero
  | i :: xs => (cappedAfterPivot J S hhi W t i).bind fun o =>
      if o.isPair then Preparation.pure o else cappedBase J S hhi W t xs

/-- The canonical bounded scan, used only to specify its measured output. -/
noncomputable def cappedBaseSpec {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (x : M2Word n) : List (Fin n) → EligibleLabel n
  | [] => .zero
  | i :: xs => if (cappedAfterPivotSpec J S hhi W i x).isPair then
      cappedAfterPivotSpec J S hhi W i x else cappedBaseSpec J S hhi W x xs

/-- One search error per public pivot suffices for the entire base scan. -/
theorem cappedBase_correct {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) (xs : List (Fin n)) (x : M2Word n) :
    1 - xs.length * (1 / 6561 : ℝ) ^ (t + 1) ≤
      (cappedBase J S hhi W t xs).prob x (cappedBaseSpec J S hhi W x xs) := by
  induction xs with
  | nil => simp [cappedBase, cappedBaseSpec, pure_prob]
  | cons i xs ih =>
      let o := cappedAfterPivotSpec J S hhi W i x
      let Q : EligibleLabel n → Preparation (Fin n) LazyLetter (EligibleLabel n) :=
        fun a => if a.isPair then Preparation.pure a else cappedBase J S hhi W t xs
      have hQ : 1 - xs.length * (1 / 6561 : ℝ) ^ (t + 1) ≤
          (Q o).prob x (cappedBaseSpec J S hhi W x (i :: xs)) := by
        by_cases ho : o.isPair = true
        · simp only [Q, cappedBaseSpec, show (cappedAfterPivotSpec J S hhi W i x).isPair = true from ho,
            ho, ite_true, pure_prob, o, ite_eq_left rfl]
          have hn : 0 ≤ (xs.length : ℝ) * (1 / 6561 : ℝ) ^ (t + 1) := by positivity
          linarith
        · have hf : o.isPair = false := Bool.eq_false_of_not_eq_true ho
          simpa [Q, cappedBaseSpec,
            show (cappedAfterPivotSpec J S hhi W i x).isPair = false from hf, hf] using ih
      have h := bind_correct_of_label (cappedAfterPivot J S hhi W t i) Q x o
        (cappedBaseSpec J S hhi W x (i :: xs)) (by positivity : 0 ≤
          (xs.length : ℝ) * (1 / 6561 : ℝ) ^ (t + 1))
        (cappedAfterPivot_correct J S hhi W t i x) hQ
      change _ ≤ ((cappedAfterPivot J S hhi W t i).bind Q).prob x _
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-- The base scan has an all-input cap, with no volume or correctness premise. -/
theorem cappedBase_cost {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) (xs : List (Fin n)) (x : M2Word n) :
    (cappedBase J S hhi W t xs).cost x ≤
      xs.length * (2 + (t + 1 : ℕ) * (4718593 * Real.sqrt ((min J.length W : ℕ) : ℝ))) := by
  induction xs with
  | nil => simp [cappedBase, Preparation.pure]
  | cons i xs ih =>
      have hc := cappedAfterPivot_cost J S hhi W t i x
      have h := bind_cost_le (cappedAfterPivot J S hhi W t i)
        (fun o => if o.isPair then Preparation.pure o else cappedBase J S hhi W t xs) x hc
        (D := xs.length * (2 + (t + 1 : ℕ) *
          (4718593 * Real.sqrt ((min J.length W : ℕ) : ℝ)))) (by
            intro o
            split_ifs
            · change (0 : ℝ) ≤ _; positivity
            · exact ih)
      simp only [Nat.cast_add, Nat.cast_one] at h
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      change ((cappedAfterPivot J S hhi W t i).bind _).cost x ≤ _
      linarith

/-- The public increasing eligible list in a physical node. -/
noncomputable def cappedBaseList {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) :
    List (Fin n) :=
  (List.finRange (windowMask J S.starts).card).map (finderList J S.starts hhi)

/-- Public base-list size is at most the carrier count, even after eligibility deletion. -/
theorem cappedBaseList_length {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n) (hJ : J.lo ≤ J.hi) :
    (cappedBaseList J S hhi).length ≤ carrierSize J S := by
  simp only [cappedBaseList, List.length_map, List.length_finRange]
  rw [windowMask_card J S.starts hJ]
  exact startsSize_le J S

/-- Physical left child is a well-formed window. -/
theorem firstHalf_ordered (J : Window) : J.firstHalf.lo ≤ J.firstHalf.hi := by
  dsimp [Window.firstHalf, Window.midpoint]
  omega

/-- Physical right child is well formed when the parent is. -/
theorem secondHalf_ordered (J : Window) (hJ : J.lo ≤ J.hi) :
    J.secondHalf.lo ≤ J.secondHalf.hi := (firstHalf_within J hJ).2

/-- Actual finite retained-history finder. A public empty carrier returns NONE;
otherwise every branch is a strict physical half and every crossing search is capped. -/
noncomputable def cappedFinder {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S) (t : ℕ) :
    Preparation (Fin n) LazyLetter (EligibleLabel n) :=
  if hk : carrierSize J S = 0 then Preparation.pure .zero
  else if hn : J.length ≤ b then cappedBase J S hhi W t (cappedBaseList J S hhi)
  else
    let L := J.firstHalf
    let R := J.secondHalf
    let hL := firstHalf_within J hJ
    let hR := secondHalf_within J hJ
    let left := cappedFinder b W L S (firstHalf_ordered J) (hL.2.trans hhi)
      (hD.restrict hL) (t + 1)
    let right := cappedFinder b W R S (secondHalf_ordered J hJ) (hR.2.trans hhi)
      (hD.restrict hR) (t + 1)
    (finderDetector L S (hL.2.trans hhi) (hD.restrict hL) W t).bind fun yes =>
      if yes then left else
        (finderMaybeRightmost (finderList L S.starts (hL.2.trans hhi)) t).bind fun pivot =>
          match pivot with
          | none => right
          | some i => (cappedAfterPivot J S hhi W t i).bind fun p =>
              if p.isPair then Preparation.pure p else right
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.1 hn).1
  · exact (finderHalf_bounds J hD.1 hn).2.1

/-- Canonical comparison procedure. It never confuses a capped suffix NONE with END. -/
noncomputable def cappedFinderSpec {n : ℕ} (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : EligibleDensity b J S)
    (x : M2Word n) : EligibleLabel n :=
  if hk : carrierSize J S = 0 then .zero
  else if hn : J.length ≤ b then cappedBaseSpec J S hhi W x (cappedBaseList J S hhi)
  else
    let L := J.firstHalf
    let R := J.secondHalf
    let hL := firstHalf_within J hJ
    let hR := secondHalf_within J hJ
    if eligiblePredicate L S x then
      cappedFinderSpec b W L S (firstHalf_ordered J) (hL.2.trans hhi) (hD.restrict hL) x
    else
      let right := cappedFinderSpec b W R S (secondHalf_ordered J hJ)
        (hR.2.trans hhi) (hD.restrict hR) x
      match canonicalRightmost (finderList L S.starts (hL.2.trans hhi)) x with
      | none => right
      | some i => if (cappedAfterPivotSpec J S hhi W i x).isPair then
          cappedAfterPivotSpec J S hhi W i x else right
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.1 hn).1
  · exact (finderHalf_bounds J hD.1 hn).2.1

end MonoidProduct.FixedHeight.CarrierBase
