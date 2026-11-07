import MonoidProduct.Dyck.M2.EligibleFinderWindows

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 1000

/-! # The concrete physical-halving eligible reset finder -/
namespace MonoidProduct.M2
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

/-- Empty eligible lists return no pivot without querying the source. -/
noncomputable def finderMaybeRightmost {n k : ℕ} (e : Fin k → Fin n) (t : ℕ) :
    Preparation (Fin n) LazyLetter (Option (Fin n)) :=
  if hk : 0 < k then finderRightmost hk e t else Preparation.pure none

/-- The optional maximum search has the same exponentially accurate specification,
including empty public lists. -/
theorem finderMaybeRightmost_correct {n k : ℕ} (e : Fin k → Fin n)
    (he : Function.Injective e) (t : ℕ) (x : M2Word n) :
    1 - (1 / 6561 : ℝ) ^ (t + 1) ≤
      (finderMaybeRightmost e t).prob x (canonicalRightmost e x) := by
  unfold finderMaybeRightmost
  split_ifs with hk
  · exact finderRightmost_correct hk e he t x
  · have hk0 : k = 0 := by omega
    have hf : firstActive (fun i => x (e (Fin.rev i))) = none :=
      (firstActive_none _).mpr (fun i => by have := i.isLt; omega)
    simp only [canonicalRightmost, hf, Option.map_none, pure_prob, ite_true]
    have hp : 0 ≤ (1 / 6561 : ℝ) ^ (t + 1) := by positivity
    linarith

/-- Every possible pivot remains authenticated after the empty-list wrapper. -/
theorem finderMaybeRightmost_verified {n k : ℕ} (e : Fin k → Fin n) (t : ℕ)
    (x : M2Word n) (i : Fin n) (hi : 0 < (finderMaybeRightmost e t).prob x (some i)) :
    i.val ∈ listMask e ∧ x i ≠ none := by
  unfold finderMaybeRightmost at hi
  split_ifs at hi with hk
  · exact finderRightmost_verified hk e t x i hi
  · simp [pure_prob] at hi

/-- The optional maximum's cap is uniform even on empty masks and erroneous paths. -/
theorem finderMaybeRightmost_cost {n k : ℕ} (e : Fin k → Fin n) (t : ℕ) (x : M2Word n) :
    (finderMaybeRightmost e t).cost x ≤ (t + 1 : ℕ) * (4718593 * Real.sqrt (k : ℝ)) := by
  unfold finderMaybeRightmost
  split_ifs with hk
  · exact finderRightmost_cost hk e t x
  · change (0 : ℝ) ≤ _
    positivity

/-- Public bounds for the left midpoint child, valid even on empty intervals. -/
theorem finder_left_within (n : ℕ) : (hostWindow n).firstHalf.Within (hostWindow n) :=
  ⟨le_rfl, (midpoint_host_bounds n).2.1⟩

/-- Public bounds for the right midpoint child. -/
theorem finder_right_within (n : ℕ) : (hostWindow n).secondHalf.Within (hostWindow n) :=
  ⟨Nat.zero_le _, le_rfl⟩

/-- The left child's translated mask satisfies the same density hypothesis. -/
theorem finder_left_density {n b : ℕ} {S : Finset ℕ}
    (hD : EligibleDensity b (hostWindow n) S) :
    EligibleDensity b (hostWindow (hostWindow n).firstHalf.length)
      (windowMask (hostWindow n).firstHalf S) :=
  (hD.restrict (finder_left_within n)).window_reindex (midpoint_host_bounds n).1

/-- The right child's translated mask satisfies the same density hypothesis. -/
theorem finder_right_density {n b : ℕ} {S : Finset ℕ}
    (hD : EligibleDensity b (hostWindow n) S) :
    EligibleDensity b (hostWindow (hostWindow n).secondHalf.length)
      (windowMask (hostWindow n).secondHalf S) :=
  (hD.restrict (finder_right_within n)).window_reindex (midpoint_host_bounds n).2.2.1

/-- Nonbase calls strictly shrink the physical interval on both choices. -/
theorem finder_children_smaller {n b : ℕ} (hb : 1 ≤ b) (hn : ¬n ≤ b) :
    (hostWindow n).firstHalf.length < n ∧ (hostWindow n).secondHalf.length < n := by
  have h := midpoint_children (hostWindow n) (by simpa [hostWindow, Window.length] using
    (show 1 < n by omega))
  simpa [hostWindow, Window.length] using And.intro h.2.2.1 h.2.2.2.1

/-- All public eligible coordinates of a finite host, in a deterministic increasing list. -/
noncomputable def finderBaseList (n : ℕ) (S : Finset ℕ) : List (Fin n) :=
  (List.finRange (windowMask (hostWindow n) S).card).map (finderList (hostWindow n) S le_rfl)

/-- The actual shrinking finder: internal-left detector, authenticated rightmost eligible
crossing check on NO, physical halving, and a bounded eligible-list base scan. -/
noncomputable def eligibleFinder (b W : ℕ) (n : ℕ) (S : Finset ℕ)
    (hD : EligibleDensity b (hostWindow n) S) (t : ℕ) :
    Preparation (Fin n) LazyLetter (EligibleLabel n) :=
  if hn : n ≤ b then finderBase t (finderBaseList n S)
  else
    let L := (hostWindow n).firstHalf
    let R := (hostWindow n).secondHalf
    let left := finderLift L (midpoint_host_bounds n).2.1
      (eligibleFinder b W L.length (windowMask L S) (finder_left_density hD) (t + 1))
    let right := finderLift R (midpoint_host_bounds n).2.2.2
      (eligibleFinder b W R.length (windowMask R S) (finder_right_density hD) (t + 1))
    (finderDetector L S (midpoint_host_bounds n).2.1
      (hD.restrict (finder_left_within n)) W t).bind fun yes =>
        if yes then left else
          (finderMaybeRightmost (finderList L S (midpoint_host_bounds n).2.1) t).bind fun pivot =>
            match pivot with
            | none => right
            | some i => (finderAfterPivot t i).bind fun p =>
                if p.isPair then Preparation.pure p else right
termination_by n
decreasing_by
  · exact (finder_children_smaller hD.1 hn).1
  · exact (finder_children_smaller hD.1 hn).2

/-- Exact classical comparison function for correctness only; the actual finder above
runs concrete finite circuits and verified physical successor searches. -/
noncomputable def eligibleFinderSpec (b : ℕ) (n : ℕ) (S : Finset ℕ)
    (hD : EligibleDensity b (hostWindow n) S) (x : M2Word n) : EligibleLabel n :=
  if hn : n ≤ b then canonicalLowLabel x (finderBaseList n S)
  else
    let L := (hostWindow n).firstHalf
    let R := (hostWindow n).secondHalf
    if eligiblePredicate L S x then
      (eligibleFinderSpec b L.length (windowMask L S) (finder_left_density hD)
        (physicalWindowWord (extendWord x) L)).map (windowEmb L (midpoint_host_bounds n).2.1)
    else
      let right := (eligibleFinderSpec b R.length (windowMask R S) (finder_right_density hD)
        (physicalWindowWord (extendWord x) R)).map (windowEmb R (midpoint_host_bounds n).2.2.2)
      match canonicalRightmost (finderList L S (midpoint_host_bounds n).2.1) x with
      | none => right
      | some i => if (canonicalEligibleLabel x i).isPair then canonicalEligibleLabel x i else right
termination_by n
decreasing_by
  · exact (finder_children_smaller hD.1 hn).1
  · exact (finder_children_smaller hD.1 hn).2

end MonoidProduct.M2
