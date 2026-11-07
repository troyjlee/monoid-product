import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderCrossing
import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderPublic
import MonoidProduct.Dyck.FixedHeight.EligibleOneRightmostFinderCorrect
import MonoidProduct.Dyck.FixedHeight.EligibleOneRightmostFinderCost

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual two-candidate crossing search for level two

One physical rightmost complete first-event search and one rightmost eligible
active-letter search supply the only possible crossing starts. Each candidate
is then checked by the actual capped lower-height pivot routine.
-/
namespace MonoidProduct.FixedHeight.EligibleTwoFinder
open MonoidProduct.M2 CarrierBase
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
open MonoidProduct.ColoredInversion

/-- Retain the physical start only from a measured signed first-event pair. -/
def labelStart {n : ℕ} : EligibleLabel n → Option (Fin n)
  | .pair i _ _ => some i
  | _ => none

/-- Select the earliest present physical target; absence is never interpreted as END. -/
def leastHull {n : ℕ} : Option (SourceHull n) → Option (SourceHull n) → Option (SourceHull n)
  | none, b => b
  | a, none => a
  | some a, some b => if a.1.val ≤ b.1.val then some a else some b

/-- Canonical optional-pivot continuation, including public absence. -/
noncomputable def finishAddressSpec {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (x : M2Word n) : Option (Fin n) → Option (SourceHull n)
  | none => none
  | some i => pivotSpec J S hhi W i x

/-- An absent candidate costs no queries; a present one has the same all-input pivot cap. -/
theorem finishAddress_cost {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W t : ℕ) (i : Option (Fin n)) (x : M2Word n) :
    (finishAddress J S hhi W t i).cost x ≤ pivotCap J.length W t := by
  cases i with
  | none => exact pivotCap_nonneg J.length W t
  | some i => exact pivot_cost J S hhi W t i x

/-- Optional pivots have the uniform canonical error bound, including absence. -/
theorem finishAddress_correct {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W t : ℕ) (i : Option (Fin n)) (x : M2Word n) :
    1 - pivotError t ≤ (finishAddress J S hhi W t i).prob x
      (finishAddressSpec J S hhi W x i) := by
  cases i with
  | none =>
      simp only [finishAddress, finishAddressSpec, Preparation.pure_prob, ite_true]
      have h : 0 ≤ pivotError t := by unfold pivotError; positivity
      linarith
  | some i => exact pivot_correct J S hhi W t i x

/-- Both candidate pivots are measured freshly and their earlier target is retained. -/
noncomputable def checkCandidates {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) (a b : Option (Fin n)) :
    Preparation (Fin n) LazyLetter (Option (SourceHull n)) :=
  (finishAddress J S hhi W t a).bind fun u =>
    (finishAddress J S hhi W t b).relabel (leastHull u)

/-- Public cap for the two actual candidate checks, valid on every input. -/
theorem checkCandidates_cost {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) (a b : Option (Fin n)) (x : M2Word n) :
    (checkCandidates J S hhi W t a b).cost x ≤ 2 * pivotCap J.length W t := by
  have h := bind_cost_le (finishAddress J S hhi W t a)
    (fun u => (finishAddress J S hhi W t b).relabel (leastHull u)) x
    (finishAddress_cost J S hhi W t a x)
    (fun _ => finishAddress_cost J S hhi W t b x)
  exact h.trans (le_of_eq (by ring))

/-- Summing the two pivot errors proves equality with the capped physical specification. -/
theorem checkCandidates_correct {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) (a b : Option (Fin n)) (x : M2Word n) :
    1 - 2 * pivotError t ≤ (checkCandidates J S hhi W t a b).prob x
      (leastHull (finishAddressSpec J S hhi W x a) (finishAddressSpec J S hhi W x b)) := by
  have h := bind_correct_of_label (finishAddress J S hhi W t a)
    (fun u => (finishAddress J S hhi W t b).relabel (leastHull u)) x
    (finishAddressSpec J S hhi W x a) _
    (by unfold pivotError; positivity)
    (finishAddress_correct J S hhi W t a x)
    ((finishAddress_correct J S hhi W t b x).trans (relabel_prob_ge _ _ x _))
  change _ ≤ ((finishAddress J S hhi W t a).bind _).prob x _
  linarith

/-- The single U₂ allowance also bounds the closed first-event finder volume. -/
theorem closedVolume_le_liftVolume_two {n : ℕ} (J : Window) (S : PublicMask)
    (x : M2Word n) : localClosedVolume x J S ≤ liftVolume 2 J S x := by
  change closedVolume (extendWord x) J S.starts ≤ lowerEventVolume (extendWord x) J S.starts 2
  rw [← eventVolume_zero]
  simp only [lowerEventVolume, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  omega

/-- Exact canonical output of the two physical crossing searches. -/
noncomputable def crossingSpec {n b : ℕ} (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : CarrierDensity b J S)
    (W : ℕ) (x : M2Word n) : Option (SourceHull n) :=
  let hL := firstHalf_within J hJ
  leastHull
    (finishAddressSpec J S hhi W x (labelStart (rightmostFinderSpec b W J.firstHalf S
      (firstHalf_ordered J) (hL.2.trans hhi) (hD.lower.restrict hL) x)))
    (finishAddressSpec J S hhi W x
      (canonicalRightmost (finderList J.firstHalf S.starts (hL.2.trans hhi)) x))

/-- Actual bounded two-candidate crossing procedure, keeping the original physical oracle. -/
noncomputable def crossing {n b : ℕ} (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : CarrierDensity b J S)
    (W t : ℕ) : Preparation (Fin n) LazyLetter (Option (SourceHull n)) :=
  let hL := firstHalf_within J hJ
  (rightmostFinder b W J.firstHalf S (firstHalf_ordered J)
    (hL.2.trans hhi) (hD.lower.restrict hL) t).bind fun e =>
      (finderMaybeRightmost (finderList J.firstHalf S.starts (hL.2.trans hhi)) t).bind fun a =>
        checkCandidates J S hhi W t (labelStart e) a

/-- A concrete summable local error, independent of the number of eligible addresses. -/
noncomputable def crossingError (t : ℕ) : ℝ :=
  cappedFinderError 16 t + (1 / 6561 : ℝ) ^ (t + 1) + 2 * pivotError t

/-- The actual crossing stage attains its canonical output on the one host volume event. -/
theorem crossing_correct {n b : ℕ} (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : CarrierDensity b J S)
    (W t : ℕ) (x : M2Word n) (hV : liftVolume 2 J S x ≤ W) :
    1 - crossingError t ≤ (crossing J S hJ hhi hD W t).prob x
      (crossingSpec J S hJ hhi hD W x) := by
  let L := J.firstHalf
  have hL := firstHalf_within J hJ
  let e := finderList L S.starts (hL.2.trans hhi)
  let r := rightmostFinderSpec b W L S (firstHalf_ordered J)
    (hL.2.trans hhi) (hD.lower.restrict hL) x
  let Q := fun p : EligibleLabel n =>
    (finderMaybeRightmost e t).bind fun a => checkCandidates J S hhi W t (labelStart p) a
  have hQ : 1 - ((1 / 6561 : ℝ) ^ (t + 1) + 2 * pivotError t) ≤
      (Q r).prob x (crossingSpec J S hJ hhi hD W x) := by
    have h := bind_correct_of_label (finderMaybeRightmost e t)
      (fun a => checkCandidates J S hhi W t (labelStart r) a) x
      (canonicalRightmost e x) _ (by unfold pivotError; positivity)
      (finderMaybeRightmost_correct e (finderList_strictMono L S.starts _).injective t x)
      (checkCandidates_correct J S hhi W t (labelStart r) (canonicalRightmost e x) x)
    simpa only [sub_add_eq_sub_sub, Q, crossingSpec, r, e, L] using h
  have hvL := (localClosedVolume_restrict hL x).trans
    ((closedVolume_le_liftVolume_two J S x).trans hV)
  have h := bind_correct_of_label
    (rightmostFinder b W L S (firstHalf_ordered J) (hL.2.trans hhi)
      (hD.lower.restrict hL) t) Q x r _
    (by unfold pivotError; positivity)
    (rightmostFinder_correct b W L S (firstHalf_ordered J) (hL.2.trans hhi)
      (hD.lower.restrict hL) 16 (hD.finderUpper.restrict hL) t x hvL) hQ
  simpa only [crossingError, sub_add_eq_sub_sub, crossing] using h

end MonoidProduct.FixedHeight.EligibleTwoFinder
