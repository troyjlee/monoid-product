import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderCandidates

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2000

/-! # Physical shrinking-window E₂ finder

Every nonbase step halves physical length and checks the two possible crossing
starts. The procedure never searches hidden event ranks and its definition
contains no public-list binary search.
-/
namespace MonoidProduct.FixedHeight.EligibleTwoFinder
open MonoidProduct.M2 CarrierBase
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
open MonoidProduct.ColoredInversion

/-- A bounded small-node scan of original eligible starts using actual E₂ pivots. -/
noncomputable def base {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W t : ℕ) : List (Fin n) → Preparation (Fin n) LazyLetter (Option (SourceHull n))
  | [] => Preparation.pure none
  | i :: xs => (pivot J S hhi W t i).bind fun o =>
      match o with
      | none => base J S hhi W t xs
      | some e => Preparation.pure (some e)

/-- Canonical small-node scan in the same original public address order. -/
noncomputable def baseSpec {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W : ℕ) (x : M2Word n) : List (Fin n) → Option (SourceHull n)
  | [] => none
  | i :: xs => (pivotSpec J S hhi W i x).or (baseSpec J S hhi W x xs)

/-- The complete base scan sums only the publicly bounded number of pivot errors. -/
theorem base_correct {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W t : ℕ) (xs : List (Fin n)) (x : M2Word n) :
    1 - xs.length * pivotError t ≤ (base J S hhi W t xs).prob x (baseSpec J S hhi W x xs) := by
  induction xs with
  | nil => simp [base, baseSpec, Preparation.pure_prob]
  | cons i xs ih =>
      let Q : Option (SourceHull n) → Preparation (Fin n) LazyLetter (Option (SourceHull n)) :=
        fun o => match o with
        | none => base J S hhi W t xs
        | some e => Preparation.pure (some e)
      have hQ : 1 - xs.length * pivotError t ≤
          (Q (pivotSpec J S hhi W i x)).prob x (baseSpec J S hhi W x (i :: xs)) := by
        cases hp : pivotSpec J S hhi W i x with
        | none => simpa only [Q, baseSpec, hp, Option.or] using ih
        | some e =>
            simp only [Q, baseSpec, hp, Option.or, Preparation.pure_prob, ite_true]
            have h : 0 ≤ xs.length * pivotError t := by unfold pivotError; positivity
            linarith
      have h := bind_correct_of_label (pivot J S hhi W t i) Q x
        (pivotSpec J S hhi W i x) _ (by unfold pivotError; positivity)
        (pivot_correct J S hhi W t i x) hQ
      change _ ≤ ((pivot J S hhi W t i).bind Q).prob x _
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-- Every input satisfies the base's public number-of-pivots query cap. -/
theorem base_cost {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W t : ℕ) (xs : List (Fin n)) (x : M2Word n) :
    (base J S hhi W t xs).cost x ≤ xs.length * pivotCap J.length W t := by
  induction xs with
  | nil => simp [base, Preparation.pure]
  | cons i xs ih =>
      have h := bind_cost_le (pivot J S hhi W t i)
        (fun o => match o with
        | none => base J S hhi W t xs
        | some e => Preparation.pure (some e)) x (pivot_cost J S hhi W t i x)
        (D := xs.length * pivotCap J.length W t) (by
          intro o
          cases o with
          | none => exact ih
          | some e =>
              change (0 : ℝ) ≤ _
              exact mul_nonneg (Nat.cast_nonneg _) (pivotCap_nonneg _ _ _))
      change _ ≤ _ at h
      change ((pivot J S hhi W t i).bind _).cost x ≤ _
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-- Actual physical E₂ finder: left decision, both crossing candidates, then right.
The public small-node base contains only O(1) eligible starts by carrier spacing. -/
noncomputable def physicalFinder (F : DetectorFamily) {n : ℕ} (b W : ℕ)
    (J : Window) (S : PublicMask) (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n)
    (hD : CarrierDensity b J S) (t : ℕ) :
    Preparation (Fin n) LazyLetter (Option (SourceHull n)) :=
  if hk : carrierSize J S = 0 then Preparation.pure none
  else if hn : J.length ≤ b then base J S hhi W t (cappedBaseList J S hhi)
  else
    let hL := firstHalf_within J hJ
    let hR := secondHalf_within J hJ
    let left := physicalFinder F b W J.firstHalf S (firstHalf_ordered J)
      (hL.2.trans hhi) (hD.restrict hL) (t + 1)
    let right := physicalFinder F b W J.secondHalf S (secondHalf_ordered J hJ)
      (hR.2.trans hhi) (hD.restrict hR) (t + 1)
    (detector F J.firstHalf S (hL.2.trans hhi) (hD.restrict hL) W t).bind fun yes =>
      if yes then left else (crossing J S hJ hhi hD W t).bind fun o =>
        match o with
        | none => right
        | some e => Preparation.pure (some e)
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.lower.1 hn).1
  · exact (finderHalf_bounds J hD.lower.1 hn).2.1

/-- Canonical physical comparison specification with the same public caps. -/
noncomputable def physicalFinderSpec {n : ℕ} (b W : ℕ)
    (J : Window) (S : PublicMask) (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n)
    (hD : CarrierDensity b J S) (x : M2Word n) : Option (SourceHull n) :=
  if hk : carrierSize J S = 0 then none
  else if hn : J.length ≤ b then baseSpec J S hhi W x (cappedBaseList J S hhi)
  else
    let hL := firstHalf_within J hJ
    let hR := secondHalf_within J hJ
    if eventPredicate 2 J.firstHalf S x then
      physicalFinderSpec b W J.firstHalf S (firstHalf_ordered J)
        (hL.2.trans hhi) (hD.restrict hL) x
    else (crossingSpec J S hJ hhi hD W x).or
      (physicalFinderSpec b W J.secondHalf S (secondHalf_ordered J hJ)
        (hR.2.trans hhi) (hD.restrict hR) x)
termination_by J.length
decreasing_by
  · exact (finderHalf_bounds J hD.lower.1 hn).1
  · exact (finderHalf_bounds J hD.lower.1 hn).2.1

/-- One pivot's error is bounded by seven times the depth-dependent geometric budget. -/
theorem pivotError_le (t : ℕ) : pivotError t ≤ 7 * (1 / 4 : ℝ) ^ t := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 6561)
    (by norm_num : (1 / 6561 : ℝ) ≤ 1 / 4) t
  unfold pivotError
  rw [pow_succ]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) t,
    pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6561) t]

/-- The two physical crossing candidate searches consume only a fixed local error. -/
theorem crossingError_le (t : ℕ) : crossingError t ≤ 51 * (1 / 4 : ℝ) ^ t := by
  have hp := pivotError_le t
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 6561)
    (by norm_num : (1 / 6561 : ℝ) ≤ 1 / 4) t
  unfold crossingError cappedFinderError
  rw [pow_succ]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) t,
    pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6561) t]

/-- The entire shrinking search's depth-summable error is independent of k and n. -/
noncomputable def physicalError (t : ℕ) : ℝ := 256 * (1 / 4 : ℝ) ^ t

end MonoidProduct.FixedHeight.EligibleTwoFinder
