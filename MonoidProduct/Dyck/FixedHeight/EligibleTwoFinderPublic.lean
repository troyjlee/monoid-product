import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderPublicSearch

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Complete canonical physical E₂ finder with an explicitly charged public logarithm

This intermediate construction is concrete and correct, but its detector cost
retains `log₂ |xs|`. The separate shrinking-window construction must remove
that factor before this can serve in the final root-complexity theorem.
-/
namespace MonoidProduct.FixedHeight.EligibleTwoFinder
open MonoidProduct.M2 CarrierBase
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped MonoidProduct.ColoredInversion
attribute [local instance] Classical.propDecidable

/-- Finish a selected original address by the actual two-source physical pivot. -/
noncomputable def finishAddress {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W t : ℕ) : Option (Fin n) → Preparation (Fin n) LazyLetter (Option (SourceHull n))
  | none => Preparation.pure none
  | some i => pivot J S hhi W t i

/-- Actual canonical finder on a public physical address list. Reversing the
public list changes first to last without changing the physical query oracle. -/
noncomputable def publicFinder (F : DetectorFamily) {n b : ℕ} (J : Window)
    (S : PublicMask) (hhi : J.hi ≤ n) (hD : CarrierDensity b J S) (W t : ℕ)
    (xs : List (Fin n)) : Preparation (Fin n) LazyLetter (Option (SourceHull n)) :=
  (publicSearch F J S hhi hD W t xs).bind (finishAddress J S hhi W t)

/-- Canonical first target in public-list order, with its original signed physical hull. -/
noncomputable def publicFinderSpec {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W : ℕ) (xs : List (Fin n)) (x : M2Word n) : Option (SourceHull n) :=
  match xs.find? (atStart J S x) with
  | none => none
  | some i => pivotSpec J S hhi W i x

/-- Explicit all-input cap of the actual canonical public-list finder. The
logarithmic detector factor is charged rather than hidden in a constant. -/
theorem publicFinder_cost (F : DetectorFamily) {n b : ℕ} (J : Window)
    (S : PublicMask) (hhi : J.hi ≤ n) (hD : CarrierDensity b J S) (W t : ℕ)
    (xs : List (Fin n)) (x : M2Word n) :
    (publicFinder F J S hhi hD W t xs).cost x ≤
      (Nat.log 2 xs.length + 2 : ℕ) * detectorCap F b (carrierSize J S) W t +
        pivotCap J.length W t := by
  apply bind_cost_le _ _ x (publicSearch_cost F J S hhi hD W t xs x)
  intro i
  cases i with
  | none => exact pivotCap_nonneg J.length W t
  | some i => exact pivot_cost J S hhi W t i x

/-- Actual canonical correctness on the one public U₂ promise, including the
NONE outcome. No query ever receives an input-dependent event rank. -/
theorem publicFinder_correct (F : DetectorFamily) {n b : ℕ} (J : Window)
    (S : PublicMask) (hhi : J.hi ≤ n) (hD : CarrierDensity b J S) (W t : ℕ)
    (xs : List (Fin n)) (x : M2Word n) (hV : liftVolume 2 J S x ≤ W) :
    1 - ((Nat.log 2 xs.length + 2 : ℕ) * (1 / 4 : ℝ)^t + pivotError t) ≤
      (publicFinder F J S hhi hD W t xs).prob x (publicFinderSpec J S hhi W xs x) := by
  have hnext : 1 - pivotError t ≤
      (finishAddress J S hhi W t (xs.find? (atStart J S x))).prob x
        (publicFinderSpec J S hhi W xs x) := by
    cases hf : xs.find? (atStart J S x) with
    | none =>
        simp only [finishAddress, publicFinderSpec, hf, Preparation.pure_prob, ite_true]
        have h : 0 ≤ pivotError t := by unfold pivotError; positivity
        linarith
    | some i => simpa only [finishAddress, publicFinderSpec, hf] using pivot_correct J S hhi W t i x
  have h := bind_correct_of_label (publicSearch F J S hhi hD W t xs)
    (finishAddress J S hhi W t) x (xs.find? (atStart J S x)) (publicFinderSpec J S hhi W xs x)
    (by unfold pivotError; positivity) (publicSearch_correct F J S hhi hD W t xs x hV) hnext
  simpa only [sub_add_eq_sub_sub, publicFinder] using h

/-- Every canonical nonempty result is a genuine eligible target and its start
is exactly the first satisfying address in the public list. -/
theorem publicFinderSpec_some {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W : ℕ) (xs : List (Fin n)) (x : M2Word n) (hV : liftVolume 2 J S x ≤ W)
    (h : SourceHull n) (hh : publicFinderSpec J S hhi W xs x = some h) :
    IsEvent (extendWord x) 2 h.event ∧ h.event.Within J ∧ h.event.start ∈ S.starts ∧
      ∃ i, xs.find? (atStart J S x) = some i ∧ h.event.start = i.val := by
  cases hf : xs.find? (atStart J S x) with
  | none => simp [publicFinderSpec, hf] at hh
  | some i =>
      simp only [publicFinderSpec, hf] at hh
      have hv := pivotSpec_some_valid J S hhi W i x hV h hh
      exact ⟨hv.1, hv.2.1, hv.2.2.1, i, rfl, hv.2.2.2⟩

/-- A selected satisfying public address cannot disappear in the canonical
lower-level completion on U₂≤W. -/
theorem publicFinderSpec_exists {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W : ℕ) (xs : List (Fin n)) (x : M2Word n) (hV : liftVolume 2 J S x ≤ W)
    (i : Fin n) (hi : xs.find? (atStart J S x) = some i) :
    ∃ h, publicFinderSpec J S hhi W xs x = some h := by
  have hp := List.find?_some hi
  obtain ⟨hiS, h, hh, hhJ, hhi'⟩ := of_decide_eq_true hp
  obtain ⟨z, hz, _⟩ := pivotSpec_complete J S hhi W i x hV h hh hhJ (hhi' ▸ hiS) hhi'
  exact ⟨z, by simpa only [publicFinderSpec, hi] using hz⟩

/-- Canonical NONE certifies absence at every address in the supplied public
list. This is an exact semantic statement, not an off-promise output guarantee. -/
theorem publicFinderSpec_none_iff {n : ℕ} (J : Window) (S : PublicMask) (hhi : J.hi ≤ n)
    (W : ℕ) (xs : List (Fin n)) (x : M2Word n) (hV : liftVolume 2 J S x ≤ W) :
    publicFinderSpec J S hhi W xs x = none ↔ xs.find? (atStart J S x) = none := by
  constructor
  · intro hnone
    cases hf : xs.find? (atStart J S x) with
    | none => rfl
    | some i =>
        obtain ⟨h, hh⟩ := publicFinderSpec_exists J S hhi W xs x hV i hf
        rw [hnone] at hh
        cases hh
  · intro hf
    simp only [publicFinderSpec, hf]

end MonoidProduct.FixedHeight.EligibleTwoFinder
