import MonoidProduct.Dyck.M2.EligibleWindowLabels
import MonoidProduct.Dyck.M2.ResetWitnessCrossing

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact crossing logic and authenticated-pivot geometry of the shrinking finder -/
namespace MonoidProduct.M2

/-- Public physical midpoint of a half-open interval. -/
def Window.midpoint (J : Window) : ℕ := J.lo + J.length / 2

/-- The left half includes every coordinate strictly before the midpoint. -/
def Window.firstHalf (J : Window) : Window := ⟨J.lo, J.midpoint⟩

/-- The right half begins at the physical midpoint. -/
def Window.secondHalf (J : Window) : Window := ⟨J.midpoint, J.hi⟩

/-- Both midpoint children stay in the parent and are strictly shorter when its length exceeds one. -/
theorem midpoint_children (J : Window) (hJ : 1 < J.length) :
    J.firstHalf.Within J ∧ J.secondHalf.Within J ∧
      J.firstHalf.length < J.length ∧ J.secondHalf.length < J.length ∧
      J.firstHalf.length ≤ (J.length + 1) / 2 ∧
      J.secondHalf.length ≤ (J.length + 1) / 2 := by
  dsimp [Window.Within, Window.firstHalf, Window.secondHalf, Window.midpoint, Window.length] at *
  omega

/-- A crossing reset has its eligible start on the left and physical successor on the right. -/
def EligibleCrossing (x : ℕ → LazyLetter) (J : Window) (S : Finset ℕ) (i j : ℕ) : Prop :=
  i ∈ eligible J.firstHalf S ∧ j ∈ J.secondHalf.positions ∧
    ConsecutiveActive x i j ∧ x i = x j

/-- A rightmost active eligible coordinate is authenticated and dominates every active eligible start. -/
def RightmostEligible (x : ℕ → LazyLetter) (H : Window) (S : Finset ℕ) (i : ℕ) : Prop :=
  i ∈ eligibleActive x H S ∧ ∀ t ∈ eligibleActive x H S, t ≤ i

/-- Every eligible reset crossing the midpoint starts at the rightmost active eligible left coordinate. -/
theorem eligibleCrossing_rightmost {x : ℕ → LazyLetter} {J : Window} {S : Finset ℕ}
    {i j : ℕ} (h : EligibleCrossing x J S i j) : RightmostEligible x J.firstHalf S i := by
  refine ⟨mem_eligibleActive.mpr ⟨h.1, h.2.2.1.2.1⟩, ?_⟩
  intro t ht
  have ht' := mem_eligible.mp (mem_eligibleActive.mp ht).1
  have hj := mem_positions.mp h.2.1
  by_contra hti
  exact (mem_eligibleActive.mp ht).2
    (h.2.2.1.2.2.2 t (by omega) (by
      dsimp [Window.firstHalf, Window.secondHalf] at *
      omega))

/-- A nonempty finite set has at most one rightmost coordinate. -/
theorem RightmostEligible.unique {x : ℕ → LazyLetter} {H : Window} {S : Finset ℕ}
    {i j : ℕ} (hi : RightmostEligible x H S i) (hj : RightmostEligible x H S j) : i = j :=
  Nat.le_antisymm (hj.2 i hi.1) (hi.2 j hj.1)

/-- The midpoint has at most one eligible crossing reset, even when its right endpoint is ineligible. -/
theorem eligibleCrossing_unique {x : ℕ → LazyLetter} {J : Window} {S : Finset ℕ}
    {i j a b : ℕ} (hij : EligibleCrossing x J S i j) (hab : EligibleCrossing x J S a b) :
    i = a ∧ j = b := by
  have hi := (eligibleCrossing_rightmost hij).unique (eligibleCrossing_rightmost hab)
  subst a
  exact ⟨rfl, hij.2.2.1.successor_unique hab.2.2.1⟩

/-- A genuine parent reset is wholly left, crosses the midpoint, or is wholly right. -/
theorem eligibleReset_midpoint_cases {x : ℕ → LazyLetter} {J : Window} {S : Finset ℕ}
    {i : ℕ} (hi : IsEligibleReset x J S i) :
    IsEligibleReset x J.firstHalf S i ∨
      (∃ j, EligibleCrossing x J S i j) ∨ IsEligibleReset x J.secondHalf S i := by
  obtain ⟨hi, j, hj, hp, he⟩ := hi
  have hi' := mem_eligible.mp hi
  have hj' := mem_positions.mp hj
  by_cases hleft : i < J.midpoint
  · by_cases hjleft : j < J.midpoint
    · exact Or.inl ⟨mem_eligible.mpr ⟨hi'.1, hi'.2.1, hleft⟩,
        j, mem_positions.mpr ⟨hj'.1, hjleft⟩, hp, he⟩
    · exact Or.inr (Or.inl ⟨j, mem_eligible.mpr ⟨hi'.1, hi'.2.1, hleft⟩,
        mem_positions.mpr ⟨by change J.midpoint ≤ j; omega, hj'.2⟩, hp, he⟩)
  · exact Or.inr (Or.inr ⟨mem_eligible.mpr ⟨hi'.1, by change J.midpoint ≤ i; omega, hi'.2.2⟩,
      j, mem_positions.mpr ⟨by change J.midpoint ≤ j; have := hp.1; omega, hj'.2⟩, hp, he⟩)

/-- A correctly negative left test leaves either the unique crossing or a reset wholly right. -/
theorem eligibleFinder_no_left_route {x : ℕ → LazyLetter} {J : Window} {S : Finset ℕ}
    (hparent : 0 < eligibleResetCount x J S) (hleft : eligibleResetCount x J.firstHalf S = 0) :
    (∃ i j, EligibleCrossing x J S i j) ∨ 0 < eligibleResetCount x J.secondHalf S := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hparent
  rcases eligibleReset_midpoint_cases (mem_eligibleResets.mp hi) with hl | hc | hr
  · have : 0 < eligibleResetCount x J.firstHalf S :=
      Finset.card_pos.mpr ⟨i, mem_eligibleResets.mpr hl⟩
    omega
  · exact Or.inl ⟨i, hc⟩
  · exact Or.inr (Finset.card_pos.mpr ⟨i, mem_eligibleResets.mpr hr⟩)

/-- A rightmost eligible pivot that has no crossing reset certifies the right recursive route. -/
theorem eligibleFinder_right_route {x : ℕ → LazyLetter} {J : Window} {S : Finset ℕ}
    {i : ℕ} (hparent : 0 < eligibleResetCount x J S)
    (hleft : eligibleResetCount x J.firstHalf S = 0)
    (hi : RightmostEligible x J.firstHalf S i)
    (hcross : ∀ j, ¬EligibleCrossing x J S i j) :
    0 < eligibleResetCount x J.secondHalf S := by
  rcases eligibleFinder_no_left_route hparent hleft with ⟨a, j, hc⟩ | hr
  · have he := hi.unique (eligibleCrossing_rightmost hc)
    exact False.elim (hcross j (by simpa only [he] using hc))
  · exact hr

/-- If the left half contains no active eligible pivot, every remaining reset lies wholly right. -/
theorem eligibleFinder_empty_left_route {x : ℕ → LazyLetter} {J : Window} {S : Finset ℕ}
    (hparent : 0 < eligibleResetCount x J S)
    (hleft : eligibleResetCount x J.firstHalf S = 0)
    (hempty : eligibleActive x J.firstHalf S = ∅) :
    0 < eligibleResetCount x J.secondHalf S := by
  rcases eligibleFinder_no_left_route hparent hleft with ⟨i, j, hc⟩ | hr
  · have hi := (eligibleCrossing_rightmost hc).1
    rw [hempty] at hi
    exact False.elim (Finset.notMem_empty _ hi)
  · exact hr

/-- Every authenticated local pivot has successor distance at most both current length
and original host eligible volume, irrespective of any erroneous previous choices. -/
theorem eligibleFinder_pivot_distance {n : ℕ} (x : M2Word n) (J : Window) (S : Finset ℕ)
    (hhi : J.hi ≤ n) (hJ : J.lo ≤ J.hi) (i : Fin J.length)
    (hi : J.lo + i.val ∈ S) (ha : x (windowEmb J hhi i) ≠ none) :
    successorDistance (physicalWindowWord (extendWord x) J) i ≤
      min J.length (localVolume x (hostWindow n) S) := by
  have hw := physicalWindowWord_comp J hhi x
  have ha' : physicalWindowWord (extendWord x) J i ≠ none := by simpa only [hw, Function.comp_apply] using ha
  have hv := successorDistance_le_volume (physicalWindowWord (extendWord x) J)
    (windowMask J S) i (mem_windowMask.mpr ⟨i.isLt, hi⟩) ha'
  change successorDistance _ i ≤ localVolume _ _ _ at hv
  rw [(physicalWindowWord_host_geometry (extendWord x) J S hJ).2.2.2] at hv
  have hvhost := eligibleVolume_restrict (x := extendWord x) (S := S)
    (H := J) (J := hostWindow n) ⟨Nat.zero_le _, hhi⟩
  apply le_min
  · unfold successorDistance
    have := (nextCoordinate_spec (physicalWindowWord (extendWord x) J) i).2.1
    omega
  · exact hv.trans hvhost

end MonoidProduct.M2
