import MonoidProduct.Dyck.M2.Algebra
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Physical eligible-coordinate and sentinel-gap geometry

All indices remain physical coordinates. A window is half open; the upper
endpoint is its sentinel. Outgoing cells partition the interval from an active
coordinate through the position immediately before its next active coordinate,
or through the last physical coordinate if it has no successor.
-/

namespace MonoidProduct.M2

/-- A physical half-open interval `[lo, hi)`; its sentinel is `hi`. -/
structure Window where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq

/-- The physical coordinates in a window. -/
def Window.positions (J : Window) : Finset ℕ := Finset.Ico J.lo J.hi

/-- Physical length, zero also for an empty or reversed window. -/
def Window.length (J : Window) : ℕ := J.hi - J.lo

/-- A subwindow is obtained by moving both boundaries inwards. -/
def Window.Within (H J : Window) : Prop := J.lo ≤ H.lo ∧ H.hi ≤ J.hi

/-- The public eligible coordinates in a physical window. -/
def eligible (J : Window) (S : Finset ℕ) : Finset ℕ := S ∩ J.positions

/-- The active coordinates among the public eligible coordinates. -/
def eligibleActive (x : ℕ → LazyLetter) (J : Window) (S : Finset ℕ) : Finset ℕ :=
  (eligible J S).filter fun i => x i ≠ none

/-- Public eligible count `k`. -/
def eligibleSize (J : Window) (S : Finset ℕ) : ℕ := (eligible J S).card

/-- Input-dependent active eligible count `s`. -/
def activeEligibleCount (x : ℕ → LazyLetter) (J : Window) (S : Finset ℕ) : ℕ :=
  (eligibleActive x J S).card

/-- A physical consecutive-active pair includes every idle position in its gap. -/
def ConsecutiveActive (x : ℕ → LazyLetter) (i j : ℕ) : Prop :=
  i < j ∧ x i ≠ none ∧ x j ≠ none ∧ ∀ t, i < t → t < j → x t = none

/-- An eligible reset starts at `i` and has an equal-sign physical successor. -/
def IsEligibleReset (x : ℕ → LazyLetter) (J : Window) (S : Finset ℕ) (i : ℕ) : Prop :=
  i ∈ eligible J S ∧ ∃ j ∈ J.positions, ConsecutiveActive x i j ∧ x i = x j

/-- The set of physical eligible reset starts. -/
noncomputable def eligibleResets (x : ℕ → LazyLetter) (J : Window) (S : Finset ℕ) :
    Finset ℕ := by
  classical
  exact (eligible J S).filter (IsEligibleReset x J S)

/-- Input-dependent eligible reset count `r`. -/
noncomputable def eligibleResetCount (x : ℕ → LazyLetter) (J : Window) (S : Finset ℕ) : ℕ :=
  (eligibleResets x J S).card

/-- Cells charged to an active start, stopping just before its next active
coordinate or at the right sentinel. Its cardinality is the outgoing gap. -/
noncomputable def outgoingCells (x : ℕ → LazyLetter) (J : Window) (i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico i J.hi).filter fun t => ∀ q, i < q → q ≤ t → x q = none

/-- The physical cells covered by outgoing gaps of eligible active starts. -/
noncomputable def eligibleCells (x : ℕ → LazyLetter) (J : Window) (S : Finset ℕ) :
    Finset ℕ :=
  (eligibleActive x J S).biUnion (outgoingCells x J)

/-- Sentinel outgoing-gap volume `V`, expressed as a cardinality of disjoint cells. -/
noncomputable def eligibleVolume (x : ℕ → LazyLetter) (J : Window) (S : Finset ℕ) : ℕ :=
  (eligibleCells x J S).card

/-- Membership in the half-open physical window. -/
@[simp] theorem mem_positions {J : Window} {i : ℕ} :
    i ∈ J.positions ↔ J.lo ≤ i ∧ i < J.hi := Finset.mem_Ico

/-- Membership in the public eligible coordinate set. -/
@[simp] theorem mem_eligible {J : Window} {S : Finset ℕ} {i : ℕ} :
    i ∈ eligible J S ↔ i ∈ S ∧ J.lo ≤ i ∧ i < J.hi := by
  simp [eligible]

/-- Active eligible coordinates are exactly the nonidentity eligible positions. -/
@[simp] theorem mem_eligibleActive {x : ℕ → LazyLetter} {J : Window}
    {S : Finset ℕ} {i : ℕ} :
    i ∈ eligibleActive x J S ↔ i ∈ eligible J S ∧ x i ≠ none := by
  simp [eligibleActive]

/-- Membership in the finite reset-start set agrees with the physical reset predicate. -/
@[simp] theorem mem_eligibleResets {x : ℕ → LazyLetter} {J : Window}
    {S : Finset ℕ} {i : ℕ} :
    i ∈ eligibleResets x J S ↔ IsEligibleReset x J S i := by
  classical
  simp only [eligibleResets, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h => h.1

/-- An outgoing cell has no intervening active coordinate, including itself. -/
@[simp] theorem mem_outgoingCells {x : ℕ → LazyLetter} {J : Window} {i t : ℕ} :
    t ∈ outgoingCells x J i ↔ i ≤ t ∧ t < J.hi ∧
      ∀ q, i < q → q ≤ t → x q = none := by
  classical
  simp only [outgoingCells, Finset.mem_filter, Finset.mem_Ico]
  tauto

/-- Reset starts are active eligible coordinates, so `r ≤ s ≤ k`. -/
theorem reset_active_public_bounds (x : ℕ → LazyLetter) (J : Window) (S : Finset ℕ) :
    eligibleResetCount x J S ≤ activeEligibleCount x J S ∧
      activeEligibleCount x J S ≤ eligibleSize J S := by
  constructor
  · apply Finset.card_le_card
    intro i hi
    obtain ⟨hi, j, hj, hp, he⟩ := mem_eligibleResets.mp hi
    exact mem_eligibleActive.mpr ⟨hi, hp.2.1⟩
  · exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Different active starts have disjoint outgoing physical cells. -/
theorem outgoingCells_disjoint {x : ℕ → LazyLetter} {J : Window} {i j : ℕ}
    (hi : x i ≠ none) (hj : x j ≠ none) (hij : i ≠ j) :
    Disjoint (outgoingCells x J i) (outgoingCells x J j) := by
  rw [Finset.disjoint_left]
  intro t hti htj
  obtain ⟨hit, ht, hgap⟩ := mem_outgoingCells.mp hti
  obtain ⟨hjt, ht', hgap'⟩ := mem_outgoingCells.mp htj
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact hj (hgap j hij hjt)
  · exact hi (hgap' i hji hit)

/-- The cell definition is exactly the sum of the outgoing sentinel gaps. -/
theorem eligibleVolume_eq_sum (x : ℕ → LazyLetter) (J : Window) (S : Finset ℕ) :
    eligibleVolume x J S = ∑ i ∈ eligibleActive x J S, (outgoingCells x J i).card := by
  classical
  apply Finset.card_biUnion
  intro i hi j hj hij
  exact outgoingCells_disjoint (mem_eligibleActive.mp hi).2
    (mem_eligibleActive.mp hj).2 hij

/-- Every charged cell is a physical coordinate in the original window. -/
theorem eligibleCells_subset_positions (x : ℕ → LazyLetter) (J : Window) (S : Finset ℕ) :
    eligibleCells x J S ⊆ J.positions := by
  classical
  intro t ht
  obtain ⟨i, hi, hit⟩ := Finset.mem_biUnion.mp ht
  have hi' := mem_eligible.mp (mem_eligibleActive.mp hi).1
  have hit' := mem_outgoingCells.mp hit
  exact mem_positions.mpr ⟨hi'.2.1.trans hit'.1, hit'.2.1⟩

/-- The sum of outgoing eligible gaps never exceeds physical interval length. -/
theorem eligibleVolume_le_length (x : ℕ → LazyLetter) (J : Window) (S : Finset ℕ) :
    eligibleVolume x J S ≤ J.length := by
  have h := Finset.card_le_card (eligibleCells_subset_positions x J S)
  simpa [eligibleVolume, Window.positions, Window.length] using h

/-- Restricting a window only shortens each retained outgoing gap. -/
theorem outgoingCells_restrict {x : ℕ → LazyLetter} {H J : Window}
    (h : H.Within J) (i : ℕ) : outgoingCells x H i ⊆ outgoingCells x J i := by
  intro t ht
  obtain ⟨hit, htH, hg⟩ := mem_outgoingCells.mp ht
  exact mem_outgoingCells.mpr ⟨hit, htH.trans_le h.2, hg⟩

/-- Restricting the physical interval cannot create new charged cells. -/
theorem eligibleCells_restrict {x : ℕ → LazyLetter} {H J : Window} {S : Finset ℕ}
    (h : H.Within J) : eligibleCells x H S ⊆ eligibleCells x J S := by
  classical
  intro t ht
  obtain ⟨i, hi, hit⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨hiS, hlo, hhi⟩ := mem_eligible.mp (mem_eligibleActive.mp hi).1
  exact Finset.mem_biUnion.mpr ⟨i, mem_eligibleActive.mpr
    ⟨mem_eligible.mpr ⟨hiS, h.1.trans hlo, hhi.trans_le h.2⟩,
      (mem_eligibleActive.mp hi).2⟩, outgoingCells_restrict h i hit⟩

/-- Every physical subinterval has volume at most the host's volume. -/
theorem eligibleVolume_restrict {x : ℕ → LazyLetter} {H J : Window} {S : Finset ℕ}
    (h : H.Within J) : eligibleVolume x H S ≤ eligibleVolume x J S :=
  Finset.card_le_card (eligibleCells_restrict h)

/-- If the physical successor is `j`, the outgoing gap is exactly `[i,j)`. -/
theorem outgoingCells_of_consecutive {x : ℕ → LazyLetter} {J : Window} {i j : ℕ}
    (hp : ConsecutiveActive x i j) (hj : j < J.hi) :
    outgoingCells x J i = Finset.Ico i j := by
  ext t
  simp only [mem_outgoingCells, Finset.mem_Ico]
  constructor
  · rintro ⟨hit, ht, hg⟩
    refine ⟨hit, ?_⟩
    by_contra h
    exact hp.2.2.1 (hg j hp.1 (by omega))
  · rintro ⟨hit, htj⟩
    exact ⟨hit, htj.trans hj, fun q hiq hqt => hp.2.2.2 q hiq (lt_of_le_of_lt hqt htj)⟩

/-- A start with no active successor is charged through the right sentinel. -/
theorem outgoingCells_to_sentinel {x : ℕ → LazyLetter} {J : Window} {i : ℕ}
    (h : ∀ q, i < q → q < J.hi → x q = none) :
    outgoingCells x J i = Finset.Ico i J.hi := by
  ext t
  simp only [mem_outgoingCells, Finset.mem_Ico]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun ht =>
    ⟨ht.1, ht.2, fun q hiq hqt => h q hiq (lt_of_le_of_lt hqt ht.2)⟩⟩

end MonoidProduct.M2
