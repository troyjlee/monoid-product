import MonoidProduct.Dyck.FixedHeight.EligibleBaseGeometry

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Closed-successor and half-open level-zero volume conventions -/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2

/-- Outgoing span through the next active endpoint, or through the final physical
coordinate if no active successor exists. A noneligible active letter is still an endpoint. -/
noncomputable def closedOutgoingCells (x : ℕ → LazyLetter) (J : Window) (i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico i J.hi).filter fun t => ∀ q, i < q → q < t → x q = none

/-- Closed-successor volume counts each eligible active start's outgoing span
separately, so adjacent spans may count their shared endpoint twice. -/
noncomputable def closedVolume (x : ℕ → LazyLetter) (J : Window) (S : Finset ℕ) : ℕ :=
  ∑ i ∈ eligibleActive x J S, (closedOutgoingCells x J i).card

/-- Membership keeps the successor endpoint but forbids earlier active blockers. -/
@[simp] theorem mem_closedOutgoingCells {x : ℕ → LazyLetter} {J : Window} {i t : ℕ} :
    t ∈ closedOutgoingCells x J i ↔ i ≤ t ∧ t < J.hi ∧
      ∀ q, i < q → q < t → x q = none := by
  classical
  simp only [closedOutgoingCells, Finset.mem_filter, Finset.mem_Ico]
  tauto

/-- A true successor gives the source convention `j-i+1`. -/
theorem closedOutgoingCells_of_consecutive {x : ℕ → LazyLetter} {J : Window} {i j : ℕ}
    (hp : ConsecutiveActive x i j) (hj : j < J.hi) :
    closedOutgoingCells x J i = Finset.Icc i j := by
  ext t
  simp only [mem_closedOutgoingCells, Finset.mem_Icc]
  constructor
  · rintro ⟨hit, ht, hg⟩
    refine ⟨hit, ?_⟩
    by_contra h
    exact hp.2.2.1 (hg j hp.1 (by omega))
  · rintro ⟨hit, htj⟩
    exact ⟨hit, htj.trans_lt hj, fun q hiq hqt => hp.2.2.2 q hiq (hqt.trans_le htj)⟩

/-- With no successor the source's last-span convention is `hi-i`, where `hi=B+1`. -/
theorem closedOutgoingCells_to_sentinel {x : ℕ → LazyLetter} {J : Window} {i : ℕ}
    (h : ∀ q, i < q → q < J.hi → x q = none) :
    closedOutgoingCells x J i = Finset.Ico i J.hi := by
  ext t
  simp only [mem_closedOutgoingCells, Finset.mem_Ico]
  exact ⟨fun ht => ⟨ht.1, ht.2.1⟩,
    fun ht => ⟨ht.1, ht.2, fun q hiq hqt => h q hiq (hqt.trans ht.2)⟩⟩

/-- The half-open outgoing cells are always contained in the closed-successor span. -/
theorem outgoingCells_subset_closed (x : ℕ → LazyLetter) (J : Window) (i : ℕ) :
    outgoingCells x J i ⊆ closedOutgoingCells x J i := by
  intro t ht
  obtain ⟨hit, ht, hg⟩ := mem_outgoingCells.mp ht
  exact mem_closedOutgoingCells.mpr ⟨hit, ht, fun q hiq hqt => hg q hiq hqt.le⟩

/-- The exact half-open volume is bounded by the source's closed-span volume,
so changing to the source convention loses no constant in the base upper bound. -/
theorem volume_le_closedVolume (x : ℕ → LazyLetter) (J : Window) (S : Finset ℕ) :
    eligibleVolume x J S ≤ closedVolume x J S := by
  rw [eligibleVolume_eq_sum]
  exact Finset.sum_le_sum fun i _ => Finset.card_le_card (outgoingCells_subset_closed x J i)

/-- Each closed-successor outgoing span adds at most one physical coordinate. -/
theorem closedOutgoingCells_card_le {x : ℕ → LazyLetter} {J : Window} {i : ℕ}
    (ha : x i ≠ none) :
    (closedOutgoingCells x J i).card ≤ (outgoingCells x J i).card + 1 := by
  classical
  by_cases h : ∃ j, i < j ∧ j < J.hi ∧ x j ≠ none
  · let j := Nat.find h
    have hs : i < j ∧ j < J.hi ∧ x j ≠ none := Nat.find_spec h
    have hp : ConsecutiveActive x i j := by
      refine ⟨hs.1, ha, hs.2.2, ?_⟩
      intro q hiq hqj
      by_contra hq
      exact Nat.find_min h hqj ⟨hiq, hqj.trans hs.2.1, hq⟩
    rw [closedOutgoingCells_of_consecutive hp hs.2.1,
      outgoingCells_of_consecutive hp hs.2.1, Nat.card_Icc, Nat.card_Ico]
    omega
  · have hn : ∀ q, i < q → q < J.hi → x q = none := by
      intro q hiq hq
      by_contra ha
      exact h ⟨q, hiq, hq, ha⟩
    rw [closedOutgoingCells_to_sentinel hn, outgoingCells_to_sentinel hn]
    omega

/-- Closed-successor volume exceeds half-open volume by at most the active-start count. -/
theorem closedVolume_le_volume_add_active (x : ℕ → LazyLetter) (J : Window) (S : Finset ℕ) :
    closedVolume x J S ≤ eligibleVolume x J S + activeEligibleCount x J S := by
  rw [eligibleVolume_eq_sum]
  calc
    _ ≤ ∑ i ∈ eligibleActive x J S, ((outgoingCells x J i).card + 1) :=
      Finset.sum_le_sum fun i hi => closedOutgoingCells_card_le (mem_eligibleActive.mp hi).2
    _ = _ := by simp [Finset.sum_add_distrib, activeEligibleCount]

/-- Every eligible active start pays at least its own physical cell. -/
theorem active_le_volume (x : ℕ → LazyLetter) (J : Window) (S : Finset ℕ) :
    activeEligibleCount x J S ≤ eligibleVolume x J S := by
  classical
  apply Finset.card_le_card
  intro i hi
  apply Finset.mem_biUnion.mpr
  refine ⟨i, hi, mem_outgoingCells.mpr ⟨le_rfl, ?_, ?_⟩⟩
  · exact (mem_eligible.mp (mem_eligibleActive.mp hi).1).2.2
  · intro q hiq hqi
    omega

/-- The two physical volume conventions differ by at most the explicit factor two. -/
theorem closedVolume_le_twice_volume (x : ℕ → LazyLetter) (J : Window) (S : Finset ℕ) :
    closedVolume x J S ≤ 2 * eligibleVolume x J S := by
  have h := closedVolume_le_volume_add_active x J S
  have h' := active_le_volume x J S
  omega

end MonoidProduct.FixedHeight.CarrierBase
