import MonoidProduct.Dyck.M2.EligibleGeometry

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Exact opposite-sign separator conservation

A separator keeps its left active endpoint in the left child and its right
active endpoint in the right child. Only the idle open gap is removed.
-/
namespace MonoidProduct.M2

/-- The left child retains the separator's left endpoint. -/
def Window.leftChild (J : Window) (i : ℕ) : Window := ⟨J.lo, i + 1⟩

/-- The right child retains the separator's right endpoint. -/
def Window.rightChild (J : Window) (j : ℕ) : Window := ⟨j, J.hi⟩

/-- A physical pair has a unique active successor. -/
theorem ConsecutiveActive.successor_unique {x : ℕ → LazyLetter} {i j k : ℕ}
    (hj : ConsecutiveActive x i j) (hk : ConsecutiveActive x i k) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact False.elim (hj.2.2.1 (hk.2.2.2 j hj.1 h))
  · exact h
  · exact False.elim (hk.2.2.1 (hj.2.2.2 k hk.1 h))

private theorem eligible_subset {H J : Window} {S : Finset ℕ} (h : H.Within J) :
    eligible H S ⊆ eligible J S := by
  intro i hi
  obtain ⟨hs, hlo, hhi⟩ := mem_eligible.mp hi
  exact mem_eligible.mpr ⟨hs, h.1.trans hlo, hhi.trans_le h.2⟩

private theorem eligibleActive_subset {x : ℕ → LazyLetter} {H J : Window} {S : Finset ℕ}
    (h : H.Within J) : eligibleActive x H S ⊆ eligibleActive x J S := by
  intro i hi
  exact mem_eligibleActive.mpr ⟨eligible_subset h (mem_eligibleActive.mp hi).1,
    (mem_eligibleActive.mp hi).2⟩

private theorem eligibleResets_subset {x : ℕ → LazyLetter} {H J : Window} {S : Finset ℕ}
    (h : H.Within J) : eligibleResets x H S ⊆ eligibleResets x J S := by
  intro i hi
  obtain ⟨hi, j, hj, hp, he⟩ := mem_eligibleResets.mp hi
  have hj' := mem_positions.mp hj
  exact mem_eligibleResets.mpr ⟨eligible_subset h hi, j,
    mem_positions.mpr ⟨h.1.trans hj'.1, hj'.2.trans_le h.2⟩, hp, he⟩

private theorem left_within {J : Window} {i : ℕ} (hi : i < J.hi) :
    (J.leftChild i).Within J := ⟨le_rfl, by dsimp [Window.leftChild]; omega⟩

private theorem right_within {J : Window} {j : ℕ} (hj : J.lo ≤ j) :
    (J.rightChild j).Within J := ⟨hj, le_rfl⟩

private theorem children_positions_disjoint (J : Window) {i j : ℕ} (h : i < j) :
    Disjoint (J.leftChild i).positions (J.rightChild j).positions := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [mem_positions, Window.leftChild, Window.rightChild] at ha hb
  omega

private theorem children_eligible_disjoint (J : Window) (S : Finset ℕ) {i j : ℕ}
    (h : i < j) : Disjoint (eligible (J.leftChild i) S) (eligible (J.rightChild j) S) := by
  exact (children_positions_disjoint J h).mono
    (Finset.inter_subset_right) (Finset.inter_subset_right)

/-- Removing the idle open gap loses no active eligible coordinate. -/
theorem eligibleActive_split {x : ℕ → LazyLetter} {J : Window} {S : Finset ℕ} {i j : ℕ}
    (hi : i ∈ J.positions) (hj : j ∈ J.positions) (hp : ConsecutiveActive x i j) :
    eligibleActive x J S = eligibleActive x (J.leftChild i) S ∪
      eligibleActive x (J.rightChild j) S := by
  classical
  ext a
  rw [Finset.mem_union]
  constructor
  · intro ha
    obtain ⟨hs, hlo, hhi⟩ := mem_eligible.mp (mem_eligibleActive.mp ha).1
    by_cases hai : a ≤ i
    · left
      exact mem_eligibleActive.mpr ⟨mem_eligible.mpr ⟨hs, hlo, by
        dsimp [Window.leftChild]; omega⟩, (mem_eligibleActive.mp ha).2⟩
    · have hja : j ≤ a := by
        by_contra h
        exact (mem_eligibleActive.mp ha).2 (hp.2.2.2 a (by omega) (by omega))
      right
      exact mem_eligibleActive.mpr ⟨mem_eligible.mpr ⟨hs, hja, hhi⟩,
        (mem_eligibleActive.mp ha).2⟩
  · rintro (ha | ha)
    · exact eligibleActive_subset (left_within (mem_positions.mp hi).2) ha
    · exact eligibleActive_subset (right_within (mem_positions.mp hj).1) ha

/-- An opposite-sign cut loses no reset and creates no reset. -/
theorem eligibleResets_split {x : ℕ → LazyLetter} {J : Window} {S : Finset ℕ} {i j : ℕ}
    (hi : i ∈ J.positions) (hj : j ∈ J.positions) (hp : ConsecutiveActive x i j)
    (hne : x i ≠ x j) :
    eligibleResets x J S = eligibleResets x (J.leftChild i) S ∪
      eligibleResets x (J.rightChild j) S := by
  classical
  ext a
  rw [Finset.mem_union]
  constructor
  · intro ha
    obtain ⟨ha, b, hb, hab, he⟩ := mem_eligibleResets.mp ha
    obtain ⟨hs, hlo, hhi⟩ := mem_eligible.mp ha
    by_cases hai : a ≤ i
    · have hbi : b ≤ i := by
        by_contra h
        have hai' : a = i := by
          by_contra hne'
          exact hp.2.1 (hab.2.2.2 i (by omega) (by omega))
        subst a
        have hbj := hab.successor_unique hp
        exact hne (by simpa only [hbj] using he)
      left
      exact mem_eligibleResets.mpr ⟨mem_eligible.mpr ⟨hs, hlo, by
        dsimp [Window.leftChild]; omega⟩, b, mem_positions.mpr
        ⟨(mem_positions.mp hb).1, by dsimp [Window.leftChild]; omega⟩, hab, he⟩
    · have hja : j ≤ a := by
        by_contra h
        exact hab.2.1 (hp.2.2.2 a (by omega) (by omega))
      right
      exact mem_eligibleResets.mpr ⟨mem_eligible.mpr ⟨hs, hja, hhi⟩, b,
        mem_positions.mpr ⟨by dsimp [Window.rightChild]; exact hja.trans hab.1.le,
          (mem_positions.mp hb).2⟩, hab, he⟩
  · rintro (ha | ha)
    · exact eligibleResets_subset (left_within (mem_positions.mp hi).2) ha
    · exact eligibleResets_subset (right_within (mem_positions.mp hj).1) ha

/-- The two child active-eligible counts add exactly to the parent count. -/
theorem activeEligibleCount_split {x : ℕ → LazyLetter} {J : Window} {S : Finset ℕ} {i j : ℕ}
    (hi : i ∈ J.positions) (hj : j ∈ J.positions) (hp : ConsecutiveActive x i j) :
    activeEligibleCount x (J.leftChild i) S + activeEligibleCount x (J.rightChild j) S =
      activeEligibleCount x J S := by
  unfold activeEligibleCount
  rw [eligibleActive_split hi hj hp, Finset.card_union_of_disjoint]
  exact (children_eligible_disjoint J S hp.1).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- The two child reset counts add exactly across an opposite-sign separator. -/
theorem eligibleResetCount_split {x : ℕ → LazyLetter} {J : Window} {S : Finset ℕ} {i j : ℕ}
    (hi : i ∈ J.positions) (hj : j ∈ J.positions) (hp : ConsecutiveActive x i j)
    (hne : x i ≠ x j) :
    eligibleResetCount x (J.leftChild i) S + eligibleResetCount x (J.rightChild j) S =
      eligibleResetCount x J S := by
  classical
  unfold eligibleResetCount
  rw [eligibleResets_split hi hj hp hne, Finset.card_union_of_disjoint]
  exact (children_eligible_disjoint J S hp.1).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Public eligible size contracts after removal of the physical open gap. -/
theorem eligibleSize_split_le {J : Window} {S : Finset ℕ} {i j : ℕ}
    (hi : i ∈ J.positions) (hj : j ∈ J.positions) (hij : i < j) :
    eligibleSize (J.leftChild i) S + eligibleSize (J.rightChild j) S ≤ eligibleSize J S := by
  rw [eligibleSize, eligibleSize, ← Finset.card_union_of_disjoint
    (children_eligible_disjoint J S hij)]
  exact Finset.card_le_card (Finset.union_subset
    (eligible_subset (left_within (mem_positions.mp hi).2))
    (eligible_subset (right_within (mem_positions.mp hj).1)))

/-- The sum of the two sentinel volumes contracts, including the new left sentinel. -/
theorem eligibleVolume_split_le {x : ℕ → LazyLetter} {J : Window} {S : Finset ℕ} {i j : ℕ}
    (hi : i ∈ J.positions) (hj : j ∈ J.positions) (hij : i < j) :
    eligibleVolume x (J.leftChild i) S + eligibleVolume x (J.rightChild j) S ≤
      eligibleVolume x J S := by
  have hd : Disjoint (eligibleCells x (J.leftChild i) S)
      (eligibleCells x (J.rightChild j) S) :=
    (children_positions_disjoint J hij).mono
      (eligibleCells_subset_positions _ _ _) (eligibleCells_subset_positions _ _ _)
  rw [eligibleVolume, eligibleVolume, ← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card (Finset.union_subset
    (eligibleCells_restrict (left_within (mem_positions.mp hi).2))
    (eligibleCells_restrict (right_within (mem_positions.mp hj).1)))

/-- All four physical conservation inequalities used in the volume-sensitive dual. -/
theorem opposite_split_conservation {x : ℕ → LazyLetter} {J : Window}
    {S : Finset ℕ} {i j : ℕ}
    (hi : i ∈ J.positions) (hj : j ∈ J.positions) (hp : ConsecutiveActive x i j)
    (hne : x i ≠ x j) :
    eligibleResetCount x (J.leftChild i) S + eligibleResetCount x (J.rightChild j) S =
      eligibleResetCount x J S ∧
    activeEligibleCount x (J.leftChild i) S + activeEligibleCount x (J.rightChild j) S =
      activeEligibleCount x J S ∧
    eligibleSize (J.leftChild i) S + eligibleSize (J.rightChild j) S ≤ eligibleSize J S ∧
    eligibleVolume x (J.leftChild i) S + eligibleVolume x (J.rightChild j) S ≤
      eligibleVolume x J S :=
  ⟨eligibleResetCount_split hi hj hp hne, activeEligibleCount_split hi hj hp,
    eligibleSize_split_le hi hj hp.1, eligibleVolume_split_le hi hj hp.1⟩

end MonoidProduct.M2
