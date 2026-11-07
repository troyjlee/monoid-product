import MonoidProduct.Dyck.M2.ResetGeometryCounts

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact signed-reset counts when each endpoint stays in its child -/
namespace MonoidProduct.M2

/-- A same-sign consecutive cut removes exactly its crossing reset and no other reset.
Retaining both endpoints preserves overlapping resets such as the two starts in `+++`. -/
theorem eligibleResets_same_split {x : ℕ → LazyLetter} {J : Window} {S : Finset ℕ} {i j : ℕ}
    (hi : i ∈ eligible J S) (hj : j ∈ J.positions)
    (hp : ConsecutiveActive x i j) (he : x i = x j) :
    eligibleResets x J S = insert i (eligibleResets x (J.leftChild i) S ∪
      eligibleResets x (J.rightChild j) S) := by
  classical
  have hiJ := (mem_eligible.mp hi).2
  have hjJ := mem_positions.mp hj
  have hL : (J.leftChild i).Within J := ⟨le_rfl, by dsimp [Window.leftChild]; omega⟩
  have hR : (J.rightChild j).Within J := ⟨hjJ.1, le_rfl⟩
  ext a
  simp only [Finset.mem_insert, Finset.mem_union]
  constructor
  · intro ha
    by_cases hai : a = i
    · exact Or.inl hai
    · right
      obtain ⟨ha, b, hb, hab, he'⟩ := mem_eligibleResets.mp ha
      obtain ⟨haS, halo, hahi⟩ := mem_eligible.mp ha
      by_cases hal : a < i
      · have hbi : b ≤ i := by
          by_contra h
          exact hp.2.1 (hab.2.2.2 i hal (by omega))
        left
        exact mem_eligibleResets.mpr ⟨mem_eligible.mpr ⟨haS, halo, by
          dsimp [Window.leftChild]; omega⟩, b,
          mem_positions.mpr ⟨(mem_positions.mp hb).1, by dsimp [Window.leftChild]; omega⟩,
          hab, he'⟩
      · have hja : j ≤ a := by
          by_contra h
          exact hab.2.1 (hp.2.2.2 a (by omega) (by omega))
        right
        exact mem_eligibleResets.mpr ⟨mem_eligible.mpr ⟨haS, hja, hahi⟩, b,
          mem_positions.mpr ⟨hja.trans hab.1.le, (mem_positions.mp hb).2⟩, hab, he'⟩
  · rintro (rfl | ha | ha)
    · exact mem_eligibleResets.mpr ⟨hi, j, hj, hp, he⟩
    · exact eligibleResets_restrict hL ha
    · exact eligibleResets_restrict hR ha

/-- The parent reset count is exactly the sum of retained-endpoint child counts plus one. -/
theorem eligibleResetCount_same_split {x : ℕ → LazyLetter} {J : Window} {S : Finset ℕ} {i j : ℕ}
    (hi : i ∈ eligible J S) (hj : j ∈ J.positions)
    (hp : ConsecutiveActive x i j) (he : x i = x j) :
    eligibleResetCount x J S = eligibleResetCount x (J.leftChild i) S +
      eligibleResetCount x (J.rightChild j) S + 1 := by
  classical
  have hd : Disjoint (eligibleResets x (J.leftChild i) S)
      (eligibleResets x (J.rightChild j) S) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have ha' := (mem_eligible.mp (mem_eligibleResets.mp ha).1).2
    have hb' := (mem_eligible.mp (mem_eligibleResets.mp hb).1).2
    have hij := hp.1
    dsimp [Window.leftChild, Window.rightChild] at ha' hb'
    omega
  have hn : i ∉ eligibleResets x (J.leftChild i) S ∪ eligibleResets x (J.rightChild j) S := by
    intro hh
    rcases Finset.mem_union.mp hh with hh | hh
    · obtain ⟨_, b, hb, hip, _⟩ := mem_eligibleResets.mp hh
      have hb' := mem_positions.mp hb
      have hib := hip.1
      dsimp [Window.leftChild] at hb'
      omega
    · have hh' := (mem_eligible.mp (mem_eligibleResets.mp hh).1).2
      have hij := hp.1
      dsimp [Window.rightChild] at hh'
      omega
  unfold eligibleResetCount
  rw [eligibleResets_same_split hi hj hp he, Finset.card_insert_of_notMem hn,
    Finset.card_union_of_disjoint hd]

end MonoidProduct.M2
