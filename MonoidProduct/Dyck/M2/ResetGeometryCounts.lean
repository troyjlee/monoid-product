import MonoidProduct.Dyck.M2.ResetGeometry

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Reset removal and reset-rank bounds for the strict children

A verified signed reset is omitted entirely from the two recursive children.
The counts below use physical reset starts, not an oracle on compressed ranks.
-/
namespace MonoidProduct.M2

/-- Restricting a physical window never creates an eligible reset. -/
theorem eligibleResets_restrict {x : ℕ → LazyLetter} {H J : Window} {S : Finset ℕ}
    (h : H.Within J) : eligibleResets x H S ⊆ eligibleResets x J S := by
  intro a ha
  obtain ⟨ha, b, hb, hab, he⟩ := mem_eligibleResets.mp ha
  obtain ⟨haS, hlo, hhi⟩ := mem_eligible.mp ha
  obtain ⟨hblo, hbhi⟩ := mem_positions.mp hb
  exact mem_eligibleResets.mpr ⟨mem_eligible.mpr
    ⟨haS, h.1.trans hlo, hhi.trans_le h.2⟩, b,
    mem_positions.mpr ⟨h.1.trans hblo, hbhi.trans_le h.2⟩, hab, he⟩

/-- The number of eligible resets is monotone under interval restriction. -/
theorem eligibleResetCount_restrict {x : ℕ → LazyLetter} {H J : Window} {S : Finset ℕ}
    (h : H.Within J) : eligibleResetCount x H S ≤ eligibleResetCount x J S :=
  Finset.card_le_card (eligibleResets_restrict h)

/-- A physically verified signed pair whose left endpoint is eligible is a reset. -/
theorem signed_pair_mem_resets {x : ℕ → LazyLetter} {J : Window} {S : Finset ℕ}
    {i j : ℕ} {b : Bool} (hiJ : i ∈ J.positions) (hjJ : j ∈ J.positions)
    (hiS : i ∈ S) (hp : ConsecutiveActive x i j) (hi : x i = some b) (hj : x j = some b) :
    i ∈ eligibleResets x J S := by
  exact mem_eligibleResets.mpr ⟨Finset.mem_inter.mpr ⟨hiS, hiJ⟩,
    j, hjJ, hp, hi.trans hj.symm⟩

private theorem before_within {J : Window} {i : ℕ} (hi : i < J.hi) :
    (J.beforeReset i).Within J := ⟨le_rfl, hi.le⟩

private theorem after_within {J : Window} {j : ℕ} (hj : J.lo ≤ j) :
    (J.afterReset j).Within J := ⟨by dsimp [Window.afterReset]; omega, le_rfl⟩

private theorem mem_reset_bounds {x : ℕ → LazyLetter} {J : Window} {S : Finset ℕ} {a : ℕ}
    (ha : a ∈ eligibleResets x J S) : J.lo ≤ a ∧ a < J.hi := by
  exact (mem_eligible.mp (mem_eligibleResets.mp ha).1).2

/-- Removing both endpoints of a verified reset loses at least that reset, in total. -/
theorem reset_children_count_add_one_le {x : ℕ → LazyLetter} {J : Window} {S : Finset ℕ}
    {i j : ℕ} (hiJ : i ∈ J.positions) (hjJ : j ∈ J.positions) (hij : i < j)
    (hr : i ∈ eligibleResets x J S) :
    eligibleResetCount x (J.beforeReset i) S +
      eligibleResetCount x (J.afterReset j) S + 1 ≤ eligibleResetCount x J S := by
  classical
  let L := eligibleResets x (J.beforeReset i) S
  let R := eligibleResets x (J.afterReset j) S
  have hL : L ⊆ eligibleResets x J S :=
    eligibleResets_restrict (before_within (mem_positions.mp hiJ).2)
  have hR : R ⊆ eligibleResets x J S :=
    eligibleResets_restrict (after_within (mem_positions.mp hjJ).1)
  have hdis : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have ha' := mem_reset_bounds ha
    have hb' := mem_reset_bounds hb
    dsimp [Window.beforeReset, Window.afterReset] at ha' hb'
    omega
  have hnot : i ∉ L ∪ R := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · have hh := mem_reset_bounds h
      dsimp [Window.beforeReset] at hh
      omega
    · have hh := mem_reset_bounds h
      dsimp [Window.afterReset] at hh
      omega
  have hsub : insert i (L ∪ R) ⊆ eligibleResets x J S :=
    Finset.insert_subset hr (Finset.union_subset hL hR)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdis] at hc
  exact hc

/-- Every strict child has at most `m-1` resets; this supplies recursion termination. -/
theorem reset_children_strict_decrease {x : ℕ → LazyLetter} {J : Window} {S : Finset ℕ}
    {i j : ℕ} (hiJ : i ∈ J.positions) (hjJ : j ∈ J.positions) (hij : i < j)
    (hr : i ∈ eligibleResets x J S) :
    eligibleResetCount x (J.beforeReset i) S < eligibleResetCount x J S ∧
      eligibleResetCount x (J.afterReset j) S < eligibleResetCount x J S := by
  have h := reset_children_count_add_one_le hiJ hjJ hij hr
  omega

/-- Zero-based rank of a physical eligible reset among the reset starts. -/
noncomputable def resetPrefixRank (x : ℕ → LazyLetter) (J : Window) (S : Finset ℕ)
    (i : ℕ) : ℕ := ((eligibleResets x J S).filter fun a => a < i).card

/-- The strict prefix contains at most the number of resets preceding the selected reset. -/
theorem reset_prefix_count_le_rank {x : ℕ → LazyLetter} {J : Window} {S : Finset ℕ}
    {i : ℕ} (hiJ : i ∈ J.positions) :
    eligibleResetCount x (J.beforeReset i) S ≤ resetPrefixRank x J S i := by
  apply Finset.card_le_card
  intro a ha
  refine Finset.mem_filter.mpr ⟨eligibleResets_restrict
    (before_within (mem_positions.mp hiJ).2) ha, ?_⟩
  exact (mem_reset_bounds ha).2

/-- The suffix's reset count plus the selected reset and all preceding resets is at most `m`. -/
theorem reset_rank_suffix_add_one_le {x : ℕ → LazyLetter} {J : Window} {S : Finset ℕ}
    {i j : ℕ} (hjJ : j ∈ J.positions) (hij : i < j)
    (hr : i ∈ eligibleResets x J S) :
    resetPrefixRank x J S i + eligibleResetCount x (J.afterReset j) S + 1 ≤
      eligibleResetCount x J S := by
  classical
  let L := (eligibleResets x J S).filter fun a => a < i
  let R := eligibleResets x (J.afterReset j) S
  have hL : L ⊆ eligibleResets x J S := Finset.filter_subset _ _
  have hR : R ⊆ eligibleResets x J S :=
    eligibleResets_restrict (after_within (mem_positions.mp hjJ).1)
  have hdis : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := mem_reset_bounds hb
    dsimp [Window.afterReset] at hb'
    omega
  have hnot : i ∉ L ∪ R := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (Nat.lt_irrefl i) (Finset.mem_filter.mp h).2
    · have hh := mem_reset_bounds h
      dsimp [Window.afterReset] at hh
      omega
  have hc := Finset.card_le_card (Finset.insert_subset hr (Finset.union_subset hL hR))
  rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdis] at hc
  exact hc

/-- A reset central in physical reset rank leaves both children with at most ninety percent
of the parent's resets. Rank bounds are explicit, not supplied by a rank oracle. -/
theorem central_reset_children {x : ℕ → LazyLetter} {J : Window} {S : Finset ℕ}
    {i j : ℕ} (hiJ : i ∈ J.positions) (hjJ : j ∈ J.positions) (hij : i < j)
    (hr : i ∈ eligibleResets x J S)
    (hleft : 10 * resetPrefixRank x J S i ≤ 9 * eligibleResetCount x J S)
    (hright : 10 * (eligibleResetCount x J S - (resetPrefixRank x J S i + 1)) ≤
      9 * eligibleResetCount x J S) :
    10 * eligibleResetCount x (J.beforeReset i) S ≤ 9 * eligibleResetCount x J S ∧
      10 * eligibleResetCount x (J.afterReset j) S ≤ 9 * eligibleResetCount x J S := by
  have hL := reset_prefix_count_le_rank (x := x) (S := S) hiJ
  have hR := reset_rank_suffix_add_one_le hjJ hij hr
  omega

/-- Central-half reset ranks give the three-quarter count contraction used by the root profile. -/
theorem central_half_reset_children {x : ℕ → LazyLetter} {J : Window} {S : Finset ℕ}
    {i j : ℕ} (hiJ : i ∈ J.positions) (hjJ : j ∈ J.positions) (hij : i < j)
    (hr : i ∈ eligibleResets x J S)
    (hleft : 4 * resetPrefixRank x J S i ≤ 3 * eligibleResetCount x J S)
    (hright : 4 * (eligibleResetCount x J S - (resetPrefixRank x J S i + 1)) ≤
      3 * eligibleResetCount x J S) :
    4 * eligibleResetCount x (J.beforeReset i) S ≤ 3 * eligibleResetCount x J S ∧
      4 * eligibleResetCount x (J.afterReset j) S ≤ 3 * eligibleResetCount x J S := by
  have hL := reset_prefix_count_le_rank (x := x) (S := S) hiJ
  have hR := reset_rank_suffix_add_one_le hjJ hij hr
  omega

end MonoidProduct.M2
