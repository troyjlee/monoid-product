import MonoidProduct.Tropical.PaidBlockSentinels

set_option linter.style.header false

/-! # Completeness of paid locator rounds at the actual block mass

The symmetric integer window is `(c-W,c+W+1]` around pivot `c+1`.
At radius at least the true physical block mass, the real incident original
hulls fit the executable midpoint windows and length cap. These are derived
facts, not premises asserting success of a search.
-/
namespace MonoidProduct.DyadicNode.PaidBlockLocator
open MidpointHullSearch WindowHullSearch
variable {L : ℕ}

/-- Distinct logical blocks cannot contain the same point, including at a
shared midpoint, where the right endpoint belongs only to the left block. -/
theorem logicalBlock_index_unique (S : DyadicNode L → Prop)
    (h : 0 < hullCount S) {i j : ℕ} (hi : i < hullCount S) (hj : j < hullCount S)
    {p : ℝ} (hpi : p ∈ (physicalFamily S h).logicalBlock i)
    (hpj : p ∈ (physicalFamily S h).logicalBlock j) : i = j := by
  change (physicalFamily S h).logicalCut i < p ∧
    p ≤ (physicalFamily S h).logicalCut (i + 1) at hpi
  change (physicalFamily S h).logicalCut j < p ∧
    p ≤ (physicalFamily S h).logicalCut (j + 1) at hpj
  by_contra hn
  rcases lt_or_gt_of_ne hn with hij | hji
  · have hm := (physicalFamily S h).logicalCut_mono (by omega : i + 1 ≤ j) (by omega)
    linarith [hpi.2, hpj.1]
  · have hm := (physicalFamily S h).logicalCut_mono (by omega : j + 1 ≤ i) (by omega)
    linarith [hpj.2, hpi.1]

/-- The actual left incident unknown hull passes the executable half-open
window and cap once the integer radius covers the true block mass. -/
theorem left_incident_eligible_of_mass {S : DyadicNode L → Prop}
    (h : 0 < hullCount S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {c W j : ℕ} (hj : j + 1 < hullCount S)
    (hp : (c + 1 : ℝ) ∈ (physicalFamily S h).logicalBlock (j + 1))
    (hW : (physicalFamily S h).mass (j + 1) ≤ (W : ℝ)) :
    Eligible S (c - W) c (4 * (c + W + 1 - (c - W))) (physicalHull S h j) := by
  have hjn : j < hullCount S - 1 := by omega
  have he := (physicalFamily S h).containing_block_boundaries_eligible
    (by omega : j + 1 ≤ hullCount S - 1) hp hW
  have hm := physicalHull_midpoint_cast S h hjn
  have hmin := physicalHull_minimal S h j
  have hlo : 2 * (c - W) < midpoint2 (physicalHull S h j) := by
    by_cases hwc : W ≤ c
    · have hs : ((c - W : ℕ) : ℝ) = (c : ℝ) - W := Nat.cast_sub hwc
      have hl := he.1.2.1
      have hr : 2 * ((c - W : ℕ) : ℝ) < (midpoint2 (physicalHull S h j) : ℝ) := by
        rw [hs, hm]
        linarith
      exact_mod_cast hr
    · have hs : c - W = 0 := by omega
      rw [hs]
      have := (physicalHull S h j).lo_lt_hi
      dsimp [midpoint2]
      omega
  have hltR : (midpoint2 (physicalHull S h j) : ℝ) < 2 * (c + 1 : ℝ) := by
    have hh := hp.1
    rw [hm]
    linarith
  have hlt : midpoint2 (physicalHull S h j) < 2 * (c + 1) := by exact_mod_cast hltR
  have hhi := (integer_pivot_ownership hleaf hmin c).1.mpr hlt
  have hlen := (physicalFamily S h).left_incident_length_le_two_mass hjn
  rw [physicalFamily_hullLength] at hlen
  have hlenR : ((2 ^ (physicalHull S h j).height : ℕ) : ℝ) ≤ 2 * W := by
    linarith
  have hlenN : 2 ^ (physicalHull S h j).height ≤ 2 * W := by exact_mod_cast hlenR
  exact ⟨hmin, hlo, hhi, by omega⟩

/-- The actual right incident unknown hull passes the executable window and
cap at a radius covering the true block mass, including midpoint equality. -/
theorem right_incident_eligible_of_mass {S : DyadicNode L → Prop}
    (h : 0 < hullCount S) {c W i : ℕ} (hi : i < hullCount S - 1)
    (hp : (c + 1 : ℝ) ∈ (physicalFamily S h).logicalBlock i)
    (hW : (physicalFamily S h).mass i ≤ (W : ℝ)) :
    Eligible S c (c + W + 1) (4 * (c + W + 1 - (c - W))) (physicalHull S h i) := by
  have he := (physicalFamily S h).containing_block_boundaries_eligible hi.le hp hW
  have hm := physicalHull_midpoint_cast S h hi
  have hloR : 2 * (c : ℝ) < (midpoint2 (physicalHull S h i) : ℝ) := by
    rw [hm]
    have := hp.2
    linarith
  have hlo : 2 * c < midpoint2 (physicalHull S h i) := by exact_mod_cast hloR
  have hhiR : (midpoint2 (physicalHull S h i) : ℝ) ≤ 2 * (c + W + 1 : ℝ) := by
    rw [hm]
    have := he.2.2.2.1
    linarith
  have hhi : midpoint2 (physicalHull S h i) ≤ 2 * (c + W + 1) := by
    exact_mod_cast hhiR
  have hlen := (physicalFamily S h).right_incident_length_le_two_mass hi
  rw [physicalFamily_hullLength] at hlen
  have hlenR : ((2 ^ (physicalHull S h i).height : ℕ) : ℝ) ≤ 2 * W := by
    linarith
  have hlenN : 2 ^ (physicalHull S h i).height ≤ 2 * W := by exact_mod_cast hlenR
  exact ⟨physicalHull_minimal S h i, hlo, hhi, by omega⟩

/-- At radius covering the actual mass, both paid searches succeed. A true
incident hull forces a nonempty clipped search; a true sentinel is in range.
All inputs remain original nodes and the original known-last clipping label. -/
theorem round_mass_success {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {q : DyadicNode L} (hq : Last S 0 (2 ^ L) q)
    (h : 0 < hullCount S) {c W i : ℕ} (hi : i < hullCount S)
    (hp : (c + 1 : ℝ) ∈ (physicalFamily S h).logicalBlock i)
    (hW : (physicalFamily S h).mass i ≤ (W : ℝ)) :
    ∃ x y : Boundary L,
      (NodeProgram.run test (round L (c - W) c (c + W + 1) q.lo)).1 =
        (some x, some y) := by
  have hleft : ∃ x : Boundary L, leftResult (c - W)
      (search true test (c - W) (min c q.lo) (4 * (c + W + 1 - (c - W)))) = some x := by
    cases i with
    | zero =>
      have hd := (physicalFamily S h).containing_block_endpoint_distances hp
      simp only [Tropical.PhysicalBlocks.HullFamily.logicalCut_zero, sub_zero] at hd
      have hcW : c + 1 ≤ W := by exact_mod_cast (hd.1.trans hW)
      have ha : c - W = 0 := by omega
      cases hs : search true test (c - W) (min c q.lo)
          (4 * (c + W + 1 - (c - W))) with
      | none => exact ⟨.left, by simp [leftResult, ha]⟩
      | some u => exact ⟨.hull u, rfl⟩
    | succ j =>
      have he := left_incident_eligible_of_mass h hleaf hi hp hW
      have hne := physicalHull_ne_knownLast h hq (by omega : j < hullCount S - 1)
      cases hs : search true test (c - W) (min c q.lo)
          (4 * (c + W + 1 - (c - W))) with
      | none =>
        have hn := (clipped_none_iff test hexact hmono hleaf hq true (c - W) c
          (4 * (c + W + 1 - (c - W))) (by omega)).mp hs
        exact False.elim (hn ⟨_, he, hne⟩)
      | some u => exact ⟨.hull u, rfl⟩
  have hright : ∃ y : Boundary L, rightResult L (c + W + 1)
      (search false test c (min (c + W + 1) q.lo)
        (4 * (c + W + 1 - (c - W)))) = some y := by
    by_cases hin : i < hullCount S - 1
    · have he := right_incident_eligible_of_mass h hin hp hW
      have hne := physicalHull_ne_knownLast h hq hin
      cases hs : search false test c (min (c + W + 1) q.lo)
          (4 * (c + W + 1 - (c - W))) with
      | none =>
        have hn := (clipped_none_iff test hexact hmono hleaf hq false c (c + W + 1)
          (4 * (c + W + 1 - (c - W))) (by omega)).mp hs
        exact False.elim (hn ⟨_, he, hne⟩)
      | some u => exact ⟨.hull u, rfl⟩
    · have hilast : i = hullCount S - 1 := by omega
      have hd := (physicalFamily S h).containing_block_endpoint_distances hp
      rw [hilast, (physicalFamily S h).logicalCut_last] at hd
      rw [hilast] at hW
      have hbR : ((2 ^ L : ℕ) : ℝ) ≤ (c + W + 1 : ℝ) := by
        have ht := hd.2.trans hW
        change ((2 ^ L : ℕ) : ℝ) - (c + 1 : ℝ) ≤ (W : ℝ) at ht
        linarith
      have hb : 2 ^ L ≤ c + W + 1 := by exact_mod_cast hbR
      cases hs : search false test c (min (c + W + 1) q.lo)
          (4 * (c + W + 1 - (c - W))) with
      | none => exact ⟨.right, by simp [rightResult, hb]⟩
      | some u => exact ⟨.hull u, rfl⟩
  obtain ⟨x, hx⟩ := hleft
  obtain ⟨y, hy⟩ := hright
  refine ⟨x, y, ?_⟩
  rw [run_round]
  exact Prod.ext hx hy

/-- **Paid radius completeness.** Once an integer radius covers the true
block's real mass, the actual two-sided program returns exactly its two
original boundary labels, including either or both physical sentinels. -/
theorem round_mass_complete {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (hexact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    {q : DyadicNode L} (hq : Last S 0 (2 ^ L) q)
    (h : 0 < hullCount S) {c W i : ℕ} (hi : i < hullCount S)
    (hp : (c + 1 : ℝ) ∈ (physicalFamily S h).logicalBlock i)
    (hW : (physicalFamily S h).mass i ≤ (W : ℝ)) :
    (NodeProgram.run test (round L (c - W) c (c + W + 1) q.lo)).1 =
      (some (physicalBoundary S h i), some (physicalBoundary S h (i + 1))) := by
  obtain ⟨x, y, hxy⟩ := round_mass_success test hexact hmono hleaf hq h hi hp hW
  have hpN := (physicalFamily S h).logicalBlocks_cover.mp ⟨i, by omega, hp⟩
  have hcN : c < 2 ^ L := by
    have hn : (c + 1 : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := hpN.2
    have hn' : c + 1 ≤ 2 ^ L := by exact_mod_cast hn
    omega
  have hx := congrArg Prod.fst hxy
  have hy := congrArg Prod.snd hxy
  obtain ⟨j, hj, hjx, hjy, hjp⟩ := round_success_containing_block
    test hexact hmono hleaf hq h (Nat.sub_le c W) (by omega) hcN hx hy
  have hij := logicalBlock_index_unique S h hi hj hp hjp
  subst j
  simpa only [hjx, hjy] using hxy

end MonoidProduct.DyadicNode.PaidBlockLocator
