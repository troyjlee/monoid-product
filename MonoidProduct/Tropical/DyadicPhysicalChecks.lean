import MonoidProduct.Tropical.DyadicPhysicalLocator

set_option linter.style.header false
set_option linter.style.longLine false

/-! Regressions for the genuine intrinsic-hull enumeration: the empty branch,
one actual final hull, two adjacent original hulls, coordinate ownership, and
the sentinel exclusion of the actual final midpoint. -/

namespace MonoidProduct.DyadicPhysicalChecks

open DyadicNode Tropical.PhysicalBlocks.HullFamily

-- The empty intrinsic family does not manufacture a known last hull.
example (L : ℕ) : hullCount (fun _ : DyadicNode L => False) = 0 :=
  (hullCount_eq_zero_iff (S := fun _ : DyadicNode L => False)
    (by intro u v _ hs; exact hs)).mpr (by simp)

private theorem rootOnly_minimal (L : ℕ) (u : DyadicNode L) :
    Minimal (fun v => v = root L) u ↔ u = root L := by
  constructor
  · exact fun hu => hu.1
  · intro hu
    exact ⟨hu, fun v _ hv => hv.trans hu.symm⟩

private noncomputable def rootOnlyEquiv (L : ℕ) :
    MinimalHull (fun u : DyadicNode L => u = root L) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨root L, (rootOnly_minimal L _).mpr rfl⟩
  left_inv u := Subtype.ext ((rootOnly_minimal L _).mp u.property).symm
  right_inv _ := Subsingleton.elim _ _

private theorem rootOnly_count (L : ℕ) :
    hullCount (fun u : DyadicNode L => u = root L) = 1 := by
  exact (Fintype.card_congr (rootOnlyEquiv L)).trans (by simp)

private theorem rootOnly_pos (L : ℕ) :
    0 < hullCount (fun u : DyadicNode L => u = root L) := by
  rw [rootOnly_count]
  decide

-- With one intrinsic hull, the only source is the whole original word.
example :
    (physicalFamily (fun u : DyadicNode 3 => u = root 3) (rootOnly_pos 3)).physicalBlock 0 =
      Set.Ioc 0 8 := by
  simp [physicalBlock, physicalCut, physicalFamily, rootOnly_count]

-- Its actual last hull is the original root, not a synthetic context.
example : physicalHull (fun u : DyadicNode 3 => u = root 3) (rootOnly_pos 3) 0 = root 3 :=
  (physicalHull_minimal (fun u : DyadicNode 3 => u = root 3) (rootOnly_pos 3) 0).1

private def heightOne (u : DyadicNode 2) : Prop := u.height = 1

private theorem heightOne_minimal (u : DyadicNode 2) : Minimal heightOne u ↔ u.height = 1 := by
  constructor
  · exact fun hu => hu.1
  · intro hu
    refine ⟨hu, fun v hv hvh => eq_of_below_of_height_eq hv ?_⟩
    exact hvh.trans hu.symm

private noncomputable def heightOneEquiv : MinimalHull heightOne ≃ Fin 2 where
  toFun u := ⟨u.val.prefix, by
    have hu := u.val.prefix_lt
    rw [(heightOne_minimal u.val).mp u.property] at hu
    simpa using hu⟩
  invFun i := ⟨⟨1, i.val, by omega, by simpa using i.isLt⟩,
    (heightOne_minimal _).mpr rfl⟩
  left_inv u := by
    apply Subtype.ext
    exact DyadicNode.ext ((heightOne_minimal u.val).mp u.property).symm rfl
  right_inv i := Fin.ext rfl

private theorem heightOne_count : hullCount heightOne = 2 := by
  exact (Fintype.card_congr heightOneEquiv).trans (Fintype.card_fin _)

private theorem heightOne_pos : 0 < hullCount heightOne := by rw [heightOne_count]; decide

private noncomputable abbrev twoHulls := physicalFamily heightOne heightOne_pos

private theorem twoHulls_geometry :
    twoHulls.left 0 = 0 ∧ twoHulls.right 0 = 2 ∧
      twoHulls.left 1 = 2 ∧ twoHulls.right 1 = 4 := by
  let u := physicalHull heightOne heightOne_pos 0
  let v := physicalHull heightOne heightOne_pos 1
  have hu : u.height = 1 := (physicalHull_minimal heightOne heightOne_pos 0).1
  have hv : v.height = 1 := (physicalHull_minimal heightOne heightOne_pos 1).1
  have hpu : u.prefix < 2 := by simpa [hu] using u.prefix_lt
  have hpv : v.prefix < 2 := by simpa [hv] using v.prefix_lt
  have hsep := twoHulls.separated 0 1 (by decide) (by simp [heightOne_count])
  change (u.hi : ℝ) ≤ v.lo at hsep
  have hs : u.hi ≤ v.lo := by exact_mod_cast hsep
  simp only [hi, lo, hu, hv, pow_one] at hs
  have hup : u.prefix = 0 := by omega
  have hvp : v.prefix = 1 := by omega
  change (u.lo : ℝ) = 0 ∧ (u.hi : ℝ) = 2 ∧ (v.lo : ℝ) = 2 ∧ (v.hi : ℝ) = 4
  norm_num [lo, hi, hu, hv, hup, hvp]

-- Exact enumeration and intrinsic disjointness force the actual endpoint order.
example : twoHulls.left 0 = 0 ∧ twoHulls.right 0 = 2 ∧
    twoHulls.left 1 = 2 ∧ twoHulls.right 1 = 4 := twoHulls_geometry

-- The final hull midpoint 3 is deliberately absent; the final delimiter is N=4.
example : twoHulls.logicalCut 1 = 1 ∧ twoHulls.logicalCut 2 = 4 := by
  have hg := twoHulls_geometry
  norm_num [logicalCut, Tropical.PhysicalBlocks.HullFamily.midpoint, heightOne_count, hg.1, hg.2.1, physicalFamily_N]

-- An original hull endpoint belongs to precisely the block on its left.
example : (2 : ℝ) ∈ twoHulls.physicalBlock 0 ∧ (2 : ℝ) ∉ twoHulls.physicalBlock 1 := by
  have hg := twoHulls_geometry
  norm_num [physicalBlock, physicalCut, heightOne_count, hg.2.1, physicalFamily_N]

-- Each entire physical original word is partitioned without duplicating letters.
example (j : Fin 4) : ∃! i : Fin (hullCount heightOne - 1 + 1),
    ((j.val + 1 : ℕ) : ℝ) ∈ twoHulls.physicalBlock i :=
  physicalFamily_original_position_unique heightOne heightOne_pos j

-- The final hull has a genuinely hull-free tail, even when the tail is empty.
example : ¬ ∃ u, Minimal heightOne u ∧
    u.positions ⊆ window 2 (physicalHull heightOne heightOne_pos 1).hi 4 := by
  simpa only [heightOne_count, Nat.reduceSub, Nat.reducePow] using
    physicalHull_tail_hull_free heightOne heightOne_pos

-- The fixed original family automatically supplies the lattice/unit bound.
example {p : ℝ} (hp : p ∈ twoHulls.logicalBlock 0) :
    ∃ t : ℕ, twoHulls.mass 0 ≤ (2 : ℝ) ^ t ∧ (2 : ℝ) ^ t ≤ 4 * twoHulls.mass 0 ∧
      twoHulls.NearestBrackets p ((2 : ℝ) ^ t) 0 1 :=
  physicalFamily_doubling_radius heightOne heightOne_pos (by rw [heightOne_count]; decide) hp

-- For actual pure letters, the single-position root is the empty-family branch.
example {σ : Type} [Fintype σ] [DecidableEq σ] {k : ℕ} {letter : σ → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (x : Fin (2 ^ 0) → σ) (τ : ℝ) :
    hullCount (Saturated letter x τ) = 0 :=
  (minimalSaturated_count_eq_zero_iff hL x τ).mpr (not_saturated_leaf hL x τ (root 0) rfl)

end MonoidProduct.DyadicPhysicalChecks

/-- info: 'MonoidProduct.DyadicNode.hi_le_lo_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.hi_le_lo_of_disjoint

/-- info: 'MonoidProduct.DyadicNode.Minimal.eq_of_lo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.Minimal.eq_of_lo_eq

/-- info: 'MonoidProduct.DyadicNode.minimalHull_lo_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.minimalHull_lo_injective

/-- info: 'MonoidProduct.DyadicNode.orderedHulls_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.orderedHulls_minimal

/-- info: 'MonoidProduct.DyadicNode.orderedHulls_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.orderedHulls_exact

/-- info: 'MonoidProduct.DyadicNode.orderedHulls_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.orderedHulls_strict

/-- info: 'MonoidProduct.DyadicNode.orderedHulls_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.orderedHulls_separated

/-- info: 'MonoidProduct.DyadicNode.hullCount_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.hullCount_eq_zero_iff

/-- info: 'MonoidProduct.DyadicNode.hullCount_pred_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.hullCount_pred_add_one

/-- info: 'MonoidProduct.DyadicNode.physicalHull_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalHull_eq

/-- info: 'MonoidProduct.DyadicNode.physicalFamily_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily_N

/-- info: 'MonoidProduct.DyadicNode.physicalHull_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalHull_minimal

/-- info: 'MonoidProduct.DyadicNode.physicalHull_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalHull_exact

/-- info: 'MonoidProduct.DyadicNode.physicalHull_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalHull_injective

/-- info: 'MonoidProduct.DyadicNode.physicalHull_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalHull_last

/-- info: 'MonoidProduct.DyadicNode.physicalHull_tail_hull_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalHull_tail_hull_free

/-- info: 'MonoidProduct.DyadicNode.physicalHull_prefix_hull_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalHull_prefix_hull_free

/-- info: 'MonoidProduct.DyadicNode.physicalHull_gap_hull_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalHull_gap_hull_free

/-- info: 'MonoidProduct.DyadicNode.physicalHull_gap_cover_unmarked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalHull_gap_cover_unmarked

/-- info: 'MonoidProduct.DyadicNode.physicalFamily_hullLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily_hullLength

/-- info: 'MonoidProduct.DyadicNode.physicalFamily_hullLength_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily_hullLength_ge_one

/-- info: 'MonoidProduct.DyadicNode.mem_physicalHull_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.mem_physicalHull_iff

/-- info: 'MonoidProduct.DyadicNode.physicalHull_positions_in_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalHull_positions_in_block

/-- info: 'MonoidProduct.DyadicNode.physicalFamily_blocks_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily_blocks_cover

/-- info: 'MonoidProduct.DyadicNode.physicalFamily_original_position_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily_original_position_unique

/-- info: 'MonoidProduct.DyadicNode.physicalFamily_blocks_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily_blocks_disjoint

/-- info: 'MonoidProduct.DyadicNode.physicalFamily_sum_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily_sum_mass

/-- info: 'MonoidProduct.DyadicNode.physicalFamily_support_length_le_two_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily_support_length_le_two_mass

/-- info: 'MonoidProduct.DyadicNode.physicalFamily_known_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily_known_context

/-- info: 'MonoidProduct.DyadicNode.physicalFamily_doubling_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily_doubling_radius

/-- info: 'MonoidProduct.DyadicNode.hullCount_pos_of_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.hullCount_pos_of_marked

/-- info: 'MonoidProduct.DyadicNode.minimalSaturated_count_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.minimalSaturated_count_eq_zero_iff

/-- info: 'MonoidProduct.DyadicNode.minimalSaturated_empty_top_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.minimalSaturated_empty_top_le

/-- info: 'MonoidProduct.DyadicNode.saturatedPhysicalFamily_hullLength_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.saturatedPhysicalFamily_hullLength_ge_one

/-- info: 'MonoidProduct.DyadicNode.saturatedPhysicalFamily_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.saturatedPhysicalFamily_exact

/-- info: 'MonoidProduct.DyadicNode.physicalFamily_bounded_doubling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily_bounded_doubling

/-- info: 'MonoidProduct.DyadicNode.saturatedPhysicalFamily_bounded_doubling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.saturatedPhysicalFamily_bounded_doubling

/-- info: 'MonoidProduct.DyadicNode.orderedHulls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.orderedHulls

/-- info: 'MonoidProduct.DyadicNode.physicalFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.physicalFamily

/-- info: 'MonoidProduct.DyadicNode.saturatedPhysicalFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.saturatedPhysicalFamily
