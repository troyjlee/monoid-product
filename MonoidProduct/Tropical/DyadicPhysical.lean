import MonoidProduct.Tropical.DyadicGaps
import MonoidProduct.Tropical.PhysicalBlocksLocator
import Mathlib.Data.Finset.Sort

set_option linter.style.header false

/-!
# Physical blocks from the intrinsic original dyadic hulls

The finite family below enumerates *all* intrinsic minimal marked nodes of the
fixed original tree, in increasing original left-endpoint order. Separation is
proved from dyadic minimality, not supplied as an extra hypothesis. A nonempty
family supplies the actual last hull required by `PhysicalBlocks.HullFamily`.
The empty family is handled separately, before constructing physical blocks.
-/

namespace MonoidProduct.DyadicNode

open scoped BigOperators

variable {L : ℕ}

/-- Two disjoint original dyadic intervals in increasing left-endpoint order
have separated endpoints, including adjacent intervals. -/
theorem hi_le_lo_of_disjoint {u v : DyadicNode L}
    (hd : Disjoint u.positions v.positions) (hlo : u.lo ≤ v.lo) : u.hi ≤ v.lo := by
  by_contra hn
  have hv : v.lo < 2 ^ L := v.lo_lt_hi.trans_le v.hi_le_length
  have hu : (⟨v.lo, hv⟩ : Fin (2 ^ L)) ∈ u.positions :=
    mem_positions_iff.mpr ⟨hlo, lt_of_not_ge hn⟩
  have hv' : (⟨v.lo, hv⟩ : Fin (2 ^ L)) ∈ v.positions :=
    mem_positions_iff.mpr ⟨le_rfl, v.lo_lt_hi⟩
  exact Finset.disjoint_left.mp hd hu hv'

/-- An intrinsic minimal hull is determined by its original left endpoint. -/
theorem Minimal.eq_of_lo_eq {S : DyadicNode L → Prop} {u v : DyadicNode L}
    (hu : Minimal S u) (hv : Minimal S v) (he : u.lo = v.lo) : u = v := by
  by_contra hn
  have hsep := hi_le_lo_of_disjoint (hu.disjoint hv hn) he.le
  have hlen := u.lo_lt_hi
  omega

/-- The finite type of all intrinsic minimal marked nodes, without any
chosen enumeration or recursive restriction of the original tree. -/
abbrev MinimalHull (S : DyadicNode L → Prop) := {u : DyadicNode L // Minimal S u}

/-- Intrinsic minimal hulls form a finite type because the original tree is finite. -/
noncomputable instance minimalHullFintype (S : DyadicNode L → Prop) :
    Fintype (MinimalHull S) := Fintype.ofFinite _

/-- Original left endpoints embed the intrinsic minimal hulls injectively. -/
theorem minimalHull_lo_injective (S : DyadicNode L → Prop) :
    Function.Injective (fun u : MinimalHull S => u.val.lo) := by
  intro u v he
  exact Subtype.ext (u.property.eq_of_lo_eq v.property he)

/-- The intrinsic hull order is the order of their original left endpoints. -/
noncomputable instance minimalHullLinearOrder (S : DyadicNode L → Prop) :
    LinearOrder (MinimalHull S) :=
  LinearOrder.lift' (fun u : MinimalHull S => u.val.lo) (minimalHull_lo_injective S)

/-- Number of all intrinsic minimal marked nodes in the original tree. -/
noncomputable def hullCount (S : DyadicNode L → Prop) : ℕ := Fintype.card (MinimalHull S)

/-- The canonical increasing enumeration of the entire intrinsic hull family. -/
noncomputable def orderedHulls (S : DyadicNode L → Prop) :
    Fin (hullCount S) ≃o MinimalHull S :=
  Fintype.orderIsoFinOfCardEq (MinimalHull S) rfl

/-- Every enumerated node really is an intrinsic minimal hull. -/
theorem orderedHulls_minimal (S : DyadicNode L → Prop) (i : Fin (hullCount S)) :
    Minimal S (orderedHulls S i).val := (orderedHulls S i).property

/-- The enumeration contains every intrinsic minimal hull exactly once. -/
theorem orderedHulls_exact (S : DyadicNode L → Prop) (u : DyadicNode L) :
    Minimal S u ↔ ∃! i : Fin (hullCount S), (orderedHulls S i).val = u := by
  constructor
  · intro hu
    obtain ⟨i, hi⟩ := (orderedHulls S).surjective ⟨u, hu⟩
    refine ⟨i, congrArg Subtype.val hi, ?_⟩
    intro j hj
    apply (orderedHulls S).injective
    exact (Subtype.ext hj).trans hi.symm
  · rintro ⟨i, hi, _⟩
    exact hi ▸ orderedHulls_minimal S i

/-- Enumeration indices strictly increase the original left endpoint. -/
theorem orderedHulls_strict (S : DyadicNode L → Prop) :
    StrictMono (fun i : Fin (hullCount S) => (orderedHulls S i).val.lo) :=
  (orderedHulls S).strictMono

/-- All earlier enumerated hulls end before every later hull starts. -/
theorem orderedHulls_separated (S : DyadicNode L → Prop)
    {i j : Fin (hullCount S)} (hij : i < j) :
    (orderedHulls S i).val.hi ≤ (orderedHulls S j).val.lo := by
  have hne : (orderedHulls S i).val ≠ (orderedHulls S j).val := by
    intro he
    exact (ne_of_lt hij) ((orderedHulls S).injective (Subtype.ext he))
  exact hi_le_lo_of_disjoint
    ((orderedHulls_minimal S i).disjoint (orderedHulls_minimal S j) hne)
    (orderedHulls_strict S hij).le

/-- For an ancestor-hereditary marking, the intrinsic hull family is empty
exactly when the actual original root is unmarked. -/
theorem hullCount_eq_zero_iff {S : DyadicNode L → Prop} (hmono : Hereditary S) :
    hullCount S = 0 ↔ ¬ S (root L) := by
  rw [hullCount, Fintype.card_eq_zero_iff]
  constructor
  · intro h hs
    obtain ⟨u, _, hu⟩ := exists_minimal_below S (root L) hs
    exact h.false ⟨u, hu⟩
  · intro hs
    exact ⟨fun u => hs (hmono u.val.below_root u.property.1)⟩

/-- A nonempty intrinsic family has precisely a predecessor number of unknown
hulls followed by one actual last hull; this identity is not assumed. -/
theorem hullCount_pred_add_one {S : DyadicNode L → Prop} (h : 0 < hullCount S) :
    hullCount S - 1 + 1 = hullCount S := by omega

/-- Extend the finite ordered enumeration to natural indices by repeating the
actual final hull outside its valid range. No extra hull is introduced. -/
noncomputable def physicalHull (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    (i : ℕ) : DyadicNode L :=
  (orderedHulls S ⟨min i (hullCount S - 1), by omega⟩).val

/-- On every valid index, the natural-indexed hull is the exact ordered node. -/
theorem physicalHull_eq (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    {i : ℕ} (hi : i < hullCount S) :
    physicalHull S h i = (orderedHulls S ⟨i, hi⟩).val := by
  simp only [physicalHull, min_eq_left (by omega : i ≤ hullCount S - 1)]

/-- The actual ordered original hulls instantiate the physical interval model.
Its total length is the original `2^L`, and its known last context is the final
intrinsic hull rather than an inserted or assumed delimiter. -/
noncomputable def physicalFamily (S : DyadicNode L → Prop) (h : 0 < hullCount S) :
    Tropical.PhysicalBlocks.HullFamily (hullCount S - 1) where
  N := (2 ^ L : ℕ)
  left i := (physicalHull S h i).lo
  right i := (physicalHull S h i).hi
  left_nonneg i _ := Nat.cast_nonneg _
  nonempty i _ := by exact_mod_cast (physicalHull S h i).lo_lt_hi
  right_le i _ := by exact_mod_cast (physicalHull S h i).hi_le_length
  separated i j hij hj := by
    have hi' : i < hullCount S := by omega
    have hj' : j < hullCount S := by omega
    have hsep := orderedHulls_separated S (i := ⟨i, hi'⟩) (j := ⟨j, hj'⟩) hij
    rw [physicalHull_eq S h hi', physicalHull_eq S h hj']
    exact_mod_cast hsep

/-- The physical family's ambient length is exactly the original padded word
length, with no deletion or renumbering. -/
@[simp] theorem physicalFamily_N (S : DyadicNode L → Prop) (h : 0 < hullCount S) :
    (physicalFamily S h).N = (2 ^ L : ℕ) := rfl

/-- Every natural-indexed hull is an actual intrinsic minimal marked node. -/
theorem physicalHull_minimal (S : DyadicNode L → Prop) (h : 0 < hullCount S) (i : ℕ) :
    Minimal S (physicalHull S h i) :=
  (orderedHulls S _).property

/-- On valid indices, the physical sources enumerate all minimal hulls exactly
once, not merely some chosen disjoint subfamily. -/
theorem physicalHull_exact (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    (u : DyadicNode L) :
    Minimal S u ↔ ∃! i : Fin (hullCount S), physicalHull S h i = u := by
  simpa only [physicalHull_eq S h (Fin.isLt _)] using orderedHulls_exact S u

/-- No two distinct valid physical hull indices represent the same original node. -/
theorem physicalHull_injective (S : DyadicNode L → Prop) (h : 0 < hullCount S) :
    Function.Injective (fun i : Fin (hullCount S) => physicalHull S h i) := by
  intro i j he
  change physicalHull S h i = physicalHull S h j at he
  rw [physicalHull_eq S h i.isLt, physicalHull_eq S h j.isLt] at he
  exact (orderedHulls S).injective (Subtype.ext he)

/-- The final enumerated hull is the actual rightmost intrinsic minimal hull:
every other hull ends at or before its start. -/
theorem physicalHull_last (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    {u : DyadicNode L} (hu : Minimal S u) :
    u = physicalHull S h (hullCount S - 1) ∨
      u.hi ≤ (physicalHull S h (hullCount S - 1)).lo := by
  obtain ⟨i, hi, _⟩ := (physicalHull_exact S h u).mp hu
  by_cases he : i.val = hullCount S - 1
  · exact Or.inl (hi.symm.trans (congrArg (physicalHull S h) he))
  · right
    rw [← hi, physicalHull_eq S h i.isLt,
      physicalHull_eq S h (by omega : hullCount S - 1 < hullCount S)]
    exact orderedHulls_separated S (show i < ⟨hullCount S - 1, by omega⟩ by
      change i.val < hullCount S - 1
      have := i.isLt
      omega)

/-- The following original-position tail contains no full intrinsic hull. -/
theorem physicalHull_tail_hull_free (S : DyadicNode L → Prop) (h : 0 < hullCount S) :
    ¬ ∃ u, Minimal S u ∧
      u.positions ⊆ window L (physicalHull S h (hullCount S - 1)).hi (2 ^ L) := by
  rintro ⟨u, hu, hsub⟩
  have hbounds := (positions_subset_window_iff _ _ _).mp hsub
  have hpos := u.lo_lt_hi
  have hlast := (physicalHull S h (hullCount S - 1)).lo_lt_hi
  rcases physicalHull_last S h hu with rfl | hsep <;> omega

/-- The original prefix before the first enumerated hull contains no full
intrinsic hull. -/
theorem physicalHull_prefix_hull_free (S : DyadicNode L → Prop) (h : 0 < hullCount S) :
    ¬ ∃ u, Minimal S u ∧ u.positions ⊆ window L 0 (physicalHull S h 0).lo := by
  rintro ⟨u, hu, hsub⟩
  obtain ⟨j, hj, _⟩ := (physicalHull_exact S h u).mp hu
  have hb := (positions_subset_window_iff _ _ _).mp hsub
  have hmono := (orderedHulls_strict S).monotone (show (⟨0, h⟩ : Fin (hullCount S)) ≤ j
    from Nat.zero_le j.val)
  rw [← hj, physicalHull_eq S h j.isLt] at hb
  rw [physicalHull_eq S h h] at hb
  simp only [Fin.eta] at hb
  have hlen := (orderedHulls S j).val.lo_lt_hi
  omega

/-- Consecutive members of the constructed enumeration have a genuinely
hull-free intervening original-position gap. -/
theorem physicalHull_gap_hull_free (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    {i : ℕ} (hi : i + 1 < hullCount S) :
    ¬ ∃ u, Minimal S u ∧ u.positions ⊆
      window L (physicalHull S h i).hi (physicalHull S h (i + 1)).lo := by
  rintro ⟨u, hu, hsub⟩
  obtain ⟨j, hj, _⟩ := (physicalHull_exact S h u).mp hu
  have hb := (positions_subset_window_iff _ _ _).mp hsub
  have hi' : i < hullCount S := by omega
  rw [← hj, physicalHull_eq S h j.isLt, physicalHull_eq S h hi',
    physicalHull_eq S h hi] at hb
  simp only [Fin.eta] at hb
  by_cases hji : j.val ≤ i
  · have hm := (orderedHulls_strict S).monotone
      (show j ≤ (⟨i, hi'⟩ : Fin (hullCount S)) from hji)
    have hlen := (orderedHulls S ⟨i, hi'⟩).val.lo_lt_hi
    omega
  · have hm := (orderedHulls_strict S).monotone
      (show (⟨i + 1, hi⟩ : Fin (hullCount S)) ≤ j from by
        change i + 1 ≤ j.val
        omega)
    have hlen := (orderedHulls S j).val.lo_lt_hi
    omega

/-- Every tile in the actual public maximal cover of an intervening gap is
unmarked. The cover is the existing fixed-original-tree construction. -/
theorem physicalHull_gap_cover_unmarked (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    {i : ℕ} (hi : i + 1 < hullCount S) :
    ∀ v ∈ maximalCover
      (window L (physicalHull S h i).hi (physicalHull S h (i + 1)).lo), ¬ S v :=
  maximalCover_unmarked_of_no_minimal _ (physicalHull_gap_hull_free S h hi)

/-- Boundary-coordinate hull length equals its number of original positions. -/
theorem physicalFamily_hullLength (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    (i : ℕ) :
    (physicalFamily S h).hullLength i = (2 ^ (physicalHull S h i).height : ℕ) := by
  simp only [Tropical.PhysicalBlocks.HullFamily.hullLength, physicalFamily, hi, lo,
    Nat.add_mul, one_mul, Nat.cast_add]
  ring

/-- Actual original dyadic hulls have unit length without an extra lattice
hypothesis. This supplies the physical locator's small-mass bound. -/
theorem physicalFamily_hullLength_ge_one (S : DyadicNode L → Prop)
    (h : 0 < hullCount S) (i : ℕ) : 1 ≤ (physicalFamily S h).hullLength i := by
  rw [physicalFamily_hullLength]
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (ne_of_gt
    (Nat.two_pow_pos (physicalHull S h i).height)))

/-- Each original node address `j` corresponds exactly to physical boundary
coordinate `j+1` inside the same actual hull. -/
theorem mem_physicalHull_iff (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    (i : ℕ) (j : Fin (2 ^ L)) :
    j ∈ (physicalHull S h i).positions ↔
      ((j.val + 1 : ℕ) : ℝ) ∈
        Set.Ioc ((physicalFamily S h).left i) ((physicalFamily S h).right i) := by
  rw [mem_positions_iff]
  change _ ↔ ((physicalHull S h i).lo : ℝ) < ((j.val + 1 : ℕ) : ℝ) ∧
    ((j.val + 1 : ℕ) : ℝ) ≤ (physicalHull S h i).hi
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor <;> exact_mod_cast (by omega)
  · rintro ⟨hlo, hhi⟩
    have hl : (physicalHull S h i).lo < j.val + 1 := by exact_mod_cast hlo
    have hr : j.val + 1 ≤ (physicalHull S h i).hi := by exact_mod_cast hhi
    constructor <;> omega

/-- Every original position of a hull is in its own represented physical block. -/
theorem physicalHull_positions_in_block (S : DyadicNode L → Prop)
    (h : 0 < hullCount S) {i : ℕ} (hi : i < hullCount S)
    {j : Fin (2 ^ L)} (hj : j ∈ (physicalHull S h i).positions) :
    ((j.val + 1 : ℕ) : ℝ) ∈ (physicalFamily S h).physicalBlock i :=
  (physicalFamily S h).hull_subset_physicalBlock (by omega)
    ((mem_physicalHull_iff S h i j).mp hj)

/-- The constructed physical blocks cover exactly the original word interval,
with the full original length and the actual intrinsic hull count. -/
theorem physicalFamily_blocks_cover (S : DyadicNode L → Prop) (h : 0 < hullCount S)
    {p : ℝ} :
    (∃ i < hullCount S, p ∈ (physicalFamily S h).physicalBlock i) ↔
      p ∈ Set.Ioc 0 ((2 ^ L : ℕ) : ℝ) := by
  constructor
  · rintro ⟨i, hi, hp⟩
    exact (physicalFamily S h).physicalBlocks_cover.mp ⟨i, by omega, hp⟩
  · intro hp
    obtain ⟨i, hi, hip⟩ := (physicalFamily S h).physicalBlocks_cover.mpr hp
    exact ⟨i, by omega, hip⟩

/-- Physical blocks constructed from the intrinsic hulls partition every
original letter address, with existence and uniqueness. -/
theorem physicalFamily_original_position_unique (S : DyadicNode L → Prop)
    (h : 0 < hullCount S) (j : Fin (2 ^ L)) :
    ∃! i : Fin (hullCount S - 1 + 1),
      ((j.val + 1 : ℕ) : ℝ) ∈ (physicalFamily S h).physicalBlock i :=
  (physicalFamily S h).original_position_unique (2 ^ L) rfl j

/-- Different represented physical blocks are disjoint original subwords. -/
theorem physicalFamily_blocks_disjoint (S : DyadicNode L → Prop)
    (h : 0 < hullCount S) {i j : ℕ} (hi : i < hullCount S) (hj : j < hullCount S)
    (hne : i ≠ j) :
    Disjoint ((physicalFamily S h).physicalBlock i) ((physicalFamily S h).physicalBlock j) :=
  (physicalFamily S h).physicalBlocks_disjoint (by omega) (by omega) hne

/-- Midpoint masses of the actual intrinsic family sum to the original word
length, including the known-right-context sentinel. -/
theorem physicalFamily_sum_mass (S : DyadicNode L → Prop) (h : 0 < hullCount S) :
    ∑ i ∈ Finset.range (hullCount S), (physicalFamily S h).mass i = (2 ^ L : ℕ) := by
  simpa only [hullCount_pred_add_one h, physicalFamily_N] using
    (physicalFamily S h).sum_mass

/-- Full boundary-validation supports obey the twice-mass bound for the
constructed intrinsic family, including the first and final blocks. -/
theorem physicalFamily_support_length_le_two_mass (S : DyadicNode L → Prop)
    (h : 0 < hullCount S) {i : ℕ} (hi : i < hullCount S) :
    (physicalFamily S h).physicalCut (i + 1) - (physicalFamily S h).supportLeft i ≤
      2 * (physicalFamily S h).mass i :=
  (physicalFamily S h).support_length_le_two_mass (by omega)

/-- The actual final hull together with its whole following tail is literally
included in the final physical block; no right context is invented. -/
theorem physicalFamily_known_context (S : DyadicNode L → Prop) (h : 0 < hullCount S) :
    Set.Ioc ((physicalHull S h (hullCount S - 1)).lo : ℝ) (2 ^ L : ℕ) ⊆
      (physicalFamily S h).physicalBlock (hullCount S - 1) :=
  (physicalFamily S h).known_context_subset_last

/-- For the constructed original-position family, geometric doubling obtains
true nearest brackets by radius at most four times the containing block mass.
This is a geometric guarantee, not a quantum search-cost theorem. -/
theorem physicalFamily_doubling_radius (S : DyadicNode L → Prop)
    (h : 0 < hullCount S) {p : ℝ} {i : ℕ} (hi : i < hullCount S)
    (hp : p ∈ (physicalFamily S h).logicalBlock i) :
    ∃ t : ℕ, (physicalFamily S h).mass i ≤ (2 : ℝ) ^ t ∧
      (2 : ℝ) ^ t ≤ 4 * (physicalFamily S h).mass i ∧
      (physicalFamily S h).NearestBrackets p ((2 : ℝ) ^ t) i (i + 1) :=
  (physicalFamily S h).doubling_radius_suffices_unit_hull (by omega) hp
    (physicalFamily_hullLength_ge_one S h i)

/-- Any actual marked node forces a nonempty intrinsic minimal-hull family.
No heredity assumption is needed for this existence direction. -/
theorem hullCount_pos_of_marked {S : DyadicNode L → Prop} {u : DyadicNode L} (hu : S u) :
    0 < hullCount S := by
  obtain ⟨v, _, hv⟩ := exists_minimal_below S u hu
  have : Nonempty (MinimalHull S) := ⟨⟨v, hv⟩⟩
  exact Fintype.card_pos

section Saturation

variable {σ : Type} [Fintype σ] [DecidableEq σ] {k : ℕ}

/-- For actual pure products, an empty original minimal-saturated family is
exactly the unsaturated-root case. This case has no artificial final hull. -/
theorem minimalSaturated_count_eq_zero_iff {letter : σ → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (x : Fin (2 ^ L) → σ) (τ : ℝ) :
    hullCount (Saturated letter x τ) = 0 ↔ ¬ Saturated letter x τ (root L) :=
  hullCount_eq_zero_iff (saturated_hereditary hL x τ)

/-- In the empty-family branch, the actual pure original root has top entry
at most the threshold. No placeholder right-context hull is required. -/
theorem minimalSaturated_empty_top_le {letter : σ → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (x : Fin (2 ^ L) → σ) (τ : ℝ)
    (hempty : hullCount (Saturated letter x τ) = 0) :
    product letter x (root L) 0 (Fin.last (k + 3)) ≤ (τ : Trop) :=
  unsaturated_top_le hL x τ (root L)
    ((minimalSaturated_count_eq_zero_iff hL x τ).mp hempty)

/-- The physical block family of *all* original minimal saturated hulls,
constructed directly from a saturated original root. Purity is not needed to
construct it; purity is used for the separate empty/unsaturated equivalence. -/
noncomputable def saturatedPhysicalFamily (letter : σ → TMat (k + 4))
    (x : Fin (2 ^ L) → σ) (τ : ℝ) (hroot : Saturated letter x τ (root L)) :
    Tropical.PhysicalBlocks.HullFamily (hullCount (Saturated letter x τ) - 1) :=
  physicalFamily (Saturated letter x τ) (hullCount_pos_of_marked hroot)

/-- The actual saturation specialization supplies the unit-hull hypothesis
required by the existing physical locator, with no assumed geometry. -/
theorem saturatedPhysicalFamily_hullLength_ge_one (letter : σ → TMat (k + 4))
    (x : Fin (2 ^ L) → σ) (τ : ℝ) (hroot : Saturated letter x τ (root L)) (i : ℕ) :
    1 ≤ (saturatedPhysicalFamily letter x τ hroot).hullLength i :=
  physicalFamily_hullLength_ge_one _ _ _

/-- Every actual intrinsic minimal saturated hull is represented exactly once
by the physical sources of the root-saturated branch. -/
theorem saturatedPhysicalFamily_exact (letter : σ → TMat (k + 4))
    (x : Fin (2 ^ L) → σ) (τ : ℝ) (hroot : Saturated letter x τ (root L))
    (u : DyadicNode L) :
    MinimalSaturated letter x τ u ↔
      ∃! i : Fin (hullCount (Saturated letter x τ)),
        physicalHull (Saturated letter x τ) (hullCount_pos_of_marked hroot) i = u :=
  physicalHull_exact _ _ _

end Saturation

end MonoidProduct.DyadicNode
