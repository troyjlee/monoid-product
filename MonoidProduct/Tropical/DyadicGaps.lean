import MonoidProduct.Tropical.DyadicHulls
import MonoidProduct.Tropical.DyadicGapsBounds

set_option linter.style.header false

/-!
# Maximal covers in the fixed original dyadic tree

The cover is constructed from all bounded original dyadic nodes contained in
its public window. It is not a cover chosen after deleting or renumbering
positions. Structural detection below concerns a predicate on actual nodes;
no quantum detector or query-cost witness is constructed in this file.
-/

namespace MonoidProduct
namespace DyadicNode

open scoped BigOperators

variable {L : ℕ}

/-- There are finitely many bounded nodes in the original dyadic tree. -/
noncomputable instance : Fintype (DyadicNode L) := by
  let f : DyadicNode L → Fin (L + 1) × Fin (2 ^ L) := fun u =>
    (⟨u.height, Nat.lt_succ_of_le u.height_le⟩,
     ⟨u.prefix, u.prefix_lt.trans_le
       (Nat.pow_le_pow_right (by decide) (Nat.sub_le L u.height))⟩)
  exact Fintype.ofInjective f (by
    intro u v he
    apply DyadicNode.ext
    · exact congrArg (fun t => t.1.val) he
    · exact congrArg (fun t => t.2.val) he)

/-- The half-open left endpoint of a node in original coordinates. -/
def lo (u : DyadicNode L) : ℕ := u.prefix * 2 ^ u.height

/-- The half-open right endpoint of a node in original coordinates. -/
def hi (u : DyadicNode L) : ℕ := (u.prefix + 1) * 2 ^ u.height

/-- Every bounded dyadic node has a strictly positive interval length. -/
theorem lo_lt_hi (u : DyadicNode L) : u.lo < u.hi := by
  simp only [lo, hi, Nat.add_mul, one_mul]
  exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)

/-- A bounded node ends within the original word. -/
theorem hi_le_length (u : DyadicNode L) : u.hi ≤ 2 ^ L := by
  have hpow : 2 ^ (L - u.height) * 2 ^ u.height = 2 ^ L := by
    rw [← pow_add, Nat.sub_add_cancel u.height_le]
  rw [hi, ← hpow]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt u.prefix_lt)

/-- Node membership is membership in its half-open interval of original positions. -/
theorem mem_positions_iff {u : DyadicNode L} {i : Fin (2 ^ L)} :
    i ∈ u.positions ↔ u.lo ≤ i.val ∧ i.val < u.hi := by
  change i ∈ nodeSet L u.height u.prefix ↔ _
  rw [mem_nodeSet]
  have hp := Nat.two_pow_pos u.height
  constructor
  · intro he
    have hdiv := Nat.div_add_mod i.val (2 ^ u.height)
    have hmod := Nat.mod_lt i.val hp
    rw [he, Nat.mul_comm (2 ^ u.height) u.prefix] at hdiv
    simp only [lo, hi, Nat.add_mul, one_mul]
    constructor <;> omega
  · rintro ⟨hl, hr⟩
    dsimp [lo, hi] at hl hr
    apply Nat.le_antisymm
    · have := (Nat.div_lt_iff_lt_mul hp).mpr hr
      omega
    · exact (Nat.le_div_iff_mul_le hp).mpr hl

/-- The natural-number coordinates of a node form its full half-open interval. -/
theorem image_positions (u : DyadicNode L) :
    u.positions.image Fin.val = Finset.Ico u.lo u.hi := by
  ext i
  simp only [Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact mem_positions_iff.mp hj
  · rintro ⟨hl, hr⟩
    exact ⟨⟨i, hr.trans_le u.hi_le_length⟩, mem_positions_iff.mpr ⟨hl, hr⟩, rfl⟩

/-- Bounded dyadic nodes have their full advertised length. -/
theorem card_positions (u : DyadicNode L) : u.positions.card = 2 ^ u.height := by
  have he := Finset.card_image_of_injective u.positions Fin.val_injective
  rw [u.image_positions, Nat.card_Ico] at he
  rw [← he, hi, lo, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]

/-- A public contiguous window in the original coordinates. -/
def window (L a b : ℕ) : Finset (Fin (2 ^ L)) :=
  Finset.univ.filter fun i => a ≤ i.val ∧ i.val < b

/-- Window membership is exactly the pair of half-open endpoint inequalities. -/
@[simp] theorem mem_window {a b : ℕ} {i : Fin (2 ^ L)} :
    i ∈ window L a b ↔ a ≤ i.val ∧ i.val < b := by simp [window]

/-- A node is contained in a window exactly when both interval endpoints fit. -/
theorem positions_subset_window_iff (u : DyadicNode L) (a b : ℕ) :
    u.positions ⊆ window L a b ↔ a ≤ u.lo ∧ u.hi ≤ b := by
  constructor
  · intro hu
    have hl : u.lo < 2 ^ L := u.lo_lt_hi.trans_le u.hi_le_length
    have hlast : u.hi - 1 < u.hi := by have := u.lo_lt_hi; omega
    have hfirst := hu (mem_positions_iff.mpr
      ⟨le_rfl, u.lo_lt_hi⟩ : (⟨u.lo, hl⟩ : Fin (2 ^ L)) ∈ u.positions)
    have hlastmem := hu (mem_positions_iff.mpr
      ⟨by change u.lo ≤ u.hi - 1; have := u.lo_lt_hi; omega, hlast⟩ :
        (⟨u.hi - 1, hlast.trans_le u.hi_le_length⟩ : Fin (2 ^ L)) ∈ u.positions)
    rw [mem_window] at hfirst hlastmem
    change a ≤ u.lo ∧ u.lo < b at hfirst
    change a ≤ u.hi - 1 ∧ u.hi - 1 < b at hlastmem
    exact ⟨hfirst.1, by have := u.lo_lt_hi; omega⟩
  · rintro ⟨ha, hb⟩ i hi
    have hi' := mem_positions_iff.mp hi
    exact mem_window.mpr ⟨ha.trans hi'.1, hi'.2.trans_le hb⟩

/-- Maximality is in the fixed original tree, including all its ancestors. -/
def MaximalIn (W : Finset (Fin (2 ^ L))) (u : DyadicNode L) : Prop :=
  u.positions ⊆ W ∧ ∀ v, u.Below v → v.positions ⊆ W → v = u

/-- The genuine maximal-node cover of a public set. For a window its geometric
    cost is bounded below; the construction itself works for every public set. -/
noncomputable def maximalCover (W : Finset (Fin (2 ^ L))) : Finset (DyadicNode L) :=
  by
  classical
  exact Finset.univ.filter (MaximalIn W)

/-- The constructed cover consists exactly of the maximal contained nodes. -/
@[simp] theorem mem_maximalCover {W : Finset (Fin (2 ^ L))} {u : DyadicNode L} :
    u ∈ maximalCover W ↔ MaximalIn W u := by
  classical
  simp [maximalCover]

/-- Every contained dyadic node extends to a node of the maximal cover. -/
theorem exists_maximal_above (W : Finset (Fin (2 ^ L)))
    (u : DyadicNode L) (hu : u.positions ⊆ W) :
    ∃ v ∈ maximalCover W, u.Below v := by
  classical
  let A := Finset.univ.filter fun v : DyadicNode L => u.Below v ∧ v.positions ⊆ W
  have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Below.refl u, hu⟩
  obtain ⟨v, hvA, hvmax⟩ := A.exists_max_image height ⟨u, huA⟩
  have hv := (Finset.mem_filter.mp hvA).2
  refine ⟨v, mem_maximalCover.mpr ⟨hv.2, ?_⟩, hv.1⟩
  intro w hvw hw
  have hwA : w ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1.trans hvw, hw⟩
  exact (eq_of_below_of_height_eq hvw (Nat.le_antisymm hvw.1 (hvmax w hwA))).symm

/-- An original-position leaf. -/
def leaf (i : Fin (2 ^ L)) : DyadicNode L :=
  ⟨0, i.val, Nat.zero_le _, by simp⟩

/-- An original-position leaf contains exactly its named position. -/
@[simp] theorem positions_leaf (i : Fin (2 ^ L)) : (leaf i).positions = {i} :=
  nodeSet_zero_of_lt i.isLt

/-- The maximal cover really covers every original position of the public set. -/
theorem biUnion_maximalCover (W : Finset (Fin (2 ^ L))) :
    (maximalCover W).biUnion positions = W := by
  classical
  ext i
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨u, hu, hi⟩
    exact (mem_maximalCover.mp hu).1 hi
  · intro hi
    have hleaf : (leaf i).positions ⊆ W := by simp [hi]
    obtain ⟨u, hu, hbelow⟩ := exists_maximal_above W (leaf i) hleaf
    exact ⟨u, hu, hbelow.2 (by simp)⟩

/-- Distinct nodes in the constructed maximal cover are disjoint. -/
theorem maximalCover_pairwise_disjoint (W : Finset (Fin (2 ^ L))) :
    (maximalCover W : Set (DyadicNode L)).Pairwise
      (fun u v => Disjoint u.positions v.positions) := by
  intro u hu v hv hne
  have hu' := mem_maximalCover.mp hu
  have hv' := mem_maximalCover.mp hv
  rcases disjoint_or_below u v with hd | huv | hvu
  · exact hd
  · exact (hne (hu'.2 v huv hv'.1).symm).elim
  · exact (hne (hv'.2 u hvu hu'.1)).elim

/-- Purely structural window detection: a window contains an intrinsic minimal
    marked node iff one of its actual maximal-cover nodes is marked. -/
theorem window_contains_minimal_iff_cover {S : DyadicNode L → Prop}
    (hmono : Hereditary S) (W : Finset (Fin (2 ^ L))) :
    (∃ u, Minimal S u ∧ u.positions ⊆ W) ↔
      ∃ v ∈ maximalCover W, S v := by
  constructor
  · rintro ⟨u, hu, hW⟩
    obtain ⟨v, hv, huv⟩ := exists_maximal_above W u hW
    exact ⟨v, hv, hmono huv hu.1⟩
  · rintro ⟨v, hv, hs⟩
    obtain ⟨u, huv, hu⟩ := exists_minimal_below S v hs
    exact ⟨u, hu, huv.2.trans (mem_maximalCover.mp hv).1⟩

/-- If a gap contains no full minimal marked hull, every tile of its constructed
    maximal cover is unmarked. This direction does not need heredity. -/
theorem maximalCover_unmarked_of_no_minimal {S : DyadicNode L → Prop}
    (W : Finset (Fin (2 ^ L)))
    (hgap : ¬ ∃ u, Minimal S u ∧ u.positions ⊆ W) :
    ∀ v ∈ maximalCover W, ¬ S v := by
  intro v hv hs
  obtain ⟨u, huv, hu⟩ := exists_minimal_below S v hs
  exact hgap ⟨u, hu, huv.2.trans (mem_maximalCover.mp hv).1⟩

/-- The original parent of a non-root node. -/
def parent (u : DyadicNode L) (h : u.height < L) : DyadicNode L where
  height := u.height + 1
  «prefix» := u.prefix / 2
  height_le := h
  prefix_lt := by
    have he : L - u.height = (L - (u.height + 1)) + 1 := by omega
    have hp := u.prefix_lt
    rw [he, pow_succ] at hp
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hp

/-- Every non-root node lies below its original dyadic parent. -/
theorem below_parent (u : DyadicNode L) (h : u.height < L) :
    u.Below (u.parent h) := by
  refine ⟨Nat.le_succ _, ?_⟩
  intro i hi
  change i ∈ nodeSet L u.height u.prefix at hi
  change i ∈ nodeSet L (u.height + 1) (u.prefix / 2)
  rw [mem_nodeSet] at hi ⊢
  rw [pow_succ, ← Nat.div_div_eq_div_mul, hi]

/-- Three equal-sized contained nodes in increasing original order cannot all
    be maximal: the middle one's parent is contained in the same window. -/
theorem not_three_maximal (a b : ℕ) {u v w : DyadicNode L}
    (hu : MaximalIn (window L a b) u)
    (hv : MaximalIn (window L a b) v)
    (hw : MaximalIn (window L a b) w)
    (huv : u.height = v.height) (hwv : w.height = v.height)
    (hp : u.prefix < v.prefix) (hq : v.prefix < w.prefix) : False := by
  have hnroot : v.height < L := by
    have hvL := v.height_le
    by_contra hn
    have he : v.height = L := by omega
    have hbound := v.prefix_lt
    rw [he, Nat.sub_self, pow_zero] at hbound
    omega
  have hleft := (positions_subset_window_iff u a b).mp hu.1
  have hright := (positions_subset_window_iff w a b).mp hw.1
  have hdiv := Nat.mod_add_div v.prefix 2
  have hmod := Nat.mod_lt v.prefix (by decide : 0 < 2)
  have hlow : u.prefix ≤ v.prefix / 2 * 2 := by omega
  have hhigh : (v.prefix / 2 + 1) * 2 ≤ w.prefix + 1 := by omega
  have hlo : u.lo ≤ (v.parent hnroot).lo := by
    simp only [lo, parent, huv, pow_succ]
    calc
      u.prefix * 2 ^ v.height ≤ (v.prefix / 2 * 2) * 2 ^ v.height :=
        Nat.mul_le_mul_right _ hlow
      _ = v.prefix / 2 * (2 ^ v.height * 2) := by ring
  have hhi : (v.parent hnroot).hi ≤ w.hi := by
    simp only [hi, parent, hwv, pow_succ]
    calc
      (v.prefix / 2 + 1) * (2 ^ v.height * 2) =
          ((v.prefix / 2 + 1) * 2) * 2 ^ v.height := by ring
      _ ≤ (w.prefix + 1) * 2 ^ v.height := Nat.mul_le_mul_right _ hhigh
  have hpar : (v.parent hnroot).positions ⊆ window L a b :=
    (positions_subset_window_iff _ a b).mpr ⟨hleft.1.trans hlo, hhi.trans hright.2⟩
  have he := congrArg height (hv.2 (v.parent hnroot) (v.below_parent hnroot) hpar)
  change v.height + 1 = v.height at he
  omega

/-- A contiguous window has at most two maximal dyadic tiles of each length.
    This is proved for the constructed cover, not assumed as input. -/
theorem maximalCover_count_height_le_two (a b j : ℕ) :
    ((maximalCover (window L a b)).filter fun u => u.height = j).card ≤ 2 := by
  classical
  let T := (maximalCover (window L a b)).filter fun u => u.height = j
  by_cases hT : T.Nonempty
  · obtain ⟨u, hu, humin⟩ := T.exists_min_image (fun v => v.prefix) hT
    obtain ⟨w, hw, hwmax⟩ := T.exists_max_image (fun v => v.prefix) hT
    have ht : ∀ v ∈ T, v = u ∨ v = w := by
      intro v hv
      have hu' := Finset.mem_filter.mp hu
      have hv' := Finset.mem_filter.mp hv
      have hw' := Finset.mem_filter.mp hw
      have huv : u.height = v.height := hu'.2.trans hv'.2.symm
      have hwv : w.height = v.height := hw'.2.trans hv'.2.symm
      have hp := humin v hv
      have hq := hwmax v hv
      by_cases he : v.prefix = u.prefix
      · exact Or.inl (DyadicNode.ext huv.symm he)
      by_cases he' : v.prefix = w.prefix
      · exact Or.inr (DyadicNode.ext hwv.symm he')
      exact (not_three_maximal a b (mem_maximalCover.mp hu'.1)
        (mem_maximalCover.mp hv'.1) (mem_maximalCover.mp hw'.1) huv hwv
        (by omega) (by omega)).elim
    have hsub : T ⊆ {u, w} := by
      intro v hv
      simpa only [Finset.mem_insert, Finset.mem_singleton] using ht v hv
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    change T.card ≤ 2
    rw [he]
    simp

/-- The paper's gap/window square-root estimate with an explicit universal
    constant, for the genuine maximal dyadic cover of the original positions. -/
theorem maximalCover_sum_sqrt_le (a b : ℕ) :
    (∑ u ∈ maximalCover (window L a b), Real.sqrt (u.positions.card : ℝ)) ≤
      8 * Real.sqrt ((window L a b).card : ℝ) := by
  simp_rw [card_positions, Nat.cast_pow, Nat.cast_ofNat]
  apply sum_sqrt_dyadic_lengths_le
  · exact maximalCover_count_height_le_two a b
  · intro u hu
    rw [← card_positions]
    exact Finset.card_le_card (mem_maximalCover.mp hu).1

/-- For an in-bounds right endpoint, the public window has the ordinary
    half-open interval length. This includes empty and reversed intervals. -/
theorem card_window (a b : ℕ) (hb : b ≤ 2 ^ L) :
    (window L a b).card = b - a := by
  have himage : (window L a b).image Fin.val = Finset.Ico a b := by
    ext i
    simp only [Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact mem_window.mp hj
    · rintro ⟨ha, hi⟩
      exact ⟨⟨i, hi.trans_le hb⟩, mem_window.mpr ⟨ha, hi⟩, rfl⟩
  have he := Finset.card_image_of_injective (window L a b) Fin.val_injective
  rw [himage, Nat.card_Ico] at he
  exact he.symm

/-- Explicit `8 √(b-a)` form of the original-window cover estimate. -/
theorem maximalCover_sum_sqrt_length_le (a b : ℕ) (hb : b ≤ 2 ^ L) :
    (∑ u ∈ maximalCover (window L a b), Real.sqrt (u.positions.card : ℝ)) ≤
      8 * Real.sqrt ((b - a : ℕ) : ℝ) := by
  simpa only [card_window a b hb] using maximalCover_sum_sqrt_le (L := L) a b

section Saturation

variable {σ : Type} [Fintype σ] [DecidableEq σ] {k : ℕ}

/-- The paper's window predicate, specialized to strict saturation of actual
    original pure products. This is the logical detection equivalence, not a
    quantum query implementation or a paid detector theorem. -/
theorem window_contains_minimalSaturated_iff_cover
    {letter : σ → TMat (k + 4)} (hL : ∀ c, IsPure (letter c))
    (x : Fin (2 ^ L) → σ) (τ : ℝ) (a b : ℕ) :
    (∃ u, MinimalSaturated letter x τ u ∧ u.positions ⊆ window L a b) ↔
      ∃ v ∈ maximalCover (window L a b), Saturated letter x τ v :=
  window_contains_minimal_iff_cover (saturated_hereditary hL x τ) _

/-- Every maximal tile of a gap with no full actual minimal saturated hull is
    unsaturated. No assertion is made about the product of the entire gap. -/
theorem maximalCover_unsaturated_of_no_minimalSaturated
    (letter : σ → TMat (k + 4)) (x : Fin (2 ^ L) → σ) (τ : ℝ)
    (W : Finset (Fin (2 ^ L)))
    (hgap : ¬ ∃ u, MinimalSaturated letter x τ u ∧ u.positions ⊆ W) :
    ∀ v ∈ maximalCover W, ¬ Saturated letter x τ v :=
  maximalCover_unmarked_of_no_minimal W hgap

/-- Thus each gap tile has a threshold-bounded top entry. A cross-tile path
    can still make the whole gap positive, as allowed in the paper. -/
theorem maximalCover_top_le_of_no_minimalSaturated
    {letter : σ → TMat (k + 4)} (hL : ∀ c, IsPure (letter c))
    (x : Fin (2 ^ L) → σ) (τ : ℝ) (W : Finset (Fin (2 ^ L)))
    (hgap : ¬ ∃ u, MinimalSaturated letter x τ u ∧ u.positions ⊆ W)
    (v : DyadicNode L) (hv : v ∈ maximalCover W) :
    product letter x v 0 (Fin.last (k + 3)) ≤ (τ : Trop) :=
  unsaturated_top_le hL x τ v
    (maximalCover_unsaturated_of_no_minimalSaturated letter x τ W hgap v hv)

end Saturation

end DyadicNode
end MonoidProduct
