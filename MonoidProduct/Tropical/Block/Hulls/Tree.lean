import MonoidProduct.Tropical.Block.Hulls.Family
import MonoidProduct.Tropical.OrderedGapCover

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Intrinsic dyadic hulls of a `J`-class

The first part of the subsection on dyadic hulls of `alg:section` of
[MS1].  Fix `a : W`; its `J`-class plays the role
of `J`.

The tree is the fixed public dyadic tree `DyadicNode D` of the array development on the
positions `[0, 2^D)`; the node `u` is the position interval `[u.lo, u.hi)` of length
`len u = 2^height`.  Positions past the end of the word are identity padding (`wprod`), so the
tree may extend past the word.

* `NodeSat a letter read x u`: the diagonal tuple of `u` lies in the ideal `J`-below `a`.
  On the promise `InClass` (the whole word's diagonal tuple lies in the class of `a`) this is
  the same as lying in the class (`nodeSat_iff_of_inClass`), and an unsaturated node lies
  strictly above it (`above_of_not_nodeSat`).
* `IsHull a letter read x u`: a minimal saturated node of the fixed tree
  (`DyadicNode.Minimal`).  Saturated leaves are hulls (`isHull_leaf_iff`); an internal node is a
  hull exactly when it is saturated and both children are not (`isHull_iff_children`).
* `nodeSat_hereditary`, `nodeSat_iff_exists_hull`: saturation passes to ancestors, and a node
  is saturated exactly when it contains a hull.  `hull_separated`, `hull_eq_of_lo_eq`: distinct
  hulls are disjoint.
* `nodeSat_root`, `exists_hull`: on the promise the root is saturated, so there is a hull.
* `class_of_contains_hull`: on the promise every interval containing a whole hull has its
  diagonal tuple in the class.
-/

namespace MonoidProduct.BlockTriangular.Hulls

open Finset

variable {V : Type} [Monoid V] [DecidableEq V]
    {W : Type} [Monoid W] [Fintype W] [DecidableEq W] [cfg : HullProjection V W]
    {S X : Type} {n D : ℕ}

/-! ## Node geometry -/

/-- The length `2^height` of a node. -/
def len (u : DyadicNode D) : ℕ := 2 ^ u.height

theorem len_pos (u : DyadicNode D) : 0 < len u := Nat.two_pow_pos _

private theorem tr_pow (u : DyadicNode D) (h : 0 < u.height) :
    2 ^ u.height = 2 * 2 ^ (u.height - 1) := by
  rw [← pow_succ']
  congr 1
  omega

theorem hi_eq (u : DyadicNode D) : u.hi = u.lo + len u := by
  simp only [DyadicNode.hi, DyadicNode.lo, len]
  ring

theorem lo_left (u : DyadicNode D) (h : 0 < u.height) : (u.left h).lo = u.lo := by
  simp only [DyadicNode.lo, DyadicNode.left]
  rw [tr_pow u h]
  ring

theorem hi_right (u : DyadicNode D) (h : 0 < u.height) : (u.right h).hi = u.hi := by
  simp only [DyadicNode.hi, DyadicNode.right]
  rw [tr_pow u h]
  ring

theorem hi_left (u : DyadicNode D) (h : 0 < u.height) : (u.left h).hi = (u.right h).lo := by
  simp only [DyadicNode.hi, DyadicNode.lo, DyadicNode.left, DyadicNode.right]

theorem len_child (u : DyadicNode D) (h : 0 < u.height) :
    2 * len (u.left h) = len u ∧ 2 * len (u.right h) = len u := by
  simp only [len, DyadicNode.left, DyadicNode.right]
  rw [tr_pow u h]
  exact ⟨rfl, rfl⟩

/-- Descendants lie inside their ancestors. -/
theorem lo_le_of_below {u v : DyadicNode D} (h : u.Below v) : v.lo ≤ u.lo ∧ u.hi ≤ v.hi := by
  have hw : u.positions ⊆ DyadicNode.window D v.lo v.hi := fun i hi =>
    DyadicNode.mem_window.2 (DyadicNode.mem_positions_iff.1 (h.2 hi))
  exact (DyadicNode.positions_subset_window_iff u v.lo v.hi).1 hw

theorem root_lo : (DyadicNode.root D).lo = 0 := by
  simp [DyadicNode.lo, DyadicNode.root]

theorem root_hi : (DyadicNode.root D).hi = 2 ^ D := by
  simp [DyadicNode.hi, DyadicNode.root]

/-! ## Saturation and hulls -/

variable (a : W) (letter : S → V) (read : X → Fin n → S)

/-- **A saturated node**: its diagonal tuple lies in the ideal `J`-below `a`. -/
def NodeSat (x : X) (u : DyadicNode D) : Prop :=
  twoIdeal (dprod letter read x u.lo u.hi) ⊆ twoIdeal a

/-- **An intrinsic hull**: a minimal saturated node of the fixed tree.  Saturated leaves are
hulls. -/
def IsHull (x : X) (u : DyadicNode D) : Prop :=
  DyadicNode.Minimal (NodeSat a letter read x) u

/-- **The promise**: the diagonal tuple of the whole word lies in the `J`-class of `a`. -/
def InClass (x : X) : Prop :=
  twoIdeal (dprod letter read x 0 n) = twoIdeal a

/-- Saturation is decided by comparing two finite ideals. -/
noncomputable instance (x : X) (u : DyadicNode D) : Decidable (NodeSat a letter read x u) :=
  inferInstanceAs (Decidable (twoIdeal (dprod letter read x u.lo u.hi) ⊆ twoIdeal a))

variable {a letter read} {x : X}

/-- Saturation passes to ancestors. -/
theorem nodeSat_hereditary {u v : DyadicNode D} (huv : u.Below v)
    (hu : NodeSat a letter read x u) : NodeSat a letter read x v := by
  obtain ⟨h1, h2⟩ := lo_le_of_below huv
  exact (twoIdeal_dprod_subset h1 u.lo_lt_hi.le h2).trans hu

private theorem tr_hereditary :
    DyadicNode.Hereditary (NodeSat (D := D) a letter read x) :=
  fun _ _ huv hu => nodeSat_hereditary huv hu

/-- **A hull is a saturated node whose children (if any) are unsaturated.** -/
theorem isHull_iff_children (u : DyadicNode D) :
    IsHull a letter read x u ↔ NodeSat a letter read x u ∧
      ∀ h : 0 < u.height,
        ¬ NodeSat a letter read x (u.left h) ∧ ¬ NodeSat a letter read x (u.right h) := by
  constructor
  · intro hm
    refine ⟨hm.1, fun hp => ⟨fun hl => ?_, fun hr => ?_⟩⟩
    · have hh := congrArg DyadicNode.height (hm.2 (u.left hp) (u.left_below hp) hl)
      change u.height - 1 = u.height at hh
      omega
    · have hh := congrArg DyadicNode.height (hm.2 (u.right hp) (u.right_below hp) hr)
      change u.height - 1 = u.height at hh
      omega
  · rintro ⟨hs, hc⟩
    refine ⟨hs, fun v hvu hv => ?_⟩
    by_cases hh : v.height = u.height
    · exact DyadicNode.eq_of_below_of_height_eq hvu hh
    have hlt : v.height < u.height := lt_of_le_of_ne hvu.1 hh
    rcases DyadicNode.below_child hvu hlt with hvl | hvr
    · exact ((hc (by omega)).1 (nodeSat_hereditary hvl hv)).elim
    · exact ((hc (by omega)).2 (nodeSat_hereditary hvr hv)).elim

/-- **Saturated leaves are hulls.** -/
theorem isHull_leaf_iff {u : DyadicNode D} (h : u.height = 0) :
    IsHull a letter read x u ↔ NodeSat a letter read x u := by
  rw [isHull_iff_children]
  exact ⟨fun hs => hs.1, fun hs => ⟨hs, fun hp => by omega⟩⟩

/-- A node is saturated exactly when it contains a hull. -/
theorem nodeSat_iff_exists_hull (u : DyadicNode D) :
    NodeSat a letter read x u ↔ ∃ v, IsHull a letter read x v ∧ v.Below u := by
  rw [DyadicNode.marked_iff_contains_minimal tr_hereditary u]
  exact ⟨fun ⟨v, hvu, hv⟩ => ⟨v, hv, hvu⟩, fun ⟨v, hv, hvu⟩ => ⟨v, hvu, hv⟩⟩

/-- **Distinct hulls are disjoint.** -/
theorem hull_separated {u v : DyadicNode D} (hu : IsHull a letter read x u)
    (hv : IsHull a letter read x v) (hne : u ≠ v) : u.hi ≤ v.lo ∨ v.hi ≤ u.lo := by
  have hd := DyadicNode.Minimal.disjoint hu hv hne
  by_contra hc
  push Not at hc
  have hu1 := u.lo_lt_hi
  have hv1 := v.lo_lt_hi
  have hu2 := u.hi_le_length
  let i : Fin (2 ^ D) := ⟨max u.lo v.lo, by omega⟩
  have hiu : i ∈ u.positions := DyadicNode.mem_positions_iff.2 ⟨le_max_left _ _, by
    change max u.lo v.lo < u.hi
    omega⟩
  have hiv : i ∈ v.positions := DyadicNode.mem_positions_iff.2 ⟨le_max_right _ _, by
    change max u.lo v.lo < v.hi
    omega⟩
  exact Finset.disjoint_left.1 hd hiu hiv

theorem hull_eq_of_lo_eq {u v : DyadicNode D} (hu : IsHull a letter read x u)
    (hv : IsHull a letter read x v) (h : u.lo = v.lo) : u = v := by
  by_contra hne
  have hu1 := u.lo_lt_hi
  have hv1 := v.lo_lt_hi
  rcases hull_separated hu hv hne with h1 | h1 <;> omega

/-! ## The promise -/


/-- On the promise, every interval lies `J`-above the class (padding included). -/
theorem twoIdeal_subset_of_inClass (hx : InClass a letter read x) (lo hi : ℕ) :
    twoIdeal a ⊆ twoIdeal (dprod letter read x lo hi) := by
  rw [← hx, dprod_clip lo hi]
  by_cases hle : min lo n ≤ min hi n
  · exact twoIdeal_dprod_subset (Nat.zero_le _) hle (min_le_right _ _)
  · have h1 : dprod letter read x (min lo n) (min hi n) = 1 :=
      rangeProd_eq_one_of_le _ (by omega)
    rw [h1]
    intro y _
    exact mem_twoIdeal.2 ⟨1, y, by simp⟩

/-- On the promise, saturation is membership in the class. -/
theorem nodeSat_iff_of_inClass (hx : InClass a letter read x) (u : DyadicNode D) :
    NodeSat a letter read x u ↔ twoIdeal (dprod letter read x u.lo u.hi) = twoIdeal a :=
  ⟨fun h => h.antisymm (twoIdeal_subset_of_inClass hx _ _), fun h => h.le⟩

/-- On the promise, an unsaturated node lies strictly above the class. -/
theorem above_of_not_nodeSat (hx : InClass a letter read x) {u : DyadicNode D}
    (hu : ¬ NodeSat a letter read x u) :
    twoIdeal a ⊂ twoIdeal (dprod letter read x u.lo u.hi) :=
  Finset.ssubset_iff_subset_ne.2 ⟨twoIdeal_subset_of_inClass hx _ _, fun h => hu h.ge⟩

/-- **Every interval containing a whole hull lies in the class**, on the promise. -/
theorem class_of_contains_hull (hx : InClass a letter read x) {u : DyadicNode D}
    (hu : IsHull a letter read x u) {lo hi : ℕ} (h1 : lo ≤ u.lo) (h2 : u.hi ≤ hi) :
    twoIdeal (dprod letter read x lo hi) = twoIdeal a :=
  ((twoIdeal_dprod_subset h1 u.lo_lt_hi.le h2).trans hu.1).antisymm
    (twoIdeal_subset_of_inClass hx _ _)

/-- On the promise, the root of a tree covering the word is saturated. -/
theorem nodeSat_root (hx : InClass a letter read x) (hD : n ≤ 2 ^ D) :
    NodeSat a letter read x (DyadicNode.root D) := by
  unfold NodeSat
  rw [root_lo, root_hi, ← hx]
  exact twoIdeal_dprod_subset le_rfl (Nat.zero_le _) hD

/-- **There is a hull**, on the promise. -/
theorem exists_hull (hx : InClass a letter read x) (hD : n ≤ 2 ^ D) :
    ∃ u : DyadicNode D, IsHull a letter read x u := by
  obtain ⟨v, hv, _⟩ := (nodeSat_iff_exists_hull _).1 (nodeSat_root hx hD)
  exact ⟨v, hv⟩

end MonoidProduct.BlockTriangular.Hulls
