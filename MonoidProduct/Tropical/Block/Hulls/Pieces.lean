import MonoidProduct.Tropical.Block.Hulls.Tree

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Weighted products of hulls and of hull-free windows

Parts 2 and 3 of `alg:hull-gap` of [MS1], from diagonal
products (`DiagonalRootFamily W A`) and the weighted products of the strictly higher
classes (`ProjectedAbove V a C`).  Both paid products are explicit functions of the input defined
on every input, built from `checkedProd`, so every higher-class call is preceded by its diagonal
check; the correctness lemmas hold on the promise `InClass`.

* `hullProd a letter read x u`: a leaf is read directly; an internal node is the product of the
  checked products of its two children.  On a hull (whose children are unsaturated, hence
  strictly above the class) it is the weighted product of the hull (`hullProd_eq`).  Profile
  `8 (1 + A + C) √len` (`hasProfile_hullProd`).
* `freeProd a letter read D x lo hi`: the ordered product of the checked products of the maximal
  dyadic cover tiles of `[lo, hi)` (`DyadicNode.orderedCover`).  On a window containing no whole
  hull every tile is unsaturated, so this is the weighted product of the window (`freeProd_eq`);
  the window's own product may lie in the class.  Profile `32 (1 + A + C) √(hi - lo)`
  (`hasProfile_freeProd`).
-/

namespace MonoidProduct.BlockTriangular.Hulls

open Finset MonoidProduct.Tropical.ExactHistory

variable {V : Type} [Monoid V] [DecidableEq V]
    {W : Type} [Monoid W] [Fintype W] [DecidableEq W] [cfg : HullProjection V W]
    {S X : Type} {n D : ℕ}
variable (a : W) (letter : S → V) (read : X → Fin n → S)

/-- **The paid weighted product of a hull**: a leaf is read directly; an internal node is the
product of the checked products of its two children. -/
noncomputable def hullProd (x : X) (u : DyadicNode D) : V :=
  if h : 0 < u.height then
    checkedProd a letter read x (u.left h).lo (u.left h).hi *
      checkedProd a letter read x (u.right h).lo (u.right h).hi
  else wprod letter read x u.lo u.hi

/-- **The paid weighted product of a hull-free window**: the ordered product of the checked
products of its maximal dyadic cover tiles. -/
noncomputable def freeProd (D : ℕ) (x : X) (lo hi : ℕ) : V :=
  ((DyadicNode.orderedCover D lo hi).map fun u => checkedProd a letter read x u.lo u.hi).prod

variable {a letter read} {x : X}

/-- **The weighted product of a hull** (`alg:hull-gap`, part 2), on the promise. -/
theorem hullProd_eq (hx : InClass a letter read x) {u : DyadicNode D}
    (hu : IsHull a letter read x u) :
    hullProd a letter read x u = wprod letter read x u.lo u.hi := by
  unfold hullProd
  split_ifs with h
  · have hc := ((isHull_iff_children u).mp hu).2 h
    rw [checkedProd_eq (above_of_not_nodeSat hx hc.1),
      checkedProd_eq (above_of_not_nodeSat hx hc.2), hi_left,
      wprod_split (by rw [← hi_left]; exact (u.left h).lo_lt_hi.le) (u.right h).lo_lt_hi.le,
      lo_left, hi_right]
  · rfl

/-- The weighted products of an exact contiguous tiling multiply to the product of the
window. -/
private theorem pc_tiles_prod {lo hi : ℕ} {us : List (DyadicNode D)}
    (ht : DyadicNode.Tiles lo hi us) :
    (us.map fun u => wprod letter read x u.lo u.hi).prod = wprod letter read x lo hi := by
  induction us generalizing lo with
  | nil =>
    change lo = hi at ht
    subst ht
    simp [wprod]
  | cons u us ih =>
    change u.lo = lo ∧ DyadicNode.Tiles u.hi hi us at ht
    rw [List.map_cons, List.prod_cons, ih ht.2, ← ht.1,
      wprod_split u.lo_lt_hi.le ht.2.le]

/-- **The weighted product of a hull-free window** (`alg:hull-gap`, part 3), on the promise. -/
theorem freeProd_eq (hx : InClass a letter read x) {lo hi : ℕ} (hlh : lo ≤ hi)
    (hhi : hi ≤ 2 ^ D)
    (hfree : ∀ v : DyadicNode D, IsHull a letter read x v → ¬ (lo ≤ v.lo ∧ v.hi ≤ hi)) :
    freeProd a letter read D x lo hi = wprod letter read x lo hi := by
  unfold freeProd
  rw [List.map_congr_left fun u hu => ?_,
    pc_tiles_prod (DyadicNode.orderedCover_tiles lo hi hlh hhi)]
  have hw := (DyadicNode.positions_subset_window_iff u lo hi).mp
    (DyadicNode.mem_maximalCover.mp ((DyadicNode.mem_orderedCover lo hi u).mp hu)).1
  refine checkedProd_eq (above_of_not_nodeSat hx fun hs => ?_)
  obtain ⟨v, hv, hvu⟩ := (nodeSat_iff_exists_hull u).mp hs
  have hb := lo_le_of_below hvu
  exact hfree v hv ⟨hw.1.trans hb.1, hb.2.trans hw.2⟩

variable [Finite S] [DecidableEq S] [Fintype X] {A C : ℝ}

/-- **The paid hull product**: profile `8 (1 + A + C) √len` at every input. -/
theorem hasProfile_hullProd (hA : DiagonalRootFamily W A) (hC : 0 ≤ C)
    (hF : ProjectedAbove V a C) (u : DyadicNode D) :
    HasProfile read (fun x => hullProd a letter read x u)
      (fun _ => 8 * (1 + A + C) * Real.sqrt (len u)) := by
  classical
  have hA0 := hA.nonneg
  by_cases h : 0 < u.height
  · have hf : (fun x => hullProd a letter read x u) = fun x =>
        checkedProd a letter read x (u.left h).lo (u.left h).hi *
          checkedProd a letter read x (u.right h).lo (u.right h).hi := by
      funext x
      simp only [hullProd, h, ↓reduceDIte]
    rw [hf]
    have hP := ((hasProfile_checkedProd hA hC hF letter read (u.left h).lo (u.left h).hi).pair
      (hasProfile_checkedProd hA hC hF letter read (u.right h).lo (u.right h).hi)).output
        (fun x => checkedProd a letter read x (u.left h).lo (u.left h).hi *
          checkedProd a letter read x (u.right h).lo (u.right h).hi) fun x y hxy => by
        simp only [Prod.mk.injEq] at hxy
        rw [hxy.1, hxy.2]
    refine hP.mono fun _ => ?_
    have hl : ((u.left h).hi - (u.left h).lo : ℕ) = len (u.left h) := by
      rw [hi_eq]; omega
    have hr : ((u.right h).hi - (u.right h).lo : ℕ) = len (u.right h) := by
      rw [hi_eq]; omega
    have hc := len_child u h
    have hsl : Real.sqrt (len (u.left h) : ℝ) ≤ Real.sqrt (len u) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show len (u.left h) ≤ len u by omega))
    have hsr : Real.sqrt (len (u.right h) : ℝ) ≤ Real.sqrt (len u) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show len (u.right h) ≤ len u by omega))
    have hs0 : 0 ≤ Real.sqrt (len u : ℝ) := Real.sqrt_nonneg _
    rw [hl, hr]
    nlinarith
  · have hu : u.hi = u.lo + 1 := by
      rw [hi_eq, len, show u.height = 0 by omega, pow_zero]
    have hf : (fun x => hullProd a letter read x u) = fun x =>
        wprod letter read x u.lo (u.lo + 1) := by
      funext x
      simp only [hullProd, h, ↓reduceDIte, hu]
    rw [hf]
    refine (hasProfile_wprod_succ letter read u.lo).mono fun _ => ?_
    rw [len, show u.height = 0 by omega, pow_zero, Nat.cast_one, Real.sqrt_one]
    linarith

/-- **The paid hull-free product**: profile `32 (1 + A + C) √(hi - lo)` at every input. -/
theorem hasProfile_freeProd (hA : DiagonalRootFamily W A) (hC : 0 ≤ C)
    (hF : ProjectedAbove V a C) {lo hi : ℕ} (hhi : hi ≤ 2 ^ D) :
    HasProfile read (fun x => freeProd a letter read D x lo hi)
      (fun _ => 32 * (1 + A + C) * Real.sqrt ((hi - lo : ℕ) : ℝ)) := by
  classical
  have hA0 := hA.nonneg
  have hM := (HiddenAtoms.Unitriangular.hasProfile_mapList (read := read)
    (DyadicNode.orderedCover D lo hi)
    (fun u x => checkedProd a letter read x u.lo u.hi)
    (fun u _ => 2 * (A + C) * Real.sqrt ((u.hi - u.lo : ℕ) : ℝ))
    fun u _ => hasProfile_checkedProd hA hC hF letter read u.lo u.hi).output
      (fun x => freeProd a letter read D x lo hi) fun x y hxy => congrArg List.prod hxy
  refine hM.mono fun _ => ?_
  have hcov := DyadicNode.maximalCover_sum_sqrt_length_le (L := D) lo hi hhi
  have hsum : ((DyadicNode.orderedCover D lo hi).map
      fun u => 2 * (A + C) * Real.sqrt ((u.hi - u.lo : ℕ) : ℝ)).sum =
      2 * (A + C) * ∑ u ∈ DyadicNode.maximalCover (DyadicNode.window D lo hi),
        Real.sqrt (u.positions.card : ℝ) := by
    rw [← List.sum_toFinset _ (DyadicNode.orderedCover_nodup _ _ _),
      DyadicNode.orderedCover_toFinset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [DyadicNode.card_positions, hi_eq, Nat.add_sub_cancel_left, len]
  have hS0 : 0 ≤ ∑ u ∈ DyadicNode.maximalCover (DyadicNode.window D lo hi),
      Real.sqrt (u.positions.card : ℝ) :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hs0 : 0 ≤ Real.sqrt ((hi - lo : ℕ) : ℝ) := Real.sqrt_nonneg _
  rw [hsum]
  nlinarith

end MonoidProduct.BlockTriangular.Hulls
