import MonoidProduct.Tropical.HiddenAtoms.Utri.NodeAccess

set_option linter.style.header false

/-!
# Capped words of whole-atom gaps

`hid:gap` of `square-root-products-and-optimization.tex`, for pure letters of width `k + 4`,
assuming the full products of pure width `k + 3`.

A gap is a whole-atom window `[g₁, g₂)` of the host containing no hull of the fixed tree.
It is tiled by its ordered maximal dyadic tiles (`gapTiles`, the public
`DyadicNode.orderedCover`).

* Every atom assigned to a tile has mass at most `4 |Q|` (`tile_mass_le`), so the size-capped
  scans at scale `2 |Q|` recover the tile's word exactly (`tileWord`).
* Every tile is unsaturated (`tile_not_nodeSat`), so its top entry is at most `τ` and its
  capped word is its proper word.
* `gapCap_eq`: the capped ordered product of the paid tile words is the capped word of the
  gap.  The gap itself is not assumed unsaturated or below the threshold; capped
  multiplication keeps every path crossing tile boundaries.
* `hasProfile_gapCap`: at most two tiles of each length, so the tile costs add up to
  `O(√(g₂ - g₁))` (`DyadicNode.maximalCover_sum_sqrt_length_le`); the profile is
  `32 accConst C (1 + K) c √(g₂ - g₁)`.
-/

namespace MonoidProduct.HiddenAtoms.Unitriangular

open Finset MonoidProduct.HiddenAtoms.Partition MonoidProduct.HiddenAtoms.NeighborOr
open MonoidProduct.Tropical.PureOptimizationSplit MonoidProduct.Tropical.CappedProduct
open MonoidProduct.Tropical.ExactHistory

section Semantics

variable {k D : ℕ} {X P : Type} (A : Partition X P)

/-- The ordered maximal dyadic tiles of the window `[g₁, g₂)`. -/
def gapTiles (D g₁ g₂ : ℕ) : List (DyadicNode D) :=
  DyadicNode.orderedCover D (g₁ - A.lo) (g₂ - A.lo)

/-- The paid word of a tile: its proper word at scale `2 |Q|`, the identity when the scans
report nothing. -/
noncomputable def tileWord (L : ℕ × ℕ × P → TMat (k + 4)) (x : X) (u : DyadicNode D) :
    TMat (k + 4) :=
  (winProper A L (2 * len u) (nlo A u) (nhi A u) x).getD (tone (k + 4))

/-- **The paid capped word of a gap**: the capped ordered product of its paid tile words. -/
noncomputable def gapCap (L : ℕ × ℕ × P → TMat (k + 4)) (τ : ℝ) (D g₁ g₂ : ℕ) (x : X) :
    TMat (k + 4) :=
  ((gapTiles A D g₁ g₂).map fun u => tileWord A L x u).foldr (mul τ) (tone (k + 4))

variable {A} {L : ℕ × ℕ × P → TMat (k + 4)} {τ : ℝ} {x : X}

/-- Capped multiplication of capped unitriangular words is the capped ordered product. -/
private theorem gap_foldr_mul_cap {m : ℕ} (τ : ℝ) :
    ∀ l : List (TMat (m + 2)), (∀ M ∈ l, IsUtri M) →
      (l.map (cap τ)).foldr (mul τ) (tone (m + 2)) = cap τ (lprod l)
  | [], _ => by simp
  | M :: l, h => by
    have hM : IsUtri M := h M List.mem_cons_self
    have hl : ∀ N ∈ l, IsUtri N := fun N hN => h N (List.mem_cons_of_mem M hN)
    rw [List.map_cons, List.foldr_cons, gap_foldr_mul_cap τ l hl, lprod_cons, mul,
      cap_tmul_cap_left τ hM (isUtri_cap τ (isUtri_lprod hl)),
      cap_tmul_cap_right τ hM (isUtri_lprod hl)]

/-- The paid word of a tile of a hull-free whole-atom gap is its capped word. -/
private theorem gap_tileWord_eq (hL : ∀ w, IsPure (L w)) {g₁ g₂ : ℕ} (h₁ : g₁ ∈ A.bd x)
    (h₂ : g₂ ∈ A.bd x) (hlo : A.lo ≤ g₁) (hD : g₂ ≤ A.lo + 2 ^ D)
    (hfree : ∀ v : DyadicNode D, IsHull A L τ x v → ¬ (g₁ ≤ nlo A v ∧ nhi A v ≤ g₂))
    {u : DyadicNode D}
    (hu : u ∈ DyadicNode.maximalCover (DyadicNode.window D (g₁ - A.lo) (g₂ - A.lo))) :
    tileWord A L x u = cap τ (nprod A L u x) := by
  rcases (nStarts A x u).eq_empty_or_nonempty with he | hne
  · have hn : nprod A L u x = tone (k + 4) := cprod_of_empty L he
    rw [tileWord, winProper_eq_none L he, Option.getD_none, hn, cap_tone]
  · have hm : ∀ s ∈ cStarts A x (nlo A u) (nhi A u),
        (A.mass x s : ℝ) ≤ 2 * (2 * (len u : ℝ)) := fun s hs => by
      have := tile_mass_le h₁ h₂ hlo hD hu hs
      have h' : (A.mass x s : ℝ) ≤ ((4 * len u : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      linarith
    have htop : nprod A L u x 0 (Fin.last (k + 3)) ≤ τ :=
      top_le_of_not_sat hL (tile_not_nodeSat hL hlo hfree hu)
    rw [tileWord, winProper_eq_some L hm hne, Option.getD_some]
    funext i j
    by_cases hij : i = 0 ∧ j = Fin.last (k + 3)
    · obtain ⟨rfl, rfl⟩ := hij
      rw [eraseTop_top, cap_top, capValue_of_le htop]
    · rw [eraseTop_proper _ i j hij, cap_proper τ _ i j hij]
      rfl

/-- **The capped word of a hull-free whole-atom gap** (`hid:gap`). -/
theorem gapCap_eq (hL : ∀ w, IsPure (L w)) {g₁ g₂ : ℕ} (h₁ : g₁ ∈ A.bd x) (h₂ : g₂ ∈ A.bd x)
    (hlo : A.lo ≤ g₁) (hg : g₁ ≤ g₂) (hD : g₂ ≤ A.lo + 2 ^ D)
    (hfree : ∀ v : DyadicNode D, IsHull A L τ x v → ¬ (g₁ ≤ nlo A v ∧ nhi A v ≤ g₂)) :
    gapCap A L τ D g₁ g₂ x = cap τ (hprod A L (g₁, g₂) x) := by
  have hU : ∀ u : DyadicNode D, IsUtri (nprod A L u x) := fun u =>
    isUtri_cprod (fun w => (hL w).toIsUtri) _ _ x
  have hmap : ((gapTiles A D g₁ g₂).map fun u => tileWord A L x u) =
      (((gapTiles A D g₁ g₂).map fun u => nprod A L u x).map (cap τ)) := by
    rw [List.map_map]
    refine List.map_congr_left fun u hu => ?_
    exact gap_tileWord_eq hL h₁ h₂ hlo hD hfree ((DyadicNode.mem_orderedCover _ _ u).1 hu)
  rw [gapCap, hmap, gap_foldr_mul_cap τ _ (fun M hM => ?_), hprod_eq_tiles L h₁ h₂ hlo hg hD]
  · rfl
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hM
    exact hU u

end Semantics

section Cost

variable {k D : ℕ} {X P I S : Type} [Fintype X] [DecidableEq P] [Fintype I] [DecidableEq S]
  {A : Partition X P} {read : X → I → S} {c K C : ℝ} {L : ℕ × ℕ × P → TMat (k + 4)}

/-- **The paid capped word of a gap** (`hid:gap`): profile `32 accConst C (1 + K) c √(g₂ - g₁)`,
defined on every input. -/
theorem hasProfile_gapCap (hP : PureBound (k + 3) C) (hC : 0 ≤ C) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hS : A.HasStrongInterface read c K) (hL : ∀ w, IsPure (L w)) (τ : ℝ) {g₁ g₂ : ℕ}
    (hlo : A.lo ≤ g₁) (hg : g₁ ≤ g₂) (hD : g₂ ≤ A.lo + 2 ^ D) :
    HasProfile read (gapCap A L τ D g₁ g₂)
      (fun _ => 32 * accConst C * (1 + K) * c * Real.sqrt ((g₂ - g₁ : ℕ) : ℝ)) := by
  classical
  set a := accConst C * (1 + K) * c with ha
  have ha0 : 0 ≤ a := mul_nonneg (mul_nonneg (accConst_nonneg hC) (by linarith)) hc
  have hW : ∀ u ∈ gapTiles A D g₁ g₂, HasProfile read
      (winProper A L (2 * len u) (nlo A u) (nhi A u)) (fun _ => a * Real.sqrt (2 * len u)) :=
    fun u _ => by
      refine hasProfile_winProper hP hC hc hK hS hL
        (mul_pos two_pos (Nat.cast_pos.2 (len_pos u))) ?_
      rw [nhi_eq u]
      push_cast
      have : (0 : ℝ) ≤ len u := by positivity
      linarith
  have hM := (hasProfile_mapList (read := read) (gapTiles A D g₁ g₂) _ _ hW).output
    (gapCap A L τ D g₁ g₂) fun x y hxy => by
      have hx : ∀ z, gapCap A L τ D g₁ g₂ z = (((gapTiles A D g₁ g₂).map fun u =>
          winProper A L (2 * len u) (nlo A u) (nhi A u) z).map fun o =>
            o.getD (tone (k + 4))).foldr (mul τ) (tone (k + 4)) := fun z => by
        rw [List.map_map]
        rfl
      rw [hx, hx, hxy]
  refine hM.mono fun _ => ?_
  have hb : g₂ - A.lo ≤ 2 ^ D := by omega
  have hcov := DyadicNode.maximalCover_sum_sqrt_length_le (L := D) (g₁ - A.lo) (g₂ - A.lo) hb
  rw [show g₂ - A.lo - (g₁ - A.lo) = g₂ - g₁ by omega] at hcov
  have hsum : ((gapTiles A D g₁ g₂).map fun u => a * Real.sqrt (2 * len u)).sum =
      a * Real.sqrt 2 * ∑ u ∈ DyadicNode.maximalCover
        (DyadicNode.window D (g₁ - A.lo) (g₂ - A.lo)), Real.sqrt (u.positions.card : ℝ) := by
    rw [gapTiles, ← List.sum_toFinset _ (DyadicNode.orderedCover_nodup _ _ _),
      DyadicNode.orderedCover_toFinset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [DyadicNode.card_positions, Real.sqrt_mul (by norm_num), len]
    push_cast
    ring
  have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hS0 : 0 ≤ ∑ u ∈ DyadicNode.maximalCover
      (DyadicNode.window D (g₁ - A.lo) (g₂ - A.lo)), Real.sqrt (u.positions.card : ℝ) :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  rw [hsum]
  calc 2 * (a * Real.sqrt 2 * _) = 2 * a * (Real.sqrt 2 * _) := by ring
    _ ≤ 2 * a * (2 * (8 * Real.sqrt ((g₂ - g₁ : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h2 hcov hS0 two_pos.le) (by linarith)
    _ = _ := by rw [ha]; ring

end Cost

end MonoidProduct.HiddenAtoms.Unitriangular
