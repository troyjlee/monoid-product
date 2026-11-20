/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.FinderGeometry

/-!
# Thinning a sub-host on the global grid

`square-root-products-and-optimization.tex`, proof of `js:one-guess` ("Thinning and a
count-threshold detector", "Fresh isolation"): the sampler thins the public base of its host
again.  The hosts of the level duals (`EligibleFinding.NodeDuals`) are the sub-hosts `[lo, hi]` of
the dense host `[0, N - 1]` thinned at block size `B` by a mask `σ`; their base is the thinned
dense base `P_B` restricted to `[lo, hi)` (`pieceBase`).  To stay in this class, the sampler
thins by a fresh mask `τ` of the *whole* thinned base `P_B` (blocks of `B₀` consecutive
addresses of `P_B`, a global grid), not of the sub-host's own base.

* `fullBase N hB σ = P_B`; its public rank of an address `z` is `⌊z / B⌋` (one address in each
  block of `B` letters before the last), so a block of `B₀` consecutive addresses of `P_B` is a
  block of `B B₀` letters.
* `compMask hB σ hB₀ τ`: the composite mask at block size `B B₀`, and
  `selectedCarrier_fullBase`: thinning `P_B` by `τ` is thinning the dense base by `compMask`.
  Hence `pieceBase_compMask`: the doubly thinned sub-host base is again a thinned dense base on
  `[lo, hi)`, at block size `B B₀`.
* `thinHost`: the sub-host `[lo, hi]` at block size `B B₀` with eligible starts `E ∩ P'`
  (`P'` the selected carrier); `thinHost_sources`: its sources are the selected sources of the
  original sub-host; `thinHost_volume_average`: its outgoing volume averages to `U / B₀`.
* `oneMask N`: the trivial mask at block size one; `pieceBase_one`: the base of `[lo, hi]` at
  scale one is all of `[lo, hi)` (the dense base of the physical gap addresses).
* `length_lt_pieceBase`: a sub-host of length `L` has at least `L / B - 1` base addresses, so
  `L < B (k + 2)`.
-/

set_option linter.unusedSectionVars false

namespace MonoidProduct.Jones.SourceSampling

open Finset MonoidProduct.M2 MonoidProduct.FixedHeight.CarrierThinning
open Continuation SourceDetector SourceIsolation DenseHost EligibleFinding
open scoped BigOperators

variable {k N : ℕ}

/-- The whole thinned dense base `P_B` of the host `[0, N - 1]`. -/
noncomputable abbrev fullBase (N : ℕ) {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) :
    Finset ℕ :=
  (denseThin N hB σ).base

/-! ### Ranks in the thinned dense base -/

/-- The digit of a mask at block `g` (zero past the last block). -/
private def maskDigit {P : Finset ℕ} {B : ℕ} (σ : Mask P B) (g : ℕ) : ℕ :=
  if h : g < blockCount P B then (σ ⟨g, h⟩).val else 0

private theorem maskDigit_lt {P : Finset ℕ} {B : ℕ} (hB : 0 < B) (σ : Mask P B) (g : ℕ) :
    maskDigit σ g < B := by
  unfold maskDigit
  split_ifs
  · exact Fin.isLt _
  · exact hB

private theorem mulAdd_div {B x y : ℕ} (hy : y < B) : (x * B + y) / B = x := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hy, zero_add]

private theorem mulAdd_mod {B x y : ℕ} (hy : y < B) : (x * B + y) % B = y := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

private theorem mulAdd_inj {B x y x' y' : ℕ} (hy : y < B) (hy' : y' < B)
    (h : x * B + y = x' * B + y') : x = x' ∧ y = y' := by
  have e1 := mulAdd_div (x := x) hy
  have e2 := mulAdd_mod (x := x) hy
  rw [h] at e1 e2
  exact ⟨e1.symm.trans (mulAdd_div hy'), e2.symm.trans (mulAdd_mod hy')⟩

/-- A mask selects the slot of an address exactly when its digit is the address's offset. -/
private theorem selects_site_iff {P : Finset ℕ} {B : ℕ} (hB : 0 < B) (σ : Mask P B) (z : ℕ) :
    σ.Selects (site P hB z) ↔ maskDigit σ (rank P z / B) = rank P z % B := by
  have hlt : rank P z / B < blockCount P B := (site P hB z).1.isLt
  unfold StratifiedMask.Selects maskDigit
  rw [dite_eq_left hlt, Fin.ext_iff]
  rfl

/-- The public rank of an address is the number of smaller addresses. -/
private theorem rank_eq_card_lt {P : Finset ℕ} {i : ℕ} (hi : i ∈ P) :
    rank P i = (P.filter (· < i)).card := by
  set j := (P.orderIsoOfFin rfl).symm ⟨i, hi⟩ with hj
  have hij : P.orderEmbOfFin rfl j = i := by
    rw [← coe_orderIsoOfFin_apply, hj, OrderIso.apply_symm_apply]
  have hset : P.filter (· < i) = (Iio j).map (P.orderEmbOfFin rfl).toEmbedding := by
    ext z
    simp only [mem_filter, mem_map, mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hz, hzi⟩
      obtain ⟨a, ha⟩ : z ∈ Set.range (P.orderEmbOfFin rfl) := by
        rw [range_orderEmbOfFin]
        exact hz
      refine ⟨a, ?_, ha⟩
      rw [← ha, ← hij] at hzi
      exact (P.orderEmbOfFin rfl).lt_iff_lt.mp hzi
    · rintro ⟨a, ha, rfl⟩
      exact ⟨orderEmbOfFin_mem _ _ _, hij ▸ (P.orderEmbOfFin rfl).lt_iff_lt.mpr ha⟩
  unfold rank
  rw [dite_eq_left hi, hset, card_map, Fin.card_Iio]

/-- In the dense base the public rank of an address is the address. -/
private theorem rank_denseBase {i : ℕ} (hi : i ∈ denseBase N) : rank (denseBase N) i = i := by
  rw [rank_eq_card_lt hi]
  have hi' : i ≤ N - 1 := (mem_range.mp hi).le
  have h : (denseBase N).filter (· < i) = range i := by
    ext z
    simp only [denseBase, mem_filter, mem_range]
    omega
  rw [h, card_range]

/-- Membership in the thinned dense base: the address is the selected letter of its block. -/
private theorem mem_fullBase {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) {z : ℕ} :
    z ∈ fullBase N hB σ ↔ z < N - 1 ∧ maskDigit σ (z / B) = z % B := by
  change z ∈ selectedCarrier (denseBase N) hB σ ↔ _
  rw [mem_selectedCarrier, selects_site_iff]
  constructor
  · rintro ⟨hz, hsel⟩
    rw [rank_denseBase hz] at hsel
    exact ⟨mem_range.mp hz, hsel⟩
  · rintro ⟨hz, hsel⟩
    have hz' : z ∈ denseBase N := mem_range.mpr hz
    rw [rank_denseBase hz']
    exact ⟨hz', hsel⟩

/-- Below a block boundary inside the word, the thinned dense base is one address per block. -/
private theorem fullBase_filter_lt {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) {M : ℕ}
    (hM : M * B ≤ N - 1) :
    (fullBase N hB σ).filter (· < M * B) = (range M).image fun g => g * B + maskDigit σ g := by
  ext y
  simp only [mem_filter, mem_image, mem_range, mem_fullBase hB σ]
  constructor
  · rintro ⟨⟨-, hd⟩, hyM⟩
    refine ⟨y / B, (Nat.div_lt_iff_lt_mul hB).mpr hyM, ?_⟩
    rw [hd]
    exact Nat.div_add_mod' y B
  · rintro ⟨g, hg, rfl⟩
    have hd := maskDigit_lt hB σ g
    have h1 : (g + 1) * B ≤ M * B := Nat.mul_le_mul_right B hg
    refine ⟨⟨by nlinarith, by rw [mulAdd_div hd, mulAdd_mod hd]⟩, by nlinarith⟩

private theorem card_fullBase_filter_lt {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    {M : ℕ} (hM : M * B ≤ N - 1) : ((fullBase N hB σ).filter (· < M * B)).card = M := by
  rw [fullBase_filter_lt hB σ hM, card_image_of_injOn, card_range]
  intro g _ g' _ h
  have h' : g * B + maskDigit σ g = g' * B + maskDigit σ g' := h
  exact (mulAdd_inj (maskDigit_lt hB σ g) (maskDigit_lt hB σ g') h').1

/-- **The rank in the thinned dense base** of an address `z` is `⌊z / B⌋`. -/
private theorem rank_fullBase {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) {z : ℕ}
    (hz : z ∈ fullBase N hB σ) : rank (fullBase N hB σ) z = z / B := by
  rw [rank_eq_card_lt hz]
  obtain ⟨hzN, hd⟩ := (mem_fullBase hB σ).mp hz
  have hzB : z / B * B ≤ z := Nat.div_mul_le_self z B
  have heq : (fullBase N hB σ).filter (· < z) = (fullBase N hB σ).filter (· < z / B * B) := by
    refine filter_congr fun y hy => ?_
    obtain ⟨-, hyd⟩ := (mem_fullBase hB σ).mp hy
    constructor
    · intro hyz
      by_contra hc
      have hq : y / B = z / B :=
        le_antisymm (Nat.div_le_div_right hyz.le) ((Nat.le_div_iff_mul_le hB).mpr (by omega))
      have hm : y % B = z % B := by rw [← hyd, ← hd, hq]
      have e1 := Nat.div_add_mod y B
      have e2 := Nat.div_add_mod z B
      rw [hq] at e1
      omega
    · intro h
      omega
  rw [heq, card_fullBase_filter_lt hB σ (hzB.trans hzN.le)]

/-- The thinned dense base has at least one address in each full block of `B` letters. -/
private theorem card_fullBase_ge {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) :
    (N - 1) / B ≤ (fullBase N hB σ).card := by
  have h := card_fullBase_filter_lt hB σ (M := (N - 1) / B) (Nat.div_mul_le_self _ _)
  rw [← h]
  exact card_le_card (filter_subset _ _)

/-- The digit of the composite mask in a block of `B B₀` letters: the selected block `r` of `B`
letters within it, then the selected letter of that block. -/
private theorem compDigit_lt {B B₀ r o : ℕ} (hr : r < B₀) (ho : o < B) : r * B + o < B * B₀ := by
  have : (r + 1) * B ≤ B₀ * B := Nat.mul_le_mul_right B hr
  nlinarith

/-- **The composite mask** at block size `B B₀`: in the block `G` of `B B₀` letters, `τ` selects
the block `g = G B₀ + τ G` of `B` letters and `σ` the letter `σ g` in it. -/
noncomputable def compMask {B B₀ : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (hB₀ : 0 < B₀)
    (τ : Mask (fullBase N hB σ) B₀) : Mask (denseBase N) (B * B₀) := fun G =>
  if h : G.val < blockCount (fullBase N hB σ) B₀ then
    ⟨(τ ⟨G.val, h⟩).val * B +
        (if hg : G.val * B₀ + (τ ⟨G.val, h⟩).val < blockCount (denseBase N) B then
          (σ ⟨G.val * B₀ + (τ ⟨G.val, h⟩).val, hg⟩).val else 0),
      compDigit_lt (τ ⟨G.val, h⟩).isLt (by split_ifs <;> simp [hB])⟩
  else ⟨0, Nat.mul_pos hB hB₀⟩

/-- The digit of the composite mask, in terms of the digits of `τ` and `σ`. -/
private theorem maskDigit_compMask {B B₀ : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (hB₀ : 0 < B₀) (τ : Mask (fullBase N hB σ) B₀) {G : ℕ}
    (hG : G < blockCount (denseBase N) (B * B₀)) (hG' : G < blockCount (fullBase N hB σ) B₀) :
    maskDigit (compMask hB σ hB₀ τ) G =
      maskDigit τ G * B + maskDigit σ (G * B₀ + maskDigit τ G) := by
  simp only [maskDigit, compMask, hG, hG', ↓reduceDIte]

/-- Membership in the thinned base `P_B` thinned again by `τ`. -/
private theorem mem_selectedCarrier_fullBase {B B₀ : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (hB₀ : 0 < B₀) (τ : Mask (fullBase N hB σ) B₀) {z : ℕ} :
    z ∈ selectedCarrier (fullBase N hB σ) hB₀ τ ↔
      z ∈ fullBase N hB σ ∧ maskDigit τ (z / B / B₀) = z / B % B₀ := by
  rw [mem_selectedCarrier, selects_site_iff]
  constructor
  · rintro ⟨hz, hsel⟩
    rw [rank_fullBase hB σ hz] at hsel
    exact ⟨hz, hsel⟩
  · rintro ⟨hz, hsel⟩
    rw [rank_fullBase hB σ hz]
    exact ⟨hz, hsel⟩

/-- **Thinning `P_B` by `τ` is thinning the dense base by the composite mask.** -/
theorem selectedCarrier_fullBase {B B₀ : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (hB₀ : 0 < B₀) (τ : Mask (fullBase N hB σ) B₀) :
    selectedCarrier (fullBase N hB σ) hB₀ τ =
      (denseThin N (Nat.mul_pos hB hB₀) (compMask hB σ hB₀ τ)).base := by
  ext z
  change _ ↔ z ∈ fullBase N (Nat.mul_pos hB hB₀) (compMask hB σ hB₀ τ)
  rw [mem_selectedCarrier_fullBase hB σ hB₀ τ, mem_fullBase hB σ, mem_fullBase]
  have hmod : z % (B * B₀) = z / B % B₀ * B + z % B := by
    rw [Nat.mod_mul]
    ring
  have hsplit : z / B / B₀ * B₀ + z / B % B₀ = z / B := Nat.div_add_mod' _ _
  have hdiv : z / (B * B₀) = z / B / B₀ := (Nat.div_div_eq_div_mul _ _ _).symm
  have hG : ∀ hz : z < N - 1, z / (B * B₀) < blockCount (denseBase N) (B * B₀) := fun hz => by
    have hc : (denseBase N).card = N - 1 := card_range _
    unfold blockCount
    rw [hc]
    have := Nat.div_le_div_right (c := B * B₀) hz.le
    omega
  have hG' : ∀ hz : z < N - 1, z / (B * B₀) < blockCount (fullBase N hB σ) B₀ := fun hz => by
    have h1 := card_fullBase_ge hB σ
    have h2 := Nat.div_le_div_right (c := B) hz.le
    have h3 := Nat.div_le_div_right (c := B₀) (h2.trans h1)
    unfold blockCount
    rw [hdiv]
    omega
  constructor
  · rintro ⟨⟨hzN, hd⟩, hτ⟩
    refine ⟨hzN, ?_⟩
    rw [maskDigit_compMask hB σ hB₀ τ (hG hzN) (hG' hzN), hdiv, hτ, hsplit, hd, hmod]
  · rintro ⟨hzN, hc⟩
    rw [maskDigit_compMask hB σ hB₀ τ (hG hzN) (hG' hzN), hdiv, hmod] at hc
    obtain ⟨hτ, hd⟩ := mulAdd_inj (maskDigit_lt hB σ _) (Nat.mod_lt _ hB)
      (show (maskDigit τ (z / B / B₀) * B + maskDigit σ (z / B / B₀ * B₀ +
        maskDigit τ (z / B / B₀))) = z / B % B₀ * B + z % B from hc)
    rw [hτ, hsplit] at hd
    exact ⟨⟨hzN, hd⟩, hτ⟩

/-- The doubly thinned base of a sub-host is the thinned dense base at block size `B B₀`. -/
theorem pieceBase_compMask {B B₀ : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (hB₀ : 0 < B₀)
    (τ : Mask (fullBase N hB σ) B₀) (lo hi : ℕ) :
    pieceBase (Nat.mul_pos hB hB₀) (compMask hB σ hB₀ τ) lo hi =
      pieceBase hB σ lo hi ∩ selectedCarrier (fullBase N hB σ) hB₀ τ := by
  ext z
  unfold pieceBase
  rw [← selectedCarrier_fullBase, mem_filter, mem_inter, mem_filter]
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨⟨selectedCarrier_subset _ hB₀ τ hz, h⟩, hz⟩
  · rintro ⟨⟨-, h⟩, hz⟩
    exact ⟨hz, h⟩

/-- **The thinned sub-host**: `[lo, hi]` at block size `B B₀` with the composite mask, and
eligible starts `E ∩ P'`. -/
noncomputable abbrev thinHost {B B₀ : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (lo hi : ℕ)
    (E : Finset ℕ) (hB₀ : 0 < B₀) (τ : Mask (fullBase N hB σ) B₀) : Node :=
  subHost (Nat.mul_pos hB hB₀) (compMask hB σ hB₀ τ) lo hi
    (E ∩ selectedCarrier (fullBase N hB σ) hB₀ τ)

/-- The thinned eligible starts lie in the thinned base. -/
theorem thinHost_eligible_subset {B B₀ : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (hB₀ : 0 < B₀) (τ : Mask (fullBase N hB σ) B₀) {lo hi : ℕ} {E : Finset ℕ}
    (hE : E ⊆ pieceBase hB σ lo hi) :
    E ∩ selectedCarrier (fullBase N hB σ) hB₀ τ ⊆
      pieceBase (Nat.mul_pos hB hB₀) (compMask hB σ hB₀ τ) lo hi := by
  rw [pieceBase_compMask]
  exact inter_subset_inter_right hE

/-- The sources of the thinned sub-host are the selected sources of the sub-host. -/
theorem thinHost_sources {B B₀ : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (hB₀ : 0 < B₀)
    (τ : Mask (fullBase N hB σ) B₀) (lo hi : ℕ) (E : Finset ℕ)
    (w : Fin N → Option (Fin (k + 1))) (t : ℕ) :
    (thinHost hB σ lo hi E hB₀ τ).sources w t =
      selectedSources ((subHost hB σ lo hi E).sources w t) hB₀ τ := by
  ext e
  simp only [Node.sources, selectedSources, eligibleSources, subHost, mem_filter, mem_inter]
  exact ⟨fun h => ⟨mem_filter.mpr ⟨h.1, h.2.1⟩, h.2.2⟩,
    fun h => ⟨(mem_filter.mp h.1).1, (mem_filter.mp h.1).2, h.2⟩⟩

/-- The outgoing volume of the thinned sub-host averages to `U / B₀` over the fresh masks. -/
theorem thinHost_volume_average {B B₀ : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (hB₀ : 0 < B₀) (lo hi : ℕ) {E : Finset ℕ} (hE : E ⊆ fullBase N hB σ)
    (w : Fin N → Option (Fin (k + 1))) (u : ℕ) :
    stratifiedAverage (fun τ : Mask (fullBase N hB σ) B₀ =>
        sourceVolume u (thinHost hB σ lo hi E hB₀ τ) w) =
      sourceVolume u (subHost hB σ lo hi E) w / B₀ := by
  exact jonesVolume_average w hB₀ u lo hi hE

/-- At block size one every address is selected: the thinned host is the host. -/
theorem thinHost_one_sources {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B)
    (τ : Mask (fullBase N hB σ) 1) (lo hi : ℕ) {E : Finset ℕ} (hE : E ⊆ fullBase N hB σ)
    (w : Fin N → Option (Fin (k + 1))) (t : ℕ) :
    (thinHost hB σ lo hi E Nat.one_pos τ).sources w t = (subHost hB σ lo hi E).sources w t := by
  rw [thinHost_sources]
  refine filter_true_of_mem fun e he => ?_
  have hz : e.start ∈ fullBase N hB σ := hE (mem_filter.mp he).2
  exact mem_selectedCarrier.mpr ⟨hz, Subsingleton.elim _ _⟩

/-- The trivial mask at block size one. -/
def oneMask (N : ℕ) : Mask (denseBase N) 1 := fun _ => 0

/-- At scale one the base of `[lo, hi]` is all of `[lo, hi)`. -/
theorem pieceBase_one {lo hi : ℕ} (hhi : hi ≤ N - 1) :
    pieceBase Nat.one_pos (oneMask N) lo hi = Ico lo hi := by
  ext z
  unfold pieceBase
  rw [mem_filter, mem_Ico]
  change z ∈ selectedCarrier (denseBase N) Nat.one_pos (oneMask N) ∧ _ ↔ _
  rw [mem_selectedCarrier]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · rintro ⟨h1, h2⟩
    exact ⟨⟨mem_range.mpr (by omega), Subsingleton.elim _ _⟩, h1, h2⟩

/-- Every sub-host base lies in the scale-one base. -/
theorem pieceBase_subset_one {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) {lo hi : ℕ}
    (hhi : hi ≤ N - 1) : pieceBase hB σ lo hi ⊆ pieceBase Nat.one_pos (oneMask N) lo hi := by
  rw [pieceBase_one hhi]
  intro z hz
  obtain ⟨-, h1, h2⟩ := mem_filter.mp hz
  exact mem_Ico.mpr ⟨h1, h2⟩

/-- A sub-host of length `L` has more than `L / B - 2` base addresses: `L < B (k + 2)`. -/
theorem length_lt_pieceBase {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) {lo hi : ℕ}
    (hhi : hi ≤ N - 1) : hi - lo < B * ((pieceBase hB σ lo hi).card + 2) := by
  have e1 := Nat.div_add_mod' hi B
  have e2 := Nat.div_add_mod' lo B
  have m1 := Nat.mod_lt hi hB
  have m2 := Nat.mod_lt lo hB
  have hsub : (Ico (lo / B + 1) (hi / B)).image (fun g => g * B + maskDigit σ g) ⊆
      pieceBase hB σ lo hi := by
    intro y hy
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hy
    obtain ⟨hag, hgb⟩ := mem_Ico.mp hg
    have hd := maskDigit_lt hB σ g
    have h1 : (lo / B + 1) * B ≤ g * B := Nat.mul_le_mul_right B hag
    have h2 : (g + 1) * B ≤ hi / B * B := Nat.mul_le_mul_right B hgb
    rw [Nat.add_mul, one_mul] at h1 h2
    exact mem_filter.mpr ⟨(mem_fullBase hB σ).mpr ⟨by omega, by rw [mulAdd_div hd, mulAdd_mod hd]⟩,
      by omega, by omega⟩
  have hcard : ((Ico (lo / B + 1) (hi / B)).image fun g => g * B + maskDigit σ g).card =
      hi / B - (lo / B + 1) := by
    rw [card_image_of_injOn, Nat.card_Ico]
    intro g _ g' _ h
    exact (mulAdd_inj (maskDigit_lt hB σ g) (maskDigit_lt hB σ g') h).1
  have hle : hi / B - (lo / B + 1) ≤ (pieceBase hB σ lo hi).card := hcard ▸ card_le_card hsub
  have hmul := Nat.mul_le_mul_right B hle
  have hsplit : hi / B * B ≤ (hi / B - (lo / B + 1)) * B + (lo / B + 1) * B := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right B (by omega)
  rw [Nat.add_mul, one_mul] at hsplit
  rw [Nat.mul_comm, Nat.add_mul]
  omega

/-- The sources of a sub-host do not depend on its base. -/
theorem subHost_sources_eq {B B' : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (hB' : 0 < B')
    (σ' : Mask (denseBase N) B') (lo hi : ℕ) (E : Finset ℕ) (w : Fin N → Option (Fin (k + 1)))
    (t : ℕ) : (subHost hB σ lo hi E).sources w t = (subHost hB' σ' lo hi E).sources w t := rfl

/-- The outgoing volume of a sub-host does not depend on its base. -/
theorem subHost_volume_eq {B B' : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) (hB' : 0 < B')
    (σ' : Mask (denseBase N) B') (lo hi : ℕ) (E : Finset ℕ) (w : Fin N → Option (Fin (k + 1)))
    (u : ℕ) : sourceVolume u (subHost hB σ lo hi E) w = sourceVolume u (subHost hB' σ' lo hi E) w :=
  rfl

end MonoidProduct.Jones.SourceSampling
