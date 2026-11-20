/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.LiftSampler

/-!
# Continuation children of the sub-hosts of a thinned dense host

Finite facts used by the lifting (`jl:lifting`) about the weighted continuation of
`Continuation` on the hosts of `NodeDuals`.

* `start_lt_finish`: at a level `t ≥ 1` every event starts strictly before it ends.
* `targets_card_le`: there are at most as many targets (eligible level-`(t+1)` events) as sources
  (eligible level-`t` events).
* `leftBase_pieceBase`, `rightBase_pieceBase`: the children of a node whose base is the thinned
  base on its interval have the thinned base on their intervals, so the hosts of `NodeDuals` are
  closed under continuation.
* `leftChild_sources_card`, `rightChild_sources_card`: at a pair split with pivot of rank `j`
  among the `s` eligible sources, the children keep `j - 1` and `s - j` sources;
  `sourceRank_of_isEnd`: the last source has rank `s`.
* `sources_eq_empty_of_base`, `targets_eq_empty_of_base`: a node with an empty base has neither
  sources nor targets.
* `leftEligible_card_lt`, `rightEligible_card_lt`, `endEligible_card_lt`: every child of a pair
  split or an END with an eligible pivot has fewer eligible starts.
-/

set_option linter.unusedSectionVars false

namespace MonoidProduct.Jones.Lifting

open Finset MonoidProduct.FixedHeight.CarrierThinning
open Continuation SourceDetector DenseHost EligibleFinding EventHierarchy SplitCounts Volumes

variable {k N : ℕ}

/-- At a level `t ≥ 1`, every event starts strictly before it ends. -/
theorem start_lt_finish {w : Fin N → Option (Fin (k + 1))} {t A B : ℕ} (ht : 1 ≤ t) {e : Hull}
    (he : e ∈ intervalEvents w t A B) : e.start < e.finish := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  rw [intervalEvents_succ, mem_next] at he
  obtain ⟨a, b, hc, -, rfl⟩ := he
  have hb := intervalEvents_valid w t' A B b hc.2.1
  change a.start < b.finish
  have := hc.2.2.1
  omega

/-- The starts of the targets are starts of sources. -/
private theorem target_start_mem {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x : Node} {g : Hull}
    (hg : g ∈ x.targets w t) : ∃ e ∈ x.sources w t, e.start = g.start := by
  obtain ⟨e, f, hc, -, hE, rfl⟩ := (mem_targets_iff w t x g).mp hg
  exact ⟨e, mem_filter.mpr ⟨hc.1, hE⟩, rfl⟩

/-- There are at most as many targets as sources. -/
theorem targets_card_le (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (x : Node) :
    (x.targets w t).card ≤ (x.sources w t).card := by
  have hinjT : Set.InjOn Hull.start (x.targets w t : Set Hull) := by
    intro g hg g' hg' h
    exact (intervalEvents_strictlyOrdered w (t + 1) x.lo x.hi).1 g (mem_filter.mp hg).1 g'
      (mem_filter.mp hg').1 h
  have hinjS : Set.InjOn Hull.start (x.sources w t : Set Hull) := by
    intro g hg g' hg' h
    exact (intervalEvents_strictlyOrdered w t x.lo x.hi).1 g (mem_filter.mp hg).1 g'
      (mem_filter.mp hg').1 h
  rw [← card_image_of_injOn hinjT, ← card_image_of_injOn hinjS]
  refine card_le_card fun z hz => ?_
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hz
  obtain ⟨e, he, hs⟩ := target_start_mem hg
  exact mem_image.mpr ⟨e, he, hs⟩

/-- A node with a target has a source. -/
theorem sources_pos_of_targets_pos {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x : Node}
    (h : 0 < (x.targets w t).card) : 0 < (x.sources w t).card :=
  h.trans_le (targets_card_le w t x)

/-- The left base of a node whose base is the thinned base on `[lo, hi)` is the thinned base on
`[lo, en(e))`. -/
theorem leftBase_pieceBase {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) {lo hi : ℕ}
    {e : Hull} (he : e.finish ≤ hi) :
    leftBase (pieceBase hB σ lo hi) e = pieceBase hB σ lo e.finish := by
  ext z
  simp only [leftBase, pieceBase, mem_filter]
  constructor
  · rintro ⟨⟨hz, h1, -⟩, h3⟩
    exact ⟨hz, h1, h3⟩
  · rintro ⟨hz, h1, h3⟩
    exact ⟨⟨hz, h1, by omega⟩, h3⟩

/-- The right base of a node whose base is the thinned base on `[lo, hi)` is the thinned base on
`[st(f), hi)`. -/
theorem rightBase_pieceBase {B : ℕ} (hB : 0 < B) (σ : Mask (denseBase N) B) {lo hi : ℕ}
    {f : Hull} (hf : lo ≤ f.start) :
    rightBase (pieceBase hB σ lo hi) f = pieceBase hB σ f.start hi := by
  ext z
  simp only [rightBase, pieceBase, mem_filter]
  constructor
  · rintro ⟨⟨hz, -, h2⟩, h3⟩
    exact ⟨hz, h3, h2⟩
  · rintro ⟨hz, h1, h2⟩
    exact ⟨⟨hz, by omega, h2⟩, h1⟩

/-- The eligible sources of `x` starting at or before `e` are those starting before `e`, and `e`
itself when it is an eligible source. -/
private theorem filter_le_eq {S : Finset Hull} {e : Hull} (he : e ∈ S)
    (hord : ∀ g ∈ S, g.start = e.start → g = e) :
    S.filter (fun g => g.start ≤ e.start) = insert e (S.filter fun g => g.start < e.start) := by
  ext g
  simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨hg, hle⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inr ⟨hg, hlt⟩
    · exact Or.inl (hord g hg heq)
  · rintro (rfl | ⟨hg, hlt⟩)
    · exact ⟨he, le_rfl⟩
    · exact ⟨hg, hlt.le⟩

/-- At a pair split the left child keeps the `j - 1` eligible sources before the pivot, `j` its
rank. -/
theorem leftChild_sources_card {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x : Node} {e f : Hull}
    (hx : x.Valid) (h : IsPairSplit w t x e f) :
    ((x.leftChild e f).sources w t).card + 1 = sourceRank w t x e := by
  obtain ⟨hcon, ha, -⟩ := h
  have key := left_eligibleSources_eq (intervalEvents_valid w t x.lo x.hi)
    (intervalEvents_strictlyOrdered w t x.lo x.hi) hcon hx.2.2 (P := x.base)
  have hwin : leftSources (intervalEvents w t x.lo x.hi) e = intervalEvents w t x.lo e.finish := by
    rw [leftSources_eq_window (within_intervalEvents w t x.lo x.hi) e,
      window_intervalEvents w t le_rfl ((within_intervalEvents w t x.lo x.hi) e hcon.1).2]
  rw [hwin] at key
  have hS : e ∈ x.sources w t := mem_filter.mpr ⟨hcon.1, ha⟩
  have hord : ∀ g ∈ x.sources w t, g.start = e.start → g = e := fun g hg hge =>
    (intervalEvents_strictlyOrdered w t x.lo x.hi).1 g (mem_filter.mp hg).1 e hcon.1 hge
  unfold sourceRank
  rw [filter_le_eq hS hord, card_insert_of_notMem (by simp)]
  change (eligibleSources (intervalEvents w t x.lo e.finish)
    (leftEligible x.base x.eligible e f)).card + 1 = _
  rw [key]
  rfl

/-- At a pair split the right child keeps the `s - j` eligible sources after the pivot, `j` its
rank. -/
theorem rightChild_sources_card {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x : Node}
    {e f : Hull} (hx : x.Valid) (h : IsPairSplit w t x e f) :
    ((x.rightChild e f).sources w t).card + sourceRank w t x e = (x.sources w t).card := by
  have hL := leftChild_sources_card hx h
  have hsum := pairSplit_sources hx h
  omega

/-- The last eligible source has rank `s`. -/
theorem sourceRank_of_isEnd {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x : Node} {e : Hull}
    (h : IsEnd w t x e) : sourceRank w t x e = (x.sources w t).card := by
  unfold sourceRank
  congr 1
  refine filter_true_of_mem fun g hg => h.2.2 g (mem_filter.mp hg).1

/-- A valid node with an empty base has no sources. -/
theorem sources_eq_empty_of_base {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x : Node}
    (hE : x.eligible ⊆ x.base) (h : x.base = ∅) : x.sources w t = ∅ := by
  refine eq_empty_of_forall_notMem fun g hg => ?_
  have := hE (mem_filter.mp hg).2
  rw [h] at this
  exact notMem_empty _ this

/-- A valid node with an empty base has no targets. -/
theorem targets_eq_empty_of_base {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x : Node}
    (hE : x.eligible ⊆ x.base) (h : x.base = ∅) : x.targets w t = ∅ := by
  refine eq_empty_of_forall_notMem fun g hg => ?_
  have := hE (mem_filter.mp hg).2
  rw [h] at this
  exact notMem_empty _ this

/-- The left child of an eligible pivot has fewer eligible starts. -/
theorem leftEligible_card_lt (P : Finset ℕ) {E : Finset ℕ} {e f : Hull} (ha : e.start ∈ E) :
    (leftEligible P E e f).card < E.card := by
  refine card_lt_card ((ssubset_iff_of_subset fun z hz => ?_).mpr ⟨e.start, ha, ?_⟩)
  · exact (mem_inter.mp (mem_filter.mp hz).1).1
  · intro hm
    exact (mem_filter.mp hm).2.2 rfl

/-- The right child of an eligible pivot before the successor has fewer eligible starts. -/
theorem rightEligible_card_lt (P : Finset ℕ) {E : Finset ℕ} {e f : Hull} (ha : e.start ∈ E)
    (hlt : e.start < f.start) : (rightEligible P E f).card < E.card := by
  refine card_lt_card ((ssubset_iff_of_subset inter_subset_left).mpr ⟨e.start, ha, ?_⟩)
  intro hm
  have := (mem_filter.mp (mem_inter.mp hm).2).2
  omega

/-- The END child of an eligible pivot has fewer eligible starts. -/
theorem endEligible_card_lt (P : Finset ℕ) {E : Finset ℕ} {e : Hull} (ha : e.start ∈ E) :
    (endEligible P E e).card < E.card := by
  refine card_lt_card ((ssubset_iff_of_subset fun z hz => ?_).mpr ⟨e.start, ha, ?_⟩)
  · exact (mem_inter.mp (mem_erase.mp hz).2).1
  · intro hm
    exact (mem_erase.mp hm).1 rfl

end MonoidProduct.Jones.Lifting
