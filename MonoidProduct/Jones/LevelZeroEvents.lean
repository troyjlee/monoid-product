/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.CompositeThinning
import MonoidProduct.Jones.Lifting

/-!
# Level-zero sources and the tools of the level-zero sampler

`square-root-products-and-optimization.tex`, section `ja:base`: at source level zero the sources
of a host are its eligible active letters, and a level-one event is a physically consecutive
pair of active letters whose product has rank at most `p_1 = k - 2` (the Jones bridge relation).

* Level-zero events (`mem_intervalEvents_zero`): the singleton hulls `[z, z]` of the active
  letters of the host.  The eligible sources are the eligible active letters (`sources_zero`,
  `sourceCount_zero`).
* Consecutive active letters (`consecutive_zero`, `isEnd_zero`), and the bridge of such a pair:
  with only identity letters between them, the product is the product of the two hooks
  (`hookProd_gap`), so the bridge is the relation `bridgeR` of the two letters
  (`rankBridge_zero_iff`).
* Outgoing spans (`outSpan_zero_of_next`, `outSpan_zero_of_last`): the distance from an active
  letter to the next active letter of the host, or to its right end; `U_1` is their sum over the
  eligible active letters (`sourceVolume_one_eq`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.LevelOne

open Finset QuantumQueryComplexity MonoidProduct.Infix MonoidProduct.Infix.CappedQueryStopped
open Continuation SourceDetector EligibleFinding EventHierarchy Volumes
open scoped BigOperators

variable {k N : ℕ}

/-! ### Level-zero events -/

theorem mem_activePositions (w : Fin N → Option (Fin (k + 1))) (z : ℕ) :
    z ∈ activePositions w ↔ ∃ h : z < N, (w ⟨z, h⟩).isSome = true := by
  simp only [activePositions, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, hi⟩
  · rintro ⟨h, hw⟩
    exact ⟨⟨z, h⟩, hw, rfl⟩

/-- The level-zero events of a host are the singleton hulls of its active letters. -/
theorem mem_intervalEvents_zero (w : Fin N → Option (Fin (k + 1))) (lo hi : ℕ) (e : Hull) :
    e ∈ intervalEvents w 0 lo hi ↔
      e.finish = e.start ∧ e.start ∈ activePositions w ∧ lo ≤ e.start ∧ e.start ≤ hi := by
  rw [intervalEvents, jonesEvents_eq_level]
  change e ∈ window ((activePositions w).image pointHull) lo hi ↔ _
  simp only [window, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h1, h2⟩
    exact ⟨rfl, ha, h1, h2⟩
  · rintro ⟨hfs, ha, h1, h2⟩
    exact ⟨⟨e.start, ha, Hull.ext rfl hfs.symm⟩, h1, hfs ▸ h2⟩

/-- The eligible active letters of a node. -/
def eligActive (w : Fin N → Option (Fin (k + 1))) (x : Node) : Finset ℕ :=
  x.eligible.filter fun z => z ∈ activePositions w ∧ x.lo ≤ z ∧ z ≤ x.hi

/-- The eligible level-zero sources are the singleton hulls of the eligible active letters. -/
theorem sources_zero (w : Fin N → Option (Fin (k + 1))) (x : Node) :
    x.sources w 0 = (eligActive w x).image pointHull := by
  ext e
  simp only [Node.sources, eligibleSources, mem_filter, mem_intervalEvents_zero, eligActive,
    mem_image]
  constructor
  · rintro ⟨⟨hfs, ha, h1, h2⟩, hE⟩
    exact ⟨e.start, ⟨hE, ha, h1, h2⟩, Hull.ext rfl hfs.symm⟩
  · rintro ⟨z, ⟨hE, ha, h1, h2⟩, rfl⟩
    exact ⟨⟨rfl, ha, h1, h2⟩, hE⟩

/-- `s = r_0` counts the eligible active letters. -/
theorem sourceCount_zero (w : Fin N → Option (Fin (k + 1))) (x : Node) :
    sourceCount 0 x w = (eligActive w x).card := by
  rw [sourceCount, sources_zero, card_image_of_injective _ fun a b h => congrArg Hull.start h]

/-! ### Consecutive active letters and the bridge -/

/-- The Jones bridge relation of two hook letters: their product has rank at most
`p_1 = k - 2`. -/
def bridgeR (a b : Fin (k + 1)) : Prop :=
  (Diagram.hookLetter (k + 2) (some a) * Diagram.hookLetter (k + 2) (some b)).rank + 4 ≤ k + 2

/-- With only identity letters strictly between them, the product of `w_i ⋯ w_j` is the product
of the two end letters. -/
theorem hookProd_gap (w : Fin N → Option (Fin (k + 1))) {i j : Fin N} (hij : i < j)
    (hgap : ∀ z : Fin N, i < z → z < j → w z = none) :
    hookProd w i j = Diagram.hookLetter (k + 2) (w i) * Diagram.hookLetter (k + 2) (w j) := by
  have hij' : i.val < j.val := hij
  rw [hookProd_eq_winProd, winProd,
    ← rangeProd_split _ (Nat.le_succ i.val) (by omega : i.val + 1 ≤ j.val + 1),
    ← rangeProd_split _ (Nat.succ_le_of_lt hij') (Nat.le_succ j.val),
    rangeProd_singleton _ i.isLt, rangeProd_singleton _ j.isLt]
  have hmid : rangeProd (fun z => Diagram.hookLetter (k + 2) (w z)) (i.val + 1) j.val = 1 := by
    rw [rangeProd]
    refine List.prod_eq_one fun m hm => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    rw [List.mem_range] at hd
    have hlt : i.val + 1 + d < N := by omega
    rw [padAt_of_lt _ hlt, hgap ⟨_, hlt⟩ (Fin.lt_def.mpr (by simp; omega))
      (Fin.lt_def.mpr (by simp; omega))]
    rfl
  rw [hmid, one_mul]

/-- The level-zero bridge of two consecutive active letters is the relation of their letters. -/
theorem rankBridge_zero_iff (w : Fin N → Option (Fin (k + 1))) {i j : Fin N} {a b : Fin (k + 1)}
    (hij : i < j) (hi : w i = some a) (hj : w j = some b)
    (hgap : ∀ z : Fin N, i < z → z < j → w z = none) :
    rankBridge w 0 ⟨i, i⟩ ⟨j, j⟩ ↔ bridgeR a b := by
  change (hookProd w i j).rank + 2 * (0 + 2) ≤ k + 2 ↔ _
  rw [hookProd_gap w hij hgap, hi, hj]
  rfl

/-- Two active letters of the host with only identity letters between them are consecutive
level-zero events. -/
theorem consecutive_zero (w : Fin N → Option (Fin (k + 1))) {lo hi : ℕ} {i j : Fin N}
    (hlo : lo ≤ i.val) (hij : i < j) (hjhi : j.val ≤ hi) (hia : (w i).isSome = true)
    (hja : (w j).isSome = true) (hgap : ∀ z : Fin N, i < z → z < j → w z = none) :
    Consecutive (intervalEvents w 0 lo hi) ⟨i, i⟩ ⟨j, j⟩ := by
  have hij' : i.val < j.val := hij
  refine ⟨(mem_intervalEvents_zero w lo hi _).mpr
      ⟨rfl, (mem_activePositions w _).mpr ⟨i.isLt, hia⟩, hlo, by dsimp only; omega⟩,
    (mem_intervalEvents_zero w lo hi _).mpr
      ⟨rfl, (mem_activePositions w _).mpr ⟨j.isLt, hja⟩, by dsimp only; omega, hjhi⟩, hij', ?_⟩
  intro g hg hig
  obtain ⟨-, hga, -, -⟩ := (mem_intervalEvents_zero w lo hi g).mp hg
  obtain ⟨hN, hsome⟩ := (mem_activePositions w _).mp hga
  by_contra hlt
  rw [hgap ⟨g.start, hN⟩ hig (lt_of_not_ge hlt)] at hsome
  exact absurd hsome (by simp)

/-- An active letter of the host followed by identity letters up to the right end is the last
level-zero event. -/
theorem last_zero (w : Fin N → Option (Fin (k + 1))) {lo hi : ℕ} {i : Fin N} (hlo : lo ≤ i.val)
    (hihi : i.val ≤ hi) (hia : (w i).isSome = true)
    (hgap : ∀ z : Fin N, i < z → z.val ≤ hi → w z = none) :
    (⟨i, i⟩ : Hull) ∈ intervalEvents w 0 lo hi ∧
      ∀ g ∈ intervalEvents w 0 lo hi, g.start ≤ i.val := by
  refine ⟨(mem_intervalEvents_zero w lo hi _).mpr
      ⟨rfl, (mem_activePositions w _).mpr ⟨i.isLt, hia⟩, hlo, hihi⟩, ?_⟩
  intro g hg
  obtain ⟨-, hga, -, hghi⟩ := (mem_intervalEvents_zero w lo hi g).mp hg
  obtain ⟨hN, hsome⟩ := (mem_activePositions w _).mp hga
  by_contra hlt
  rw [hgap ⟨g.start, hN⟩ (lt_of_not_ge hlt) hghi] at hsome
  exact absurd hsome (by simp)

/-! ### Outgoing spans -/

/-- The outgoing span of an active letter followed (after identity letters) by an active letter
`j` of the host is `j - i`. -/
theorem outSpan_zero_of_next (w : Fin N → Option (Fin (k + 1))) {lo hi : ℕ} {i j : Fin N}
    (hlo : lo ≤ i.val) (hij : i < j) (hjhi : j.val ≤ hi) (hja : (w j).isSome = true)
    (hgap : ∀ z : Fin N, i < z → z < j → w z = none) :
    outSpan (intervalEvents w 0 lo hi) hi ⟨i, i⟩ = j.val - i.val := by
  have hij' : i.val < j.val := hij
  have hj : (⟨j, j⟩ : Hull) ∈ intervalEvents w 0 lo hi := (mem_intervalEvents_zero w lo hi _).mpr
    ⟨rfl, (mem_activePositions w _).mpr ⟨j.isLt, hja⟩, by dsimp only; omega, hjhi⟩
  have hend : outEnd (intervalEvents w 0 lo hi) hi ⟨i, i⟩ = j.val := by
    refine le_antisymm (outEnd_le_finish hj hij') ((le_fold_min _).mpr ⟨hjhi, ?_⟩)
    intro g hg
    obtain ⟨hgS, hig⟩ := mem_filter.mp hg
    obtain ⟨hfs, hga, -, -⟩ := (mem_intervalEvents_zero w lo hi g).mp hgS
    obtain ⟨hN, hsome⟩ := (mem_activePositions w _).mp hga
    rw [hfs]
    by_contra hlt
    rw [hgap ⟨g.start, hN⟩ hig (lt_of_not_ge hlt)] at hsome
    exact absurd hsome (by simp)
  rw [outSpan, hend]

/-- The outgoing span of the last active letter `i` of the host is `hi - i`. -/
theorem outSpan_zero_of_last (w : Fin N → Option (Fin (k + 1))) {lo hi : ℕ} {i : Fin N}
    (hgap : ∀ z : Fin N, i < z → z.val ≤ hi → w z = none) :
    outSpan (intervalEvents w 0 lo hi) hi ⟨i, i⟩ = hi - i.val := by
  have hend : outEnd (intervalEvents w 0 lo hi) hi ⟨i, i⟩ = hi := by
    refine outEnd_of_last fun g hg => ?_
    obtain ⟨-, hga, -, hghi⟩ := (mem_intervalEvents_zero w lo hi g).mp hg
    obtain ⟨hN, hsome⟩ := (mem_activePositions w _).mp hga
    by_contra hlt
    rw [hgap ⟨g.start, hN⟩ (lt_of_not_ge hlt) hghi] at hsome
    exact absurd hsome (by simp)
  rw [outSpan, hend]

/-- `U_1` is the sum of the outgoing spans of the eligible active letters. -/
theorem sourceVolume_one_eq (w : Fin N → Option (Fin (k + 1))) (x : Node) :
    sourceVolume 1 x w =
      ∑ z ∈ eligActive w x, ((outSpan (intervalEvents w 0 x.lo x.hi) x.hi ⟨z, z⟩ : ℕ) : ℝ) := by
  rw [sourceVolume, Node.outVolume, jonesVolume, Volumes.volume, sum_range_one, levelVolume]
  change ((∑ e ∈ x.sources w 0, outSpan (intervalEvents w 0 x.lo x.hi) x.hi e : ℕ) : ℝ) = _
  rw [sources_zero, sum_image fun a _ b _ h => congrArg Hull.start h, Nat.cast_sum]
  rfl

end MonoidProduct.Jones.LevelOne
