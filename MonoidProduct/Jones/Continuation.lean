/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.EventsHook
import MonoidProduct.Jones.SplitCounts

/-!
# Weighted continuation geometry for Jones events

Source: `jones.tex`, `lem:volumes` and `lem:overlap`, instantiated with the actual events of a
hook–identity word `w` (`jonesEvents`).  The level-`q` events of a closed physical interval
`[A, B]` are the events of `w` contained in it (`intervalEvents`); by restriction locality they
are the events of the word restricted to `[A, B]` (`intervalEvents_eq_level`).

A continuation `Node` is a closed physical interval `[lo, hi]` with a public base, an eligible
set of starts and public depths.  At source level `t`:

* its sources are the level-`t` events with eligible starts (count `s`), and its targets are the
  level-`(t+1)` events with eligible starts (count `r`), i.e. consecutive level-`t` pairs with a
  rank bridge and an eligible first start (`mem_targets_iff`);
* a pair split (`IsPairSplit`) at consecutive level-`t` events `e, f` with a nontarget bridge and
  an eligible start of `e` has children `[lo, en(e)]` and `[st(f), hi]` with full bases,
  eligibilities `leftEligible`, `rightEligible`, and depths incremented at duplicated addresses;
* an END (`IsEnd`) at the last level-`t` event `e` with an eligible start has the single child
  `[lo, en(e)]`, eligibility `endEligible` and unchanged depths.

Proved (`lem:overlap`, equation `budgets`): `s_L + s_R = s - 1`, `r_L + r_R = r`,
`K_L + K_R ≤ K`, `U_L + U_R ≤ U` for the outgoing volume of every level count, admissibility of
both children, and the END analogues.  Every step keeps the interval inside its parent and
strictly decreases the eligible set, so continuation is well founded (`continues_wellFounded`).
For `lem:volumes`: `2 U_t ≤ t (t + 1) (hi - lo)` (`jonesVolume_le`), restriction never increases
an outgoing span, subadditivity over children with disjoint eligibility, and the thinning
average.
-/

namespace MonoidProduct.Jones.Continuation

open Finset EventHierarchy Volumes SplitCounts MonoidProduct.M2
open MonoidProduct.FixedHeight.CarrierThinning

variable {k N : ℕ}

private theorem strictlyOrdered_of_subset {S T : Finset Hull} (h : StrictlyOrdered S)
    (hT : T ⊆ S) : StrictlyOrdered T :=
  ⟨fun e he f hf => h.1 e (hT he) f (hT hf), fun e he f hf => h.2 e (hT he) f (hT hf)⟩

private theorem jonesEvents_valid (w : Fin N → Option (Fin (k + 1))) (q : ℕ) :
    ∀ e ∈ jonesEvents w q, e.start ≤ e.finish := by
  rw [jonesEvents_eq_level]
  exact level_valid _ _ q

private theorem jonesEvents_crossing_le (w : Fin N → Option (Fin (k + 1))) (q m : ℕ) :
    ((jonesEvents w q).filter fun e => e.start ≤ m ∧ m < e.finish).card ≤ q := by
  rw [jonesEvents_eq_level]
  let L := EventHierarchy.level (activePositions w) (rankBridge w) q
  refine (card_le_card ?_).trans
    (level_crossing_card_le (activePositions w) (L.image Hull.start) (rankBridge w) q m)
  intro g hg
  rw [mem_filter] at hg
  simp only [crossing, eligibleSources, Crosses, mem_filter, mem_image]
  exact ⟨⟨hg.1, g, hg.1, rfl⟩, hg.2⟩

/-- The level-`q` events of `w` inside the closed physical interval `[A, B]`. -/
def intervalEvents (w : Fin N → Option (Fin (k + 1))) (q A B : ℕ) : Finset Hull :=
  window (jonesEvents w q) A B

/-- The interval events are the events of the word restricted to `[A, B]`. -/
theorem intervalEvents_eq_level (w : Fin N → Option (Fin (k + 1))) (q A B : ℕ) :
    intervalEvents w q A B =
      EventHierarchy.level ((activePositions w).filter fun i => A ≤ i ∧ i ≤ B)
        (rankBridge w) q := by
  rw [intervalEvents, window_eq_restrict]
  exact (jonesEvents_restrict w q A B).symm

/-- Level-`(t+1)` interval events are the rank-bridge consecutive pairs of level-`t` ones. -/
theorem intervalEvents_succ (w : Fin N → Option (Fin (k + 1))) (t A B : ℕ) :
    intervalEvents w (t + 1) A B = next (intervalEvents w t A B) (rankBridge w t) := by
  rw [intervalEvents, intervalEvents, window_eq_restrict, window_eq_restrict,
    jonesEvents_eq_level, jonesEvents_eq_level]
  exact (next_restrict (level_strictlyOrdered _ _ t) _ A B).symm

theorem intervalEvents_strictlyOrdered (w : Fin N → Option (Fin (k + 1))) (q A B : ℕ) :
    StrictlyOrdered (intervalEvents w q A B) := by
  exact strictlyOrdered_of_subset (jonesEvents_strictlyOrdered w q) (window_subset _ A B)

theorem intervalEvents_valid (w : Fin N → Option (Fin (k + 1))) (q A B : ℕ) :
    ∀ e ∈ intervalEvents w q A B, e.start ≤ e.finish := by
  intro e he
  exact jonesEvents_valid w q e (window_subset _ A B he)

theorem within_intervalEvents (w : Fin N → Option (Fin (k + 1))) (q A B : ℕ) :
    Within (intervalEvents w q A B) A B := within_window _ A B

/-- Restricting interval events to a subinterval gives the subinterval's events. -/
theorem window_intervalEvents (w : Fin N → Option (Fin (k + 1))) (q : ℕ) {A B A' B' : ℕ}
    (hA : A ≤ A') (hB : B' ≤ B) :
    window (intervalEvents w q A B) A' B' = intervalEvents w q A' B' := by
  exact window_window hA hB

/-- At most `q` level-`q` events cross any cut. -/
theorem intervalEvents_crossing_le (w : Fin N → Option (Fin (k + 1))) (q A B m : ℕ) :
    ((intervalEvents w q A B).filter fun e => e.start ≤ m ∧ m < e.finish).card ≤ q := by
  exact (card_le_card (filter_subset_filter _ (window_subset _ A B))).trans
    (jonesEvents_crossing_le w q m)

/-! ### Outgoing volumes of Jones events (`lem:volumes`) -/

/-- `U_t(J, E)` for the events of `w` on `J = [A, B]`. -/
def jonesVolume (w : Fin N → Option (Fin (k + 1))) (t A B : ℕ) (E : Finset ℕ) : ℕ :=
  volume (jonesEvents w) t A B E

/-- `U_t ≤ C_t L` with `C_t = t (t + 1) / 2` and `L = B - A`. -/
theorem jonesVolume_le (w : Fin N → Option (Fin (k + 1))) (t A B : ℕ) (E : Finset ℕ) :
    2 * jonesVolume w t A B E ≤ t * (t + 1) * (B - A) := by
  exact Volumes.volume_le (jonesEvents_strictlyOrdered w) (jonesEvents_valid w)
    (jonesEvents_crossing_le w) t A B E

/-- A retained event's outgoing span never increases under interval restriction. -/
theorem outSpan_intervalEvents_le (w : Fin N → Option (Fin (k + 1))) (q : ℕ) {A B A' B' : ℕ}
    (hA : A ≤ A') (hB : B' ≤ B) {e : Hull} (he : A' ≤ e.start) :
    outSpan (intervalEvents w q A' B') B' e ≤ outSpan (intervalEvents w q A B) B e := by
  exact outSpan_window_le _ hA hB he

/-- Children with disjoint eligibility inside the parent have total volume at most the
parent's, even if they overlap physically. -/
theorem jonesVolume_children_le {ι : Type*} (w : Fin N → Option (Fin (k + 1))) (t A B : ℕ)
    (E : Finset ℕ) (I : Finset ι) (lo hi : ι → ℕ) (Ech : ι → Finset ℕ)
    (hlo : ∀ j ∈ I, A ≤ lo j) (hhi : ∀ j ∈ I, hi j ≤ B)
    (hdisj : (I : Set ι).PairwiseDisjoint Ech) (hsub : ∀ j ∈ I, Ech j ⊆ E) :
    ∑ j ∈ I, jonesVolume w t (lo j) (hi j) (Ech j) ≤ jonesVolume w t A B E := by
  exact volume_children_le _ t A B E I lo hi Ech hlo hhi hdisj hsub

/-- Thinning eligibility by an independent public mask divides the expected volume by `D`. -/
theorem jonesVolume_average (w : Fin N → Option (Fin (k + 1))) {P : Finset ℕ} {D : ℕ} (hD : 0 < D)
    (t A B : ℕ) {E : Finset ℕ} (hEP : E ⊆ P) :
    stratifiedAverage
        (fun σ : Mask P D => (jonesVolume w t A B (E ∩ selectedCarrier P hD σ) : ℝ)) =
      (jonesVolume w t A B E : ℝ) / D := by
  exact volume_average hD _ t A B hEP

/-! ### Continuation nodes -/

/-- A continuation node: the closed physical interval `[lo, hi]`, its public base, its eligible
starts and its public depths. -/
structure Node where
  lo : ℕ
  hi : ℕ
  base : Finset ℕ
  eligible : Finset ℕ
  depth : ℕ → ℕ

namespace Node

/-- The base lies in `[lo, hi)` and the eligible starts lie in the base. -/
def Valid (x : Node) : Prop :=
  x.lo ≤ x.hi ∧ (∀ z ∈ x.base, x.lo ≤ z ∧ z < x.hi) ∧ x.eligible ⊆ x.base

/-- The eligible level-`t` sources (`s` is their number). -/
def sources (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (x : Node) : Finset Hull :=
  eligibleSources (intervalEvents w t x.lo x.hi) x.eligible

/-- The eligible targets: level-`(t+1)` events with eligible starts (`r` is their number). -/
def targets (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (x : Node) : Finset Hull :=
  eligibleSources (intervalEvents w (t + 1) x.lo x.hi) x.eligible

/-- The public mass `K`. -/
noncomputable def mass (x : Node) : ℝ := Jones.mass x.base x.depth

/-- The outgoing volume `U_u` of the node, for any level count `u`. -/
def outVolume (w : Fin N → Option (Fin (k + 1))) (u : ℕ) (x : Node) : ℕ :=
  jonesVolume w u x.lo x.hi x.eligible

/-- The weighted promise `d(z) + c_x(z) ≤ t + 1` for the level-`t` sources. -/
def Admissible (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (x : Node) : Prop :=
  Jones.Admissible (t + 1) (intervalEvents w t x.lo x.hi) x.base x.eligible x.depth

/-- The left child of a pair split at `e, f`. -/
def leftChild (x : Node) (e f : Hull) : Node :=
  ⟨x.lo, e.finish, leftBase x.base e, leftEligible x.base x.eligible e f, splitDepth x.depth e f⟩

/-- The right child of a pair split at `e, f`. -/
def rightChild (x : Node) (e f : Hull) : Node :=
  ⟨f.start, x.hi, rightBase x.base f, rightEligible x.base x.eligible f, splitDepth x.depth e f⟩

/-- The child of an END at `e`. -/
def endChild (x : Node) (e : Hull) : Node :=
  ⟨x.lo, e.finish, leftBase x.base e, endEligible x.base x.eligible e, x.depth⟩

end Node

/-- A valid nontarget pair at source level `t`: consecutive level-`t` events of the node whose
bridge is not a target, with an eligible pivot start. -/
def IsPairSplit (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (x : Node) (e f : Hull) : Prop :=
  Consecutive (intervalEvents w t x.lo x.hi) e f ∧ e.start ∈ x.eligible ∧ ¬ rankBridge w t e f

/-- A valid END at source level `t`: the last level-`t` event of the node, with an eligible
start. -/
def IsEnd (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (x : Node) (e : Hull) : Prop :=
  e ∈ intervalEvents w t x.lo x.hi ∧ e.start ∈ x.eligible ∧
    ∀ g ∈ intervalEvents w t x.lo x.hi, g.start ≤ e.start

/-- One continuation step at source level `t`: `Continues w t y x` says `y` is a child of `x`. -/
inductive Continues (w : Fin N → Option (Fin (k + 1))) (t : ℕ) : Node → Node → Prop
  | left {x : Node} {e f : Hull} : IsPairSplit w t x e f → Continues w t (x.leftChild e f) x
  | right {x : Node} {e f : Hull} : IsPairSplit w t x e f → Continues w t (x.rightChild e f) x
  | end_ {x : Node} {e : Hull} : IsEnd w t x e → Continues w t (x.endChild e) x

private theorem leftSources_interval {w : Fin N → Option (Fin (k + 1))} {t lo hi : ℕ}
    {e : Hull} (he : e ∈ intervalEvents w t lo hi) :
    leftSources (intervalEvents w t lo hi) e = intervalEvents w t lo e.finish := by
  rw [leftSources_eq_window (within_intervalEvents w t lo hi) e,
    window_intervalEvents w t le_rfl (within_intervalEvents w t lo hi e he).2]

private theorem rightSources_interval {w : Fin N → Option (Fin (k + 1))} {t lo hi : ℕ}
    {f : Hull} (hf : f ∈ intervalEvents w t lo hi) :
    rightSources (intervalEvents w t lo hi) f = intervalEvents w t f.start hi := by
  rw [rightSources_eq_window (within_intervalEvents w t lo hi) f,
    window_intervalEvents w t (within_intervalEvents w t lo hi f hf).1 le_rfl]

private theorem leftEligible_subset' (P E : Finset ℕ) (e f : Hull) :
    leftEligible P E e f ⊆ E := fun _ hz => (mem_inter.mp (mem_filter.mp hz).1).1

private theorem card_lt_of_subset_of_mem {A B : Finset ℕ} {a : ℕ} (h : A ⊆ B) (ha : a ∈ B)
    (hna : a ∉ A) : A.card < B.card :=
  card_lt_card ((ssubset_iff_of_subset h).mpr ⟨a, ha, hna⟩)

private theorem node_mass_nonneg (x : Node) : 0 ≤ x.mass :=
  sum_nonneg fun z _ => weight_nonneg (x.depth z)

/-- Targets are consecutive level-`t` pairs with a rank bridge and an eligible first start. -/
theorem mem_targets_iff (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (x : Node) (g : Hull) :
    g ∈ x.targets w t ↔ ∃ e f, Consecutive (intervalEvents w t x.lo x.hi) e f ∧
      rankBridge w t e f ∧ e.start ∈ x.eligible ∧ pairHull e f = g := by
  rw [Node.targets, intervalEvents_succ, eligibleSources, mem_filter, mem_next]
  constructor
  · rintro ⟨⟨e, f, hc, hb, rfl⟩, hE⟩
    exact ⟨e, f, hc, hb, hE, rfl⟩
  · rintro ⟨e, f, hc, hb, hE, rfl⟩
    exact ⟨⟨e, f, hc, hb, rfl⟩, hE⟩

/-! ### Pair splits (`lem:overlap`) -/

/-- `s_L + s_R + 1 = s`. -/
theorem pairSplit_sources {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x : Node} {e f : Hull}
    (hx : x.Valid) (h : IsPairSplit w t x e f) :
    ((x.leftChild e f).sources w t).card + ((x.rightChild e f).sources w t).card + 1 =
      (x.sources w t).card := by
  obtain ⟨hcon, ha, -⟩ := h
  have key := split_eligible_count (intervalEvents_valid w t x.lo x.hi)
    (intervalEvents_strictlyOrdered w t _ _) hcon hx.2.2 ha
  rw [leftSources_interval hcon.1, rightSources_interval hcon.2.1] at key
  exact key

/-- `r_L + r_R = r`. -/
theorem pairSplit_targets {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x : Node} {e f : Hull}
    (hx : x.Valid) (h : IsPairSplit w t x e f) :
    ((x.leftChild e f).targets w t).card + ((x.rightChild e f).targets w t).card =
      (x.targets w t).card := by
  obtain ⟨hcon, -, hnt⟩ := h
  have hW := within_intervalEvents w t x.lo x.hi
  have key := split_target_count (bridge := rankBridge w t) (P := x.base) (E := x.eligible)
    (intervalEvents_strictlyOrdered w t _ _) (intervalEvents_valid w t _ _) hW hcon hx.2.2 hnt
  rw [window_intervalEvents w t le_rfl (hW e hcon.1).2,
    window_intervalEvents w t (hW f hcon.2.1).1 le_rfl, ← intervalEvents_succ,
    ← intervalEvents_succ, ← intervalEvents_succ] at key
  exact key

/-- `K_L + K_R ≤ K`. -/
theorem pairSplit_mass (x : Node) (e f : Hull) :
    (x.leftChild e f).mass + (x.rightChild e f).mass ≤ x.mass := by
  exact split_mass_le _ _ _ _

/-- `U_L + U_R ≤ U` for every level count `u` (in particular `u = t + 1`). -/
theorem pairSplit_volume {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x : Node} {e f : Hull}
    (h : IsPairSplit w t x e f) (u : ℕ) :
    (x.leftChild e f).outVolume w u + (x.rightChild e f).outVolume w u ≤ x.outVolume w u := by
  obtain ⟨hcon, -, -⟩ := h
  have hW := within_intervalEvents w t x.lo x.hi
  refine volume_two_children_le (jonesEvents w) u le_rfl (hW e hcon.1).2 (hW f hcon.2.1).1
    le_rfl (leftEligible_subset' _ _ _ _) inter_subset_left ?_
  refine disjoint_left.mpr fun z hzL hzR => ?_
  have h1 := (mem_filter.mp hzL).2.1
  have h2 := (mem_filter.mp (mem_inter.mp hzR).2).2
  omega

/-- Both children satisfy the weighted promise. -/
theorem pairSplit_admissible {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x : Node} {e f : Hull}
    (hA : x.Admissible w t) (h : IsPairSplit w t x e f) :
    (x.leftChild e f).Admissible w t ∧ (x.rightChild e f).Admissible w t := by
  obtain ⟨hcon, ha, -⟩ := h
  have hA' : Jones.Admissible (t + 1) (intervalEvents w t x.lo x.hi) x.base x.eligible x.depth :=
    hA
  have key := split_admissible hA' hcon.1 ha hcon.2.2.1
  rw [leftSources_interval hcon.1, rightSources_interval hcon.2.1] at key
  exact key

/-- Both children are valid nodes. -/
theorem pairSplit_valid {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x : Node} {e f : Hull}
    (hx : x.Valid) (h : IsPairSplit w t x e f) :
    (x.leftChild e f).Valid ∧ (x.rightChild e f).Valid := by
  obtain ⟨hcon, -, -⟩ := h
  have hW := within_intervalEvents w t x.lo x.hi
  have hV := intervalEvents_valid w t x.lo x.hi
  have he := hW e hcon.1
  have hf := hW f hcon.2.1
  have hev := hV e hcon.1
  have hfv := hV f hcon.2.1
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · change x.lo ≤ e.finish
    omega
  · intro z hz
    obtain ⟨hzP, hz⟩ := mem_filter.mp hz
    exact ⟨(hx.2.1 z hzP).1, hz⟩
  · intro z hz
    exact (mem_inter.mp (mem_filter.mp hz).1).2
  · change f.start ≤ x.hi
    omega
  · intro z hz
    obtain ⟨hzP, hz⟩ := mem_filter.mp hz
    exact ⟨hz, (hx.2.1 z hzP).2⟩
  · exact inter_subset_right

/-- Both children are physically shorter. -/
theorem pairSplit_length_lt {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x : Node} {e f : Hull}
    (h : IsPairSplit w t x e f) :
    (x.leftChild e f).hi - (x.leftChild e f).lo < x.hi - x.lo ∧
      (x.rightChild e f).hi - (x.rightChild e f).lo < x.hi - x.lo := by
  obtain ⟨hcon, -, -⟩ := h
  have hW := within_intervalEvents w t x.lo x.hi
  have hV := intervalEvents_valid w t x.lo x.hi
  have he := hW e hcon.1
  have hf := hW f hcon.2.1
  have hev := hV e hcon.1
  have hfv := hV f hcon.2.1
  have hlt := hcon.2.2.1
  have hfin := (intervalEvents_strictlyOrdered w t x.lo x.hi).2 e hcon.1 f hcon.2.1 hlt
  change e.finish - x.lo < x.hi - x.lo ∧ x.hi - f.start < x.hi - x.lo
  omega

/-! ### END (`lem:overlap`) -/

/-- `s' + 1 = s`. -/
theorem endChild_sources {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x : Node} {e : Hull}
    (hx : x.Valid) (h : IsEnd w t x e) :
    ((x.endChild e).sources w t).card + 1 = (x.sources w t).card := by
  obtain ⟨he, ha, hlast⟩ := h
  have hW := within_intervalEvents w t x.lo x.hi
  have key := end_source_count (intervalEvents_strictlyOrdered w t _ _)
    (intervalEvents_valid w t _ _) hW he hlast hx.2.2 ha
  rw [window_intervalEvents w t le_rfl (hW e he).2] at key
  exact key

/-- `r' = r`: the END child keeps every target. -/
theorem endChild_targets {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x : Node} {e : Hull}
    (hx : x.Valid) (h : IsEnd w t x e) : (x.endChild e).targets w t = x.targets w t := by
  obtain ⟨he, -, hlast⟩ := h
  have hW := within_intervalEvents w t x.lo x.hi
  have key := end_targets_eq (bridge := rankBridge w t) (intervalEvents_strictlyOrdered w t _ _)
    (intervalEvents_valid w t _ _) hW he hlast hx.2.2
  rw [window_intervalEvents w t le_rfl (hW e he).2, ← intervalEvents_succ,
    ← intervalEvents_succ] at key
  exact key

/-- `K' ≤ K`. -/
theorem endChild_mass (x : Node) (e : Hull) : (x.endChild e).mass ≤ x.mass := by
  exact end_mass_le _ _ _

/-- `U' ≤ U` for every level count `u`. -/
theorem endChild_volume {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x : Node} {e : Hull}
    (h : IsEnd w t x e) (u : ℕ) : (x.endChild e).outVolume w u ≤ x.outVolume w u := by
  obtain ⟨he, -, -⟩ := h
  have hW := within_intervalEvents w t x.lo x.hi
  exact volume_mono (jonesEvents w) u le_rfl (hW e he).2
    ((erase_subset _ _).trans inter_subset_left)

/-- The END child satisfies the weighted promise. -/
theorem endChild_admissible {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x : Node} {e : Hull}
    (hA : x.Admissible w t) (h : IsEnd w t x e) : (x.endChild e).Admissible w t := by
  obtain ⟨he, -, -⟩ := h
  have hA' : Jones.Admissible (t + 1) (intervalEvents w t x.lo x.hi) x.base x.eligible x.depth :=
    hA
  have key := end_admissible (e := e) hA'
  rw [leftSources_interval he] at key
  exact key

/-- The END child is a valid node. -/
theorem endChild_valid {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x : Node} {e : Hull}
    (hx : x.Valid) (h : IsEnd w t x e) : (x.endChild e).Valid := by
  obtain ⟨he, -, -⟩ := h
  have hW := within_intervalEvents w t x.lo x.hi e he
  have hev := intervalEvents_valid w t x.lo x.hi e he
  refine ⟨?_, ?_, ?_⟩
  · change x.lo ≤ e.finish
    omega
  · intro z hz
    obtain ⟨hzP, hz⟩ := mem_filter.mp hz
    exact ⟨(hx.2.1 z hzP).1, hz⟩
  · exact (erase_subset _ _).trans inter_subset_right

/-- The END child is not longer. -/
theorem endChild_length_le {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x : Node} {e : Hull}
    (h : IsEnd w t x e) : (x.endChild e).hi - (x.endChild e).lo ≤ x.hi - x.lo := by
  obtain ⟨he, -, -⟩ := h
  have hW := within_intervalEvents w t x.lo x.hi e he
  change e.finish - x.lo ≤ x.hi - x.lo
  omega

/-! ### Descent -/

/-- Every continuation step strictly decreases the eligible set. -/
theorem Continues.eligible_card_lt {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x y : Node}
    (h : Continues w t y x) : y.eligible.card < x.eligible.card := by
  cases h with
  | left h =>
    obtain ⟨-, ha, -⟩ := h
    refine card_lt_of_subset_of_mem (leftEligible_subset' _ _ _ _) ha fun hm => ?_
    exact (mem_filter.mp hm).2.2 rfl
  | right h =>
    obtain ⟨hcon, ha, -⟩ := h
    refine card_lt_of_subset_of_mem inter_subset_left ha fun hm => ?_
    have := (mem_filter.mp (mem_inter.mp hm).2).2
    have := hcon.2.2.1
    omega
  | end_ h => exact end_eligible_card_lt h.2.1

/-- No continuation step lengthens the physical interval. -/
theorem Continues.length_le {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x y : Node}
    (h : Continues w t y x) : y.hi - y.lo ≤ x.hi - x.lo := by
  cases h with
  | left h => exact (pairSplit_length_lt h).1.le
  | right h => exact (pairSplit_length_lt h).2.le
  | end_ h => exact endChild_length_le h

/-- The child interval lies inside the parent interval. -/
theorem Continues.interval_le {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x y : Node}
    (h : Continues w t y x) : x.lo ≤ y.lo ∧ y.hi ≤ x.hi := by
  cases h with
  | left h =>
    exact ⟨le_rfl, (within_intervalEvents w t x.lo x.hi _ h.1.1).2⟩
  | right h =>
    exact ⟨(within_intervalEvents w t x.lo x.hi _ h.1.2.1).1, le_rfl⟩
  | end_ h =>
    exact ⟨le_rfl, (within_intervalEvents w t x.lo x.hi _ h.1).2⟩

/-- **Continuation is well founded** (`lem:overlap`). -/
theorem continues_wellFounded (w : Fin N → Option (Fin (k + 1))) (t : ℕ) :
    WellFounded (Continues w t) := by
  exact Subrelation.wf (fun h => Continues.eligible_card_lt h)
    (InvImage.wf (fun x : Node => x.eligible.card) wellFounded_lt)

/-- Valid nodes have valid children. -/
theorem Continues.valid {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x y : Node}
    (h : Continues w t y x) (hx : x.Valid) : y.Valid := by
  cases h with
  | left h => exact (pairSplit_valid hx h).1
  | right h => exact (pairSplit_valid hx h).2
  | end_ h => exact endChild_valid hx h

/-- Admissible nodes have admissible children. -/
theorem Continues.admissible {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x y : Node}
    (h : Continues w t y x) (hA : x.Admissible w t) : y.Admissible w t := by
  cases h with
  | left h => exact (pairSplit_admissible hA h).1
  | right h => exact (pairSplit_admissible hA h).2
  | end_ h => exact endChild_admissible hA h

/-- A child has strictly fewer eligible sources. -/
theorem Continues.sources_lt {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x y : Node}
    (h : Continues w t y x) (hx : x.Valid) : (y.sources w t).card < (x.sources w t).card := by
  cases h with
  | left h =>
    have := pairSplit_sources hx h
    omega
  | right h =>
    have := pairSplit_sources hx h
    omega
  | end_ h =>
    have := endChild_sources hx h
    omega

/-- A child has no more mass. -/
theorem Continues.mass_le {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x y : Node}
    (h : Continues w t y x) : y.mass ≤ x.mass := by
  cases h with
  | @left _ e f _ =>
    have := pairSplit_mass x e f
    have := node_mass_nonneg (x.rightChild e f)
    linarith
  | @right _ e f _ =>
    have := pairSplit_mass x e f
    have := node_mass_nonneg (x.leftChild e f)
    linarith
  | end_ h => exact endChild_mass x _

/-- A child has no more outgoing volume. -/
theorem Continues.volume_le {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x y : Node}
    (h : Continues w t y x) (u : ℕ) : y.outVolume w u ≤ x.outVolume w u := by
  cases h with
  | left h =>
    have := pairSplit_volume h u
    omega
  | right h =>
    have := pairSplit_volume h u
    omega
  | end_ h => exact endChild_volume h u

/-! ### The root and the mass comparison -/

/-- At depth zero the weighted promise holds on every input. -/
theorem root_admissible (w : Fin N → Option (Fin (k + 1))) (t lo hi : ℕ)
    (base eligible : Finset ℕ) :
    (⟨lo, hi, base, eligible, fun _ => 0⟩ : Node).Admissible w t := by
  intro z _
  have hc := (coverage_mono (window_subset (jonesEvents w t) lo hi) (subset_refl eligible) z).trans
    (jonesEvents_coverage_le w eligible t z)
  change 0 + coverage (intervalEvents w t lo hi) eligible z ≤ t + 1
  rw [Nat.zero_add]
  exact hc

/-- `K ≤ |P| ≤ 2^{t+1} K` on an admissible node (`Kcomparison`). -/
theorem Node.mass_comparison {w : Fin N → Option (Fin (k + 1))} {t : ℕ} {x : Node}
    (hA : x.Admissible w t) :
    x.mass ≤ (x.base.card : ℝ) ∧ (x.base.card : ℝ) ≤ (2 : ℝ) ^ (t + 1) * x.mass := by
  exact Jones.mass_card_comparison hA

end MonoidProduct.Jones.Continuation
