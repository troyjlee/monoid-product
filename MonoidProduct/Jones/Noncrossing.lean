/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import Mathlib.Order.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Noncrossing connectivity and adjacent boundary gluing

A noncrossing equivalence relation on an ordered boundary cannot have two
distinct blocks with interlacing endpoints. Joining the blocks of adjacent
remaining boundary vertices preserves that property. This finite-order lemma
is the local planar-surgery step required for Jones stacking.
-/

namespace MonoidProduct.Jones.BoundaryConnectivity

variable {α : Type*} [LinearOrder α]

/-- Distinct connectivity blocks cannot interlace in the live boundary order. -/
def NoncrossingOn (S : Set α) (R : α → α → Prop) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a < b → b < c → c < d → R a c → R b d → R a b

/-- The two vertices are consecutive in the live boundary, allowing deleted gaps. -/
def AdjacentOn (S : Set α) (a b : α) : Prop :=
  a < b ∧ ∀ z ∈ S, a < z → z < b → False

/-- Join just the connectivity blocks containing `a` and `b`. -/
def Merge (R : α → α → Prop) (a b x y : α) : Prop :=
  R x y ∨ (R x a ∨ R x b) ∧ (R y a ∨ R y b)

omit [LinearOrder α] in
private theorem block_transfer {R : α → α → Prop} (hR : Equivalence R)
    {a b x y : α} (hxy : R x y) :
    (R x a ∨ R x b) ↔ (R y a ∨ R y b) := by
  constructor
  · rintro (h | h)
    · exact Or.inl (hR.trans (hR.symm hxy) h)
    · exact Or.inr (hR.trans (hR.symm hxy) h)
  · rintro (h | h)
    · exact Or.inl (hR.trans hxy h)
    · exact Or.inr (hR.trans hxy h)

omit [LinearOrder α] in
/-- Joining two blocks preserves the equivalence-relation laws. -/
theorem merge_equivalence {R : α → α → Prop} (hR : Equivalence R) (a b : α) :
    Equivalence (Merge R a b) := by
  refine ⟨fun x => Or.inl (hR.refl x), ?_, ?_⟩
  · intro x y h
    rcases h with h | ⟨hx, hy⟩
    · exact Or.inl (hR.symm h)
    · exact Or.inr ⟨hy, hx⟩
  · intro x y z hxy hyz
    rcases hxy with hxy | ⟨hx, hy⟩ <;> rcases hyz with hyz | ⟨hy', hz⟩
    · exact Or.inl (hR.trans hxy hyz)
    · exact Or.inr ⟨(block_transfer hR hxy).2 hy', hz⟩
    · exact Or.inr ⟨hx, (block_transfer hR hyz).1 hy⟩
    · exact Or.inr ⟨hx, hz⟩

private theorem gap_transfer {S : Set α} {R : α → α → Prop}
    (hR : Equivalence R) (hN : NoncrossingOn S R)
    {y w u v : α} (hy : y ∈ S) (hw : w ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (hyw : y < w) (hYW : R y w) (huv : R u v) (huy : ¬R u y)
    (hin : y < u ∧ u < w) : y < v ∧ v < w := by
  constructor
  · by_contra h
    rcases lt_or_eq_of_le (le_of_not_gt h) with hvy | rfl
    · have h := hN v hv y hy u hu w hw hvy hin.1 hin.2 (hR.symm huv) hYW
      exact huy (hR.trans huv h)
    · exact huy huv
  · by_contra h
    rcases lt_or_eq_of_le (le_of_not_gt h) with hwv | rfl
    · have h := hN y hy u hu w hw v hv hin.1 hin.2 hwv hYW huv
      exact huy (hR.symm h)
    · exact huy (hR.trans huv (hR.symm hYW))

/-- A block disjoint from a connected interval cannot move in or out of that
interval. This is the elementary separation property of noncrossing partitions. -/
theorem gap_congr {S : Set α} {R : α → α → Prop}
    (hR : Equivalence R) (hN : NoncrossingOn S R)
    {y w u v : α} (hy : y ∈ S) (hw : w ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (hyw : y < w) (hYW : R y w) (huv : R u v) (huy : ¬R u y) :
    (y < u ∧ u < w) ↔ (y < v ∧ v < w) := by
  refine ⟨gap_transfer hR hN hy hw hu hv hyw hYW huv huy, ?_⟩
  apply gap_transfer hR hN hy hw hv hu hyw hYW (hR.symm huv)
  exact fun h => huy (hR.trans huv h)

private theorem adjacent_gap_congr {S : Set α} {R : α → α → Prop}
    (hR : Equivalence R) {a b y w : α} (hy : y ∈ S) (hw : w ∈ S)
    (hadj : AdjacentOn S a b) (hYW : R y w) (hay : ¬R a y) (hby : ¬R b y) :
    (y < a ∧ a < w) ↔ (y < b ∧ b < w) := by
  constructor
  · rintro ⟨hya, haw⟩
    refine ⟨hya.trans hadj.1, ?_⟩
    by_contra h
    rcases lt_or_eq_of_le (le_of_not_gt h) with hwb | hwb
    · exact hadj.2 w hw haw hwb
    · subst b
      exact hby (hR.symm hYW)
  · rintro ⟨hyb, hbw⟩
    refine ⟨?_, hadj.1.trans hbw⟩
    by_contra h
    rcases lt_or_eq_of_le (le_of_not_gt h) with hay' | hay'
    · exact hadj.2 y hy hay' hyb
    · subst a
      exact hay (hR.refl y)

private theorem merge_gap_congr {S : Set α} {R : α → α → Prop}
    (hR : Equivalence R) (hN : NoncrossingOn S R)
    {a b y w u v : α} (ha : a ∈ S) (hb : b ∈ S)
    (hy : y ∈ S) (hw : w ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (hadj : AdjacentOn S a b) (hyw : y < w) (hYW : R y w)
    (huv : Merge R a b u v) (huy : ¬Merge R a b u y) :
    (y < u ∧ u < w) ↔ (y < v ∧ v < w) := by
  rcases huv with huv | ⟨huB, hvB⟩
  · exact gap_congr hR hN hy hw hu hv hyw hYW huv (fun h => huy (Or.inl h))
  · have hya : ¬R y a := fun h => huy (Or.inr ⟨huB, Or.inl h⟩)
    have hyb : ¬R y b := fun h => huy (Or.inr ⟨huB, Or.inr h⟩)
    have hay : ¬R a y := fun h => hya (hR.symm h)
    have hby : ¬R b y := fun h => hyb (hR.symm h)
    have hab := adjacent_gap_congr hR hy hw hadj hYW hay hby
    have hUA : (y < u ∧ u < w) ↔ (y < a ∧ a < w) := by
      rcases huB with hua | hub
      · exact gap_congr hR hN hy hw hu ha hyw hYW hua (fun h => huy (Or.inl h))
      · exact (gap_congr hR hN hy hw hu hb hyw hYW hub
          (fun h => huy (Or.inl h))).trans hab.symm
    have hvy : ¬R v y := by
      intro h
      have hMy : Merge R a b v y := Or.inl h
      exact huy ((merge_equivalence hR a b).trans (Or.inr ⟨huB, hvB⟩) hMy)
    have hVA : (y < v ∧ v < w) ↔ (y < a ∧ a < w) := by
      rcases hvB with hva | hvb
      · exact gap_congr hR hN hy hw hv ha hyw hYW hva hvy
      · exact (gap_congr hR hN hy hw hv hb hyw hYW hvb hvy).trans hab.symm
    exact hUA.trans hVA.symm

/-- Gluing adjacent live boundary vertices preserves noncrossing connectivity.
Vertices may subsequently be deleted without affecting the conclusion. -/
theorem merge_noncrossing {S : Set α} {R : α → α → Prop}
    (hR : Equivalence R) (hN : NoncrossingOn S R)
    {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hadj : AdjacentOn S a b) :
    NoncrossingOn S (Merge R a b) := by
  intro x hx y hy z hz w hw hxy hyz hzw hxz hyw
  by_contra hnot
  rcases hxz with hxz | ⟨hxB, hzB⟩ <;> rcases hyw with hyw | ⟨hyB, hwB⟩
  · exact hnot (Or.inl (hN x hx y hy z hz w hw hxy hyz hzw hxz hyw))
  · have hnyx : ¬Merge R a b y x := fun h => hnot ((merge_equivalence hR a b).symm h)
    have hgap := merge_gap_congr hR hN ha hb hx hz hy hw hadj (hxy.trans hyz) hxz
      (Or.inr ⟨hyB, hwB⟩) hnyx
    exact (not_lt_of_ge hzw.le) (hgap.1 ⟨hxy, hyz⟩).2
  · have hgap := merge_gap_congr hR hN ha hb hy hw hx hz hadj (hyz.trans hzw) hyw
      (Or.inr ⟨hxB, hzB⟩) hnot
    exact (not_lt_of_ge hxy.le) (hgap.2 ⟨hyz, hzw⟩).1
  · exact hnot (Or.inr ⟨hxB, hyB⟩)

/-- Restricting the live boundary preserves noncrossing connectivity. -/
theorem noncrossing_mono {S T : Set α} {R : α → α → Prop}
    (h : NoncrossingOn S R) (hTS : T ⊆ S) : NoncrossingOn T R := by
  intro a ha b hb c hc d hd
  exact h a (hTS ha) b (hTS hb) c (hTS hc) d (hTS hd)

end MonoidProduct.Jones.BoundaryConnectivity
