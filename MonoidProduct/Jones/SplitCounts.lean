/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.Volumes

/-!
# Exact source and target counts of continuation children

Source: `jones.tex`, `lem:overlap`.  Let `S` be a strictly ordered family of valid source hulls
inside `[A, B]`, and `next S bridge` its selected consecutive-pair hulls (the targets).  A target
is counted when its first source starts at an eligible address.

* Pair split at consecutive `e, f` with a nontarget bridge and an eligible pivot `e`: the left
  child keeps the sources in `[A, en(e)]` and eligibility `leftEligible`; the right child keeps
  the sources in `[st(f), B]` and eligibility `rightEligible`.  The children's targets are
  exactly the parent's targets starting before, respectively after, the pivot
  (`split_targets_left`, `split_targets_right`), so the target counts add exactly
  (`split_target_count`), even when `f` is ineligible and the hulls overlap.
* END at the last source `e`: the child `[A, en(e)]` with eligibility `endEligible` keeps every
  eligible source except `e` (`end_source_count`) and every target (`end_targets_eq`).
-/

namespace MonoidProduct.Jones.SplitCounts

open Finset EventHierarchy Volumes

/-- The left sources of an interval family are its members inside `[A, en(e)]`. -/
theorem leftSources_eq_window {S : Finset Hull} {A B : ℕ} (hW : Within S A B) (e : Hull) :
    leftSources S e = window S A e.finish := by
  apply filter_congr
  intro g hg
  exact ⟨fun h => ⟨(hW g hg).1, h⟩, fun h => h.2⟩

/-- The right sources of an interval family are its members inside `[st(f), B]`. -/
theorem rightSources_eq_window {S : Finset Hull} {A B : ℕ} (hW : Within S A B) (f : Hull) :
    rightSources S f = window S f.start B := by
  apply filter_congr
  intro g hg
  exact ⟨fun h => ⟨h, (hW g hg).2⟩, fun h => h.1⟩

/-- The left child's eligible targets are the parent's eligible targets starting before the
pivot. -/
theorem split_targets_left {S : Finset Hull} {bridge : Hull → Hull → Prop} {A B : ℕ}
    {P E : Finset ℕ} {e f : Hull} (horder : StrictlyOrdered S)
    (hvalid : ∀ g ∈ S, g.start ≤ g.finish) (hW : Within S A B) (hcon : Consecutive S e f)
    (hEP : E ⊆ P) :
    eligibleSources (next (window S A e.finish) bridge) (leftEligible P E e f) =
      (eligibleSources (next S bridge) E).filter fun g => g.start < e.start := by
  rw [window_eq_restrict, next_restrict horder]
  ext g
  simp only [eligibleSources, EventHierarchy.restrict, leftEligible, leftBase, mem_filter,
    mem_inter]
  constructor
  · rintro ⟨⟨hg, -, -⟩, ⟨hgE, -, -⟩, hgf, hge⟩
    refine ⟨⟨hg, hgE⟩, ?_⟩
    obtain ⟨g₁, g₂, hc, -, rfl⟩ := mem_next.mp hg
    by_contra hn
    have hlt : e.start < g₁.start := lt_of_le_of_ne (not_lt.mp hn) (Ne.symm hge)
    have := hcon.2.2.2 g₁ hc.1 hlt
    exact absurd hgf (not_lt.mpr this)
  · rintro ⟨⟨hg, hgE⟩, hlt⟩
    obtain ⟨g₁, g₂, hc, hb, rfl⟩ := mem_next.mp hg
    have h₂ : g₂.start ≤ e.start := hc.2.2.2 e hcon.1 hlt
    have hfin := finish_le_of_start_le horder hc.2.1 hcon.1 h₂
    have hve := hvalid e hcon.1
    have hA := (hW g₁ hc.1).1
    simp only [pairHull] at hlt hgE hfin ⊢
    refine ⟨⟨mem_next.mpr ⟨g₁, g₂, hc, hb, rfl⟩, hA, hfin⟩, ⟨hgE, hEP hgE, by omega⟩,
      hlt.trans hcon.2.2.1, hlt.ne⟩

/-- The right child's eligible targets are the parent's eligible targets starting after the
pivot. -/
theorem split_targets_right {S : Finset Hull} {bridge : Hull → Hull → Prop} {A B : ℕ}
    {P E : Finset ℕ} {e f : Hull} (horder : StrictlyOrdered S) (hW : Within S A B)
    (hcon : Consecutive S e f) (hEP : E ⊆ P) :
    eligibleSources (next (window S f.start B) bridge) (rightEligible P E f) =
      (eligibleSources (next S bridge) E).filter fun g => e.start < g.start := by
  rw [window_eq_restrict, next_restrict horder]
  ext g
  simp only [eligibleSources, EventHierarchy.restrict, rightEligible, rightBase, mem_filter,
    mem_inter]
  constructor
  · rintro ⟨⟨hg, hfg, -⟩, hgE, -, -⟩
    exact ⟨⟨hg, hgE⟩, hcon.2.2.1.trans_le hfg⟩
  · rintro ⟨⟨hg, hgE⟩, hlt⟩
    obtain ⟨g₁, g₂, hc, hb, rfl⟩ := mem_next.mp hg
    have hfg : f.start ≤ g₁.start := hcon.2.2.2 g₁ hc.1 hlt
    have hB := (hW g₂ hc.2.1).2
    simp only [pairHull] at hgE ⊢
    exact ⟨⟨mem_next.mpr ⟨g₁, g₂, hc, hb, rfl⟩, hfg, hB⟩, hgE, hEP hgE, hfg⟩

/-- **Target counts add exactly** at a nontarget pair split (`lem:overlap`, `r_L + r_R = r`). -/
theorem split_target_count {S : Finset Hull} {bridge : Hull → Hull → Prop} {A B : ℕ}
    {P E : Finset ℕ} {e f : Hull} (horder : StrictlyOrdered S)
    (hvalid : ∀ g ∈ S, g.start ≤ g.finish) (hW : Within S A B) (hcon : Consecutive S e f)
    (hEP : E ⊆ P) (hnt : ¬ bridge e f) :
    (eligibleSources (next (window S A e.finish) bridge) (leftEligible P E e f)).card +
        (eligibleSources (next (window S f.start B) bridge) (rightEligible P E f)).card =
      (eligibleSources (next S bridge) E).card := by
  rw [split_targets_left horder hvalid hW hcon hEP, split_targets_right horder hW hcon hEP]
  have hne : ∀ g ∈ eligibleSources (next S bridge) E, g.start ≠ e.start := by
    intro g hg heq
    obtain ⟨g₁, g₂, hc, hb, rfl⟩ := mem_next.mp (mem_filter.mp hg).1
    have h₁ : g₁ = e := horder.1 g₁ hc.1 e hcon.1 heq
    subst h₁
    exact hnt (consecutive_successor_unique horder hc hcon ▸ hb)
  rw [← card_filter_add_card_filter_not (s := eligibleSources (next S bridge) E)
    (fun g => g.start < e.start)]
  congr 2
  apply filter_congr
  intro g hg
  have := hne g hg
  omega

/-- END keeps every eligible source except the last one. -/
theorem end_sources_eq {S : Finset Hull} {A B : ℕ} {P E : Finset ℕ} {e : Hull}
    (horder : StrictlyOrdered S) (hvalid : ∀ g ∈ S, g.start ≤ g.finish) (hW : Within S A B)
    (he : e ∈ S) (hlast : ∀ g ∈ S, g.start ≤ e.start) (hEP : E ⊆ P) :
    eligibleSources (window S A e.finish) (endEligible P E e) = (eligibleSources S E).erase e := by
  ext g
  simp only [eligibleSources, window, endEligible, leftBase, mem_filter, mem_erase, mem_inter]
  constructor
  · rintro ⟨⟨hg, -, -⟩, hge, hgE, -, -⟩
    exact ⟨fun h => hge (h ▸ rfl), hg, hgE⟩
  · rintro ⟨hne, hg, hgE⟩
    have hle := hlast g hg
    have hlt : g.start < e.start :=
      lt_of_le_of_ne hle fun h => hne (horder.1 g hg e he h)
    have hfin := horder.2 g hg e he hlt
    have hve := hvalid e he
    exact ⟨⟨hg, (hW g hg).1, hfin.le⟩, hlt.ne, hgE, hEP hgE, by omega⟩

/-- END removes exactly one eligible source (`s' + 1 = s`). -/
theorem end_source_count {S : Finset Hull} {A B : ℕ} {P E : Finset ℕ} {e : Hull}
    (horder : StrictlyOrdered S) (hvalid : ∀ g ∈ S, g.start ≤ g.finish) (hW : Within S A B)
    (he : e ∈ S) (hlast : ∀ g ∈ S, g.start ≤ e.start) (hEP : E ⊆ P) (ha : e.start ∈ E) :
    (eligibleSources (window S A e.finish) (endEligible P E e)).card + 1 =
      (eligibleSources S E).card := by
  rw [end_sources_eq horder hvalid hW he hlast hEP]
  exact card_erase_add_one (mem_filter.mpr ⟨he, ha⟩)

/-- END keeps every eligible target: no target begins at the last source (`r' = r`). -/
theorem end_targets_eq {S : Finset Hull} {bridge : Hull → Hull → Prop} {A B : ℕ}
    {P E : Finset ℕ} {e : Hull} (horder : StrictlyOrdered S)
    (hvalid : ∀ g ∈ S, g.start ≤ g.finish) (hW : Within S A B) (he : e ∈ S)
    (hlast : ∀ g ∈ S, g.start ≤ e.start) (hEP : E ⊆ P) :
    eligibleSources (next (window S A e.finish) bridge) (endEligible P E e) =
      eligibleSources (next S bridge) E := by
  rw [window_eq_restrict, next_restrict horder]
  ext g
  simp only [eligibleSources, EventHierarchy.restrict, endEligible, leftBase, mem_filter,
    mem_erase, mem_inter]
  constructor
  · rintro ⟨⟨hg, -, -⟩, -, hgE, -, -⟩
    exact ⟨hg, hgE⟩
  · rintro ⟨hg, hgE⟩
    obtain ⟨g₁, g₂, hc, hb, rfl⟩ := mem_next.mp hg
    have h₂ : g₂.start ≤ e.start := hlast g₂ hc.2.1
    have hlt : g₁.start < e.start := hc.2.2.1.trans_le h₂
    have hfin := finish_le_of_start_le horder hc.2.1 he h₂
    have hve := hvalid e he
    have hA := (hW g₁ hc.1).1
    simp only [pairHull] at hgE hfin ⊢
    exact ⟨⟨mem_next.mpr ⟨g₁, g₂, hc, hb, rfl⟩, hA, hfin⟩, hlt.ne, hgE, hEP hgE, by omega⟩

end MonoidProduct.Jones.SplitCounts
