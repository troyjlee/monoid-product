/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Weighted overlap geometry for Jones event continuations

This module proves the public-weight and admissibility parts of the weighted
continuation lemma. Events are actual closed physical intervals in a finite
family. Child bases and eligible event families are defined by restriction,
not supplied together with a budget hypothesis. The Jones diagram model and
the identification of its rank-loss events are separate obligations.
-/

namespace MonoidProduct.Jones

open Finset

/-- A closed physical hull. Validity is stated where an interval is used. -/
@[ext] structure Hull where
  start : ℕ
  finish : ℕ
  deriving DecidableEq

/-- The eligible members of a finite family that cover a physical address. -/
def covering (S : Finset Hull) (E : Finset ℕ) (z : ℕ) : Finset Hull :=
  S.filter fun e => e.start ∈ E ∧ e.start ≤ z ∧ z ≤ e.finish

/-- Eligible coverage is counted on the full, closed physical hull. -/
def coverage (S : Finset Hull) (E : Finset ℕ) (z : ℕ) : ℕ :=
  (covering S E z).card

/-- The weighted public promise at every base address. -/
def Admissible (w : ℕ) (S : Finset Hull) (P E : Finset ℕ) (depth : ℕ → ℕ) : Prop :=
  ∀ z ∈ P, depth z + coverage S E z ≤ w

/-- Public weight at depth `d`, using real-valued exact powers of one half. -/
noncomputable def weight (d : ℕ) : ℝ := (1 / 2 : ℝ) ^ d

/-- Total public mass of the full base, including ineligible addresses. -/
noncomputable def mass (P : Finset ℕ) (depth : ℕ → ℕ) : ℝ :=
  ∑ z ∈ P, weight (depth z)

/-- Left base retains every parent address strictly before the pivot's end. -/
def leftBase (P : Finset ℕ) (e : Hull) : Finset ℕ :=
  P.filter fun z => z < e.finish

/-- Right base retains every parent address at or after the successor's start. -/
def rightBase (P : Finset ℕ) (f : Hull) : Finset ℕ :=
  P.filter fun z => f.start ≤ z

/-- Duplication increments the inherited depth in both children. -/
def splitDepth (depth : ℕ → ℕ) (e f : Hull) (z : ℕ) : ℕ :=
  depth z + if f.start ≤ z ∧ z < e.finish then 1 else 0

/-- Left eligibility stops before the successor and deletes the pivot start. -/
def leftEligible (P E : Finset ℕ) (e f : Hull) : Finset ℕ :=
  (E ∩ leftBase P e).filter fun z => z < f.start ∧ z ≠ e.start

/-- Right eligibility retains the original addresses in the full right base. -/
def rightEligible (P E : Finset ℕ) (f : Hull) : Finset ℕ :=
  E ∩ rightBase P f

/-- Full left source hulls are retained through the pivot's physical end. -/
def leftSources (S : Finset Hull) (e : Hull) : Finset Hull :=
  S.filter fun g => g.finish ≤ e.finish

/-- Full right source hulls are retained from the successor's physical start. -/
def rightSources (S : Finset Hull) (f : Hull) : Finset Hull :=
  S.filter fun g => f.start ≤ g.start

/-- Public weights are nonnegative. -/
theorem weight_nonneg (d : ℕ) : 0 ≤ weight d := by
  exact pow_nonneg (by norm_num) _

/-- One additional unit of depth halves the weight exactly. -/
theorem weight_succ (d : ℕ) : weight (d + 1) = weight d / 2 := by
  simp [weight, pow_succ, div_eq_mul_inv]

/-- Increasing depth cannot increase public weight. -/
theorem weight_antitone : Antitone weight := by
  intro a b hab
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hab

/-- Two copies of a duplicated address consume exactly its old weight. -/
theorem duplicated_weight (d : ℕ) : weight (d + 1) + weight (d + 1) = weight d := by
  rw [weight_succ]
  ring

/-- Keeping both complete overlapping bases does not increase total mass.
The overlap is charged twice at the incremented depth; gap addresses are lost. -/
theorem split_mass_le (P : Finset ℕ) (depth : ℕ → ℕ) (e f : Hull) :
    mass (leftBase P e) (splitDepth depth e f) +
      mass (rightBase P f) (splitDepth depth e f) ≤ mass P depth := by
  simp only [mass, leftBase, rightBase, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  by_cases hl : z < e.finish <;> by_cases hr : f.start ≤ z
  · simp only [hl, hr, ite_true, splitDepth, and_self]
    exact le_of_eq (duplicated_weight (depth z))
  · simp [hl, hr, splitDepth]
  · simp [hl, hr, splitDepth]
  · simpa [hl, hr] using weight_nonneg (depth z)

/-- Restricting the family and eligibility never increases coverage. -/
theorem coverage_mono {S T : Finset Hull} {E F : Finset ℕ}
    (hS : T ⊆ S) (hE : F ⊆ E) (z : ℕ) : coverage T F z ≤ coverage S E z := by
  apply card_le_card
  intro g hg
  simp only [covering, mem_filter] at hg ⊢
  exact ⟨hS hg.1, hE hg.2.1, hg.2.2⟩

/-- If a covering eligible pivot is absent from a restricted family, its
removal pays at least one full unit of coverage at that address. -/
theorem coverage_add_one_le {S T : Finset Hull} {E F : Finset ℕ}
    {e : Hull} {z : ℕ} (hS : T ⊆ S) (hE : F ⊆ E)
    (he : e ∈ S) (ha : e.start ∈ E) (haz : e.start ≤ z) (hzc : z ≤ e.finish)
    (habsent : e ∉ covering T F z) : coverage T F z + 1 ≤ coverage S E z := by
  have hsub : insert e (covering T F z) ⊆ covering S E z := by
    intro g hg
    rcases mem_insert.mp hg with hge | hg
    · subst g
      exact mem_filter.mpr ⟨he, ha, haz, hzc⟩
    · simp only [covering, mem_filter] at hg ⊢
      exact ⟨hS hg.1, hE hg.2.1, hg.2.2⟩
  simpa only [coverage, card_insert_of_notMem habsent] using card_le_card hsub

private theorem leftEligible_subset (P E : Finset ℕ) (e f : Hull) :
    leftEligible P E e f ⊆ E := fun _ hz => (mem_inter.mp (mem_filter.mp hz).1).1

private theorem rightEligible_subset (P E : Finset ℕ) (f : Hull) :
    rightEligible P E f ⊆ E := inter_subset_left

/-- Both physical children satisfy the same weighted coverage promise.
Only the concrete pivot membership and its strict start order are needed:
the increment is paid by deleting this covering pivot, not by disjoint hulls. -/
theorem split_admissible {w : ℕ} {S : Finset Hull} {P E : Finset ℕ}
    {depth : ℕ → ℕ} {e f : Hull} (h : Admissible w S P E depth)
    (he : e ∈ S) (ha : e.start ∈ E) (hab : e.start < f.start) :
    Admissible w (leftSources S e) (leftBase P e) (leftEligible P E e f)
      (splitDepth depth e f) ∧
    Admissible w (rightSources S f) (rightBase P f) (rightEligible P E f)
      (splitDepth depth e f) := by
  have hlS : leftSources S e ⊆ S := filter_subset _ _
  have hrS : rightSources S f ⊆ S := filter_subset _ _
  have hlE := leftEligible_subset P E e f
  have hrE := rightEligible_subset P E f
  have hla : ∀ z, e ∉ covering (leftSources S e) (leftEligible P E e f) z := by
    intro z hz
    have hx := (mem_filter.mp (mem_filter.mp hz).2.1).2.2
    exact hx rfl
  have hra : ∀ z, e ∉ covering (rightSources S f) (rightEligible P E f) z := by
    intro z hz
    have hx := (mem_filter.mp (mem_filter.mp hz).1).2
    omega
  constructor
  · intro z hz
    have hzP := (mem_filter.mp hz).1
    have hp := h z hzP
    by_cases hd : f.start ≤ z ∧ z < e.finish
    · have hc := coverage_add_one_le hlS hlE he ha (by omega) (by omega) (hla z)
      simp only [splitDepth, ite_eq_left hd]
      omega
    · have hc := coverage_mono hlS hlE z
      simp only [splitDepth, ite_eq_right hd, Nat.add_zero]
      omega
  · intro z hz
    have hzP := (mem_filter.mp hz).1
    have hp := h z hzP
    by_cases hd : f.start ≤ z ∧ z < e.finish
    · have hc := coverage_add_one_le hrS hrE he ha (by omega) (by omega) (hra z)
      simp only [splitDepth, ite_eq_left hd]
      omega
    · have hc := coverage_mono hrS hrE z
      simp only [splitDepth, ite_eq_right hd, Nat.add_zero]
      omega

/-- On an admissible input, each public depth is bounded by multiplicity. -/
theorem depth_le_of_admissible {w : ℕ} {S : Finset Hull} {P E : Finset ℕ}
    {depth : ℕ → ℕ} (h : Admissible w S P E depth) {z : ℕ} (hz : z ∈ P) :
    depth z ≤ w := (Nat.le_add_right _ _).trans (h z hz)

/-- The full cardinality and weighted mass are comparable on every admissible
input. No assertion that the eligible source count is bounded by mass is used. -/
theorem mass_card_comparison {w : ℕ} {S : Finset Hull} {P E : Finset ℕ}
    {depth : ℕ → ℕ} (h : Admissible w S P E depth) :
    mass P depth ≤ (P.card : ℝ) ∧ (P.card : ℝ) ≤ (2 : ℝ) ^ w * mass P depth := by
  constructor
  · calc
      mass P depth ≤ ∑ _z ∈ P, (1 : ℝ) := by
        apply sum_le_sum
        intro z hz
        simpa [weight] using weight_antitone (Nat.zero_le (depth z))
      _ = (P.card : ℝ) := by simp
  · have hw : (2 : ℝ) ^ w * weight w = 1 := by
      rw [weight, ← mul_pow]
      norm_num
    calc
      (P.card : ℝ) = ∑ _z ∈ P, (1 : ℝ) := by simp
      _ ≤ ∑ z ∈ P, (2 : ℝ) ^ w * weight (depth z) := by
        apply sum_le_sum
        intro z hz
        rw [← hw]
        exact mul_le_mul_of_nonneg_left
          (weight_antitone (depth_le_of_admissible h hz)) (by positivity)
      _ = (2 : ℝ) ^ w * mass P depth := by rw [mass, mul_sum]

/-- The finite source list selected by eligible physical starts. -/
def eligibleSources (S : Finset Hull) (E : Finset ℕ) : Finset Hull :=
  S.filter fun g => g.start ∈ E

/-- Distinct hulls have distinct starts, and their ends increase with starts. -/
def StrictlyOrdered (S : Finset Hull) : Prop :=
  (∀ e ∈ S, ∀ f ∈ S, e.start = f.start → e = f) ∧
  ∀ e ∈ S, ∀ f ∈ S, e.start < f.start → e.finish < f.finish

/-- Successorhood in the entire source list, before eligibility is imposed. -/
def Consecutive (S : Finset Hull) (e f : Hull) : Prop :=
  e ∈ S ∧ f ∈ S ∧ e.start < f.start ∧
    ∀ g ∈ S, e.start < g.start → f.start ≤ g.start

/-- The concrete left child contains exactly the eligible sources before the
pivot, using endpoint order rather than a disjointness assumption. -/
theorem left_eligibleSources_eq {S : Finset Hull} {P E : Finset ℕ} {e f : Hull}
    (hvalid : ∀ g ∈ S, g.start ≤ g.finish) (horder : StrictlyOrdered S)
    (hcon : Consecutive S e f) (hEP : E ⊆ P) :
    eligibleSources (leftSources S e) (leftEligible P E e f) =
      (eligibleSources S E).filter fun g => g.start < e.start := by
  ext g
  simp only [eligibleSources, leftSources, leftEligible, leftBase, mem_filter, mem_inter]
  constructor
  · rintro ⟨⟨hg, hgc⟩, ⟨hgE, hgP, hgc'⟩, hgb, hga⟩
    refine ⟨⟨hg, hgE⟩, ?_⟩
    by_contra hn
    have hlt : e.start < g.start := by omega
    have hend := horder.2 e hcon.1 g hg hlt
    omega
  · rintro ⟨⟨hg, hgE⟩, hga⟩
    have hend := horder.2 g hg e hcon.1 hga
    have hv := hvalid g hg
    refine ⟨⟨hg, by omega⟩, ⟨hgE, hEP hgE, by omega⟩, ?_, by omega⟩
    exact hga.trans hcon.2.2.1

/-- The concrete right child contains exactly the eligible sources after the
pivot. Successorhood refers to all sources, even if the successor is ineligible. -/
theorem right_eligibleSources_eq {S : Finset Hull} {P E : Finset ℕ} {e f : Hull}
    (hcon : Consecutive S e f) (hEP : E ⊆ P) :
    eligibleSources (rightSources S f) (rightEligible P E f) =
      (eligibleSources S E).filter fun g => e.start < g.start := by
  ext g
  simp only [eligibleSources, rightSources, rightEligible, rightBase, mem_filter, mem_inter]
  constructor
  · rintro ⟨⟨hg, hbg⟩, hgE, hgP, hbg'⟩
    exact ⟨⟨hg, hgE⟩, hcon.2.2.1.trans_le hbg⟩
  · rintro ⟨⟨hg, hgE⟩, hag⟩
    have hbg := hcon.2.2.2 g hg hag
    exact ⟨⟨hg, hbg⟩, hgE, hEP hgE, hbg⟩

/-- Source budgets are exact: the two children retain every eligible source
except the pivot, once each. Physical hull overlap is allowed. -/
theorem split_eligible_count {S : Finset Hull} {P E : Finset ℕ} {e f : Hull}
    (hvalid : ∀ g ∈ S, g.start ≤ g.finish) (horder : StrictlyOrdered S)
    (hcon : Consecutive S e f) (hEP : E ⊆ P) (ha : e.start ∈ E) :
    (eligibleSources (leftSources S e) (leftEligible P E e f)).card +
      (eligibleSources (rightSources S f) (rightEligible P E f)).card + 1 =
      (eligibleSources S E).card := by
  rw [left_eligibleSources_eq hvalid horder hcon hEP,
    right_eligibleSources_eq hcon hEP]
  let L := (eligibleSources S E).filter fun g => g.start < e.start
  let R := (eligibleSources S E).filter fun g => e.start < g.start
  have hdisj : Disjoint L R := by
    apply disjoint_left.mpr
    intro g hgL hgR
    have hl := (mem_filter.mp hgL).2
    have hr := (mem_filter.mp hgR).2
    omega
  have hnot : e ∉ L ∪ R := by simp [L, R]
  have heq : insert e (L ∪ R) = eligibleSources S E := by
    ext g
    constructor
    · intro hg
      rcases mem_insert.mp hg with rfl | hg
      · exact mem_filter.mpr ⟨hcon.1, ha⟩
      · rcases mem_union.mp hg with hg | hg
        · exact (mem_filter.mp hg).1
        · exact (mem_filter.mp hg).1
    · intro hg
      by_cases hge : g.start = e.start
      · have hsame := horder.1 g (mem_filter.mp hg).1 e hcon.1 hge
        exact mem_insert.mpr (Or.inl hsame)
      · apply mem_insert.mpr
        right
        apply mem_union.mpr
        rcases lt_or_gt_of_ne hge with hl | hr
        · exact Or.inl (mem_filter.mpr ⟨hg, hl⟩)
        · exact Or.inr (mem_filter.mpr ⟨hg, hr⟩)
  change L.card + R.card + 1 = _
  rw [← card_union_of_disjoint hdisj, ← card_insert_of_notMem hnot, heq]

/-- The END child keeps its complete truncated base and only deletes the
pivot address from eligibility. It needs no depth increments. -/
def endEligible (P E : Finset ℕ) (e : Hull) : Finset ℕ :=
  (E ∩ leftBase P e).erase e.start

/-- END restriction preserves admissibility with the inherited depths. -/
theorem end_admissible {w : ℕ} {S : Finset Hull} {P E : Finset ℕ}
    {depth : ℕ → ℕ} {e : Hull} (h : Admissible w S P E depth) :
    Admissible w (leftSources S e) (leftBase P e) (endEligible P E e) depth := by
  intro z hz
  have hc := coverage_mono (filter_subset (fun g => g.finish ≤ e.finish) S)
    ((erase_subset _ _).trans inter_subset_left : endEligible P E e ⊆ E) z
  exact (Nat.add_le_add_left hc _).trans (h z (mem_filter.mp hz).1)

/-- END restriction cannot increase public mass. -/
theorem end_mass_le (P : Finset ℕ) (depth : ℕ → ℕ) (e : Hull) :
    mass (leftBase P e) depth ≤ mass P depth := by
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro z hzP hzL
  exact weight_nonneg (depth z)

/-- Removing an eligible END pivot strictly decreases eligibility, even if
its physical interval does not shrink. -/
theorem end_eligible_card_lt {P E : Finset ℕ} {e : Hull} (ha : e.start ∈ E) :
    (endEligible P E e).card < E.card := by
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨(erase_subset _ _).trans inter_subset_left, ?_⟩
  intro heq
  have hmem : e.start ∈ endEligible P E e := heq.symm ▸ ha
  exact (mem_erase.mp hmem).1 rfl

end MonoidProduct.Jones
