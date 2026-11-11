/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.Overlap
import Mathlib.Data.Finset.Max

/-!
# Consecutive-pair event geometry and complete crossing candidates

Starting from singleton physical events, each level retains an arbitrary
bridge-selected subfamily of consecutive-pair hulls. This module constructs
that finite hierarchy and proves endpoint order, crossing-list completeness,
and level-dependent crossing and closed-coverage bounds.

The bridge predicates are explicit data. Identifying them with concrete Jones
derivative records and proving rank-minimality remain separate algebraic
obligations. The finite candidate lists here are mathematical specifications,
not quantum queries to an unknown event set.
-/

namespace MonoidProduct.Jones.EventHierarchy

open Finset
attribute [local instance] Classical.propDecidable

/-- A physical pair hull keeps the first source's start and its successor's end. -/
def pairHull (e f : Hull) : Hull := ⟨e.start, f.finish⟩

/-- All consecutive pairs whose explicit bridge test is nonidentity. -/
noncomputable def pairs (S : Finset Hull) (bridge : Hull → Hull → Prop) : Finset (Hull × Hull) :=
  (S ×ˢ S).filter fun p => Consecutive S p.1 p.2 ∧ bridge p.1 p.2

/-- The next finite event family consists exactly of the selected pair hulls. -/
noncomputable def next (S : Finset Hull) (bridge : Hull → Hull → Prop) : Finset Hull :=
  (pairs S bridge).image fun p => pairHull p.1 p.2

/-- Pair membership contains genuine successorhood in the full source family. -/
theorem mem_pairs {S : Finset Hull} {bridge : Hull → Hull → Prop} {e f : Hull} :
    (e, f) ∈ pairs S bridge ↔ Consecutive S e f ∧ bridge e f := by
  simp only [pairs, mem_filter, mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1.1, h.1.2.1⟩, h⟩⟩

/-- Every next-level hull has its exact consecutive defining source pair. -/
theorem mem_next {S : Finset Hull} {bridge : Hull → Hull → Prop} {g : Hull} :
    g ∈ next S bridge ↔ ∃ e f, Consecutive S e f ∧ bridge e f ∧ pairHull e f = g := by
  simp only [next, mem_image, Prod.exists, mem_pairs]
  aesop

/-- A source has at most one immediate successor in a distinct-start family. -/
theorem consecutive_successor_unique {S : Finset Hull} {e f g : Hull}
    (horder : StrictlyOrdered S) (hf : Consecutive S e f) (hg : Consecutive S e g) : f = g := by
  apply horder.1 f hf.2.1 g hg.2.1
  exact le_antisymm (hf.2.2.2 g hg.2.1 hg.2.2.1) (hg.2.2.2 f hf.2.1 hf.2.2.1)

/-- Endpoint order also respects a non-strict comparison of starts. -/
theorem finish_le_of_start_le {S : Finset Hull} (horder : StrictlyOrdered S)
    {e f : Hull} (he : e ∈ S) (hf : f ∈ S) (hstart : e.start ≤ f.start) :
    e.finish ≤ f.finish := by
  rcases lt_or_eq_of_le hstart with hlt | heq
  · exact (horder.2 e he f hf hlt).le
  · rw [horder.1 e he f hf heq]

/-- Selecting consecutive bridges preserves distinct starts and strictly
increasing ends, even when the source hulls overlap. -/
theorem next_strictlyOrdered {S : Finset Hull} (horder : StrictlyOrdered S)
    (bridge : Hull → Hull → Prop) : StrictlyOrdered (next S bridge) := by
  constructor
  · intro u hu v hv huv
    obtain ⟨e, f, hef, _, rfl⟩ := mem_next.mp hu
    obtain ⟨g, h, hgh, _, rfl⟩ := mem_next.mp hv
    have heg : e = g := horder.1 e hef.1 g hgh.1 huv
    subst g
    have hfh := consecutive_successor_unique horder hef hgh
    rw [hfh]
  · intro u hu v hv huv
    obtain ⟨e, f, hef, _, rfl⟩ := mem_next.mp hu
    obtain ⟨g, h, hgh, _, rfl⟩ := mem_next.mp hv
    have hfg : f.start ≤ g.start := hef.2.2.2 g hgh.1 huv
    exact horder.2 f hef.2.1 h hgh.2.1 (hfg.trans_lt hgh.2.2.1)

/-- Valid physical hulls remain valid at the next level. -/
theorem next_valid {S : Finset Hull} (horder : StrictlyOrdered S)
    (hvalid : ∀ e ∈ S, e.start ≤ e.finish) (bridge : Hull → Hull → Prop) :
    ∀ g ∈ next S bridge, g.start ≤ g.finish := by
  intro g hg
  obtain ⟨e, f, hef, _, rfl⟩ := mem_next.mp hg
  exact (hvalid e hef.1).trans (horder.2 e hef.1 f hef.2.1 hef.2.2.1).le

/-- Crossing the physical cut between m and m+1. Singleton hulls never cross. -/
def Crosses (e : Hull) (m : ℕ) : Prop := e.start ≤ m ∧ m < e.finish

/-- Eligible lower hulls crossing a cut. Eligibility refers only to starts. -/
noncomputable def crossing (S : Finset Hull) (E : Finset ℕ) (m : ℕ) : Finset Hull :=
  (eligibleSources S E).filter fun e => Crosses e m

/-- Eligible lower hulls wholly left of the cut, including the endpoint m. -/
noncomputable def whollyLeft (S : Finset Hull) (E : Finset ℕ) (m : ℕ) : Finset Hull :=
  (eligibleSources S E).filter fun e => e.finish ≤ m

/-- The rightmost eligible wholly-left hull, as a finite zero-or-one list. -/
noncomputable def lastLeft (S : Finset Hull) (E : Finset ℕ) (m : ℕ) : Finset Hull :=
  (whollyLeft S E m).filter fun e => ∀ f ∈ whollyLeft S E m, f.start ≤ e.start

/-- The complete lower-source candidate list for crossing pair recovery. -/
noncomputable def candidates (S : Finset Hull) (E : Finset ℕ) (m : ℕ) : Finset Hull :=
  crossing S E m ∪ lastLeft S E m

/-- The fully-left part contributes at most one candidate. -/
theorem lastLeft_card_le_one {S : Finset Hull} (horder : StrictlyOrdered S)
    (E : Finset ℕ) (m : ℕ) : (lastLeft S E m).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he f hf
  have heS := (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).1
  have hfS := (mem_filter.mp (mem_filter.mp (mem_filter.mp hf).1).1).1
  exact horder.1 e heS f hfS (le_antisymm
    ((mem_filter.mp hf).2 e (mem_filter.mp he).1)
    ((mem_filter.mp he).2 f (mem_filter.mp hf).1))

/-- If an eligible wholly-left source exists, its rightmost candidate exists;
no choice of an arbitrary source replaces this extremal requirement. -/
theorem lastLeft_nonempty {S : Finset Hull} {E : Finset ℕ} {m : ℕ}
    (h : (whollyLeft S E m).Nonempty) : (lastLeft S E m).Nonempty := by
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image (whollyLeft S E m) Hull.start h
  exact ⟨e, mem_filter.mpr ⟨he, hmax⟩⟩

/-- Every candidate is an eligible original source. -/
theorem candidates_subset (S : Finset Hull) (E : Finset ℕ) (m : ℕ) :
    candidates S E m ⊆ eligibleSources S E := by
  intro e he
  rcases mem_union.mp he with he | he
  · exact (mem_filter.mp he).1
  · exact (mem_filter.mp (mem_filter.mp he).1).1

/-- Crossing-list size grows by at most one per event level. -/
theorem candidates_card_le {S : Finset Hull} (horder : StrictlyOrdered S)
    (E : Finset ℕ) (m : ℕ) :
    (candidates S E m).card ≤ (crossing S E m).card + 1 := by
  exact (card_union_le _ _).trans (Nat.add_le_add_left (lastLeft_card_le_one horder E m) _)

/-- Completeness of the higher-finder crossing candidate list. If a genuine
consecutive pair crosses the cut, its first source either crosses itself or
is the rightmost eligible hull wholly on the left. The successor need not be
eligible, and positive-length overlap is allowed. -/
theorem crossing_first_mem_candidates {S : Finset Hull} {E : Finset ℕ} {m : ℕ}
    (horder : StrictlyOrdered S) {e f : Hull} (hef : Consecutive S e f)
    (heE : e.start ∈ E) (hcross : Crosses (pairHull e f) m) :
    e ∈ candidates S E m := by
  have heEligible : e ∈ eligibleSources S E := mem_filter.mpr ⟨hef.1, heE⟩
  by_cases hecross : Crosses e m
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨heEligible, hecross⟩))
  · have heleft : e.finish ≤ m := by
      have hes : e.start ≤ m := hcross.1
      simp only [Crosses] at hecross
      omega
    apply mem_union.mpr
    right
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨heEligible, heleft⟩, ?_⟩
    intro g hg
    have hgS := (mem_filter.mp (mem_filter.mp hg).1).1
    have hgle := (mem_filter.mp hg).2
    by_contra hn
    have heg : e.start < g.start := lt_of_not_ge hn
    have hfg : f.start ≤ g.start := hef.2.2.2 g hgS heg
    have hends := finish_le_of_start_le horder hef.2.1 hgS hfg
    have hmf : m < f.finish := hcross.2
    omega

/-- Candidate successor checks keep precisely the eligible crossing pairs
whose bridge test succeeds. Filtering includes physical crossing verification. -/
noncomputable def crossingPairs (S : Finset Hull) (E : Finset ℕ) (m : ℕ)
    (bridge : Hull → Hull → Prop) : Finset (Hull × Hull) :=
  (pairs S bridge).filter fun p => p.1 ∈ candidates S E m ∧ Crosses (pairHull p.1 p.2) m

/-- The candidate construction loses no genuine crossing pair and introduces
none when each candidate's actual immediate successor and bridge are checked. -/
theorem mem_crossingPairs {S : Finset Hull} {E : Finset ℕ} {m : ℕ}
    {bridge : Hull → Hull → Prop} (horder : StrictlyOrdered S) {e f : Hull} :
    (e, f) ∈ crossingPairs S E m bridge ↔
      Consecutive S e f ∧ bridge e f ∧ e.start ∈ E ∧ Crosses (pairHull e f) m := by
  simp only [crossingPairs, mem_filter, mem_pairs]
  constructor
  · rintro ⟨⟨hef, hb⟩, he, hc⟩
    exact ⟨hef, hb, (mem_filter.mp (candidates_subset S E m he)).2, hc⟩
  · rintro ⟨hef, hb, he, hc⟩
    exact ⟨⟨hef, hb⟩, crossing_first_mem_candidates horder hef he hc, hc⟩

/-- Recovering the next-level crossing hulls from the checked lower candidate
pairs is exact, including duplicate removal by finite-set image. -/
theorem crossing_next_eq {S : Finset Hull} (horder : StrictlyOrdered S)
    (E : Finset ℕ) (m : ℕ) (bridge : Hull → Hull → Prop) :
    crossing (next S bridge) E m =
      (crossingPairs S E m bridge).image (fun p => pairHull p.1 p.2) := by
  ext g
  simp only [crossing, eligibleSources, mem_filter, mem_next, mem_image, Prod.exists]
  constructor
  · rintro ⟨⟨⟨e, f, hef, hb, rfl⟩, he⟩, hc⟩
    exact ⟨e, f, (mem_crossingPairs horder).mpr ⟨hef, hb, he, hc⟩, rfl⟩
  · rintro ⟨e, f, hp, rfl⟩
    obtain ⟨hef, hb, he, hc⟩ := (mem_crossingPairs horder).mp hp
    exact ⟨⟨⟨e, f, hef, hb, rfl⟩, he⟩, hc⟩

/-- A candidate supplies at most one checked pair, since its actual successor
is unique. Thus candidate-list size controls the number of recovery calls. -/
theorem crossingPairs_card_le {S : Finset Hull} (horder : StrictlyOrdered S)
    (E : Finset ℕ) (m : ℕ) (bridge : Hull → Hull → Prop) :
    (crossingPairs S E m bridge).card ≤ (candidates S E m).card := by
  have hinj : Set.InjOn Prod.fst (↑(crossingPairs S E m bridge) : Set (Hull × Hull)) := by
    intro p hp q hq heq
    have hpcon := ((mem_crossingPairs horder).mp hp).1
    have hqcon := ((mem_crossingPairs horder).mp hq).1
    apply Prod.ext heq
    apply consecutive_successor_unique horder hpcon
    simpa only [heq] using hqcon
  calc
    _ = ((crossingPairs S E m bridge).image Prod.fst).card :=
      (card_image_iff.mpr hinj).symm
    _ ≤ _ := card_le_card (by
      intro e he
      obtain ⟨p, hp, rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hp).2.1)

/-- One bridge level adds at most one to the number of eligible crossing hulls. -/
theorem crossing_next_card_le {S : Finset Hull} (horder : StrictlyOrdered S)
    (E : Finset ℕ) (m : ℕ) (bridge : Hull → Hull → Prop) :
    (crossing (next S bridge) E m).card ≤ (crossing S E m).card + 1 := by
  rw [crossing_next_eq horder E m bridge]
  exact (card_image_le).trans ((crossingPairs_card_le horder E m bridge).trans
    (candidates_card_le horder E m))

/-- Singleton level-zero hull at an actual physical address. -/
def pointHull (a : ℕ) : Hull := ⟨a, a⟩

/-- Initial events at a fixed finite set of active physical addresses. -/
def points (A : Finset ℕ) : Finset Hull := A.image pointHull

/-- Singleton events satisfy strict common endpoint order. -/
theorem points_strictlyOrdered (A : Finset ℕ) : StrictlyOrdered (points A) := by
  constructor
  · intro e he f hf h
    obtain ⟨a, _, rfl⟩ := mem_image.mp he
    obtain ⟨b, _, rfl⟩ := mem_image.mp hf
    exact congrArg pointHull h
  · intro e he f hf h
    obtain ⟨a, _, rfl⟩ := mem_image.mp he
    obtain ⟨b, _, rfl⟩ := mem_image.mp hf
    exact h

/-- No level-zero hull crosses a physical cut. This includes a singleton at m. -/
theorem crossing_points_eq_empty (A E : Finset ℕ) (m : ℕ) :
    crossing (points A) E m = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  have hp := (mem_filter.mp (mem_filter.mp he).1).1
  obtain ⟨a, _, rfl⟩ := mem_image.mp hp
  have hc := (mem_filter.mp he).2
  exact (not_lt_of_ge hc.1) hc.2

/-- Finite consecutive-bridge hierarchy; bridge selection may vary by level.
The initial set and bridge predicates are mathematical input-dependent data,
not oracles supplied to the finder algorithm. -/
noncomputable def level (A : Finset ℕ) (bridge : ℕ → Hull → Hull → Prop) : ℕ → Finset Hull
  | 0 => points A
  | t + 1 => next (level A bridge t) (bridge t)

/-- Every constructed bridge level has strictly ordered starts and ends. -/
theorem level_strictlyOrdered (A : Finset ℕ) (bridge : ℕ → Hull → Hull → Prop) (t : ℕ) :
    StrictlyOrdered (level A bridge t) := by
  induction t with
  | zero => exact points_strictlyOrdered A
  | succ t ih => exact next_strictlyOrdered ih (bridge t)

/-- At most t eligible level-t hulls cross any physical cut. -/
theorem level_crossing_card_le (A E : Finset ℕ) (bridge : ℕ → Hull → Hull → Prop)
    (t m : ℕ) : (crossing (level A bridge t) E m).card ≤ t := by
  induction t with
  | zero => simp [level, crossing_points_eq_empty]
  | succ t ih =>
    exact (crossing_next_card_le (level_strictlyOrdered A bridge t) E m (bridge t)).trans
      (Nat.add_le_add_right ih 1)

/-- At most one hull in a strictly ordered family ends at a given coordinate. -/
theorem ending_card_le_one {S : Finset Hull} (horder : StrictlyOrdered S)
    (E : Finset ℕ) (z : ℕ) :
    ((eligibleSources S E).filter fun e => e.finish = z).card ≤ 1 := by
  apply card_le_one.mpr
  intro e he f hf
  have heS := (mem_filter.mp (mem_filter.mp he).1).1
  have hfS := (mem_filter.mp (mem_filter.mp hf).1).1
  have hez := (mem_filter.mp he).2
  have hfz := (mem_filter.mp hf).2
  apply horder.1 e heS f hfS
  rcases lt_trichotomy e.start f.start with hlt | heq | hgt
  · have := horder.2 e heS f hfS hlt
    omega
  · exact heq
  · have := horder.2 f hfS e heS hgt
    omega

/-- Closed coverage is bounded by strict crossing count plus one possible
ending hull. The endpoint contribution is necessary for singleton events. -/
theorem coverage_le_crossing_add_one {S : Finset Hull} (horder : StrictlyOrdered S)
    (E : Finset ℕ) (z : ℕ) : coverage S E z ≤ (crossing S E z).card + 1 := by
  have hsub : covering S E z ⊆ crossing S E z ∪
      (eligibleSources S E).filter (fun e => e.finish = z) := by
    intro e he
    obtain ⟨heS, heE, hes, hze⟩ := mem_filter.mp he
    have hm : e ∈ eligibleSources S E := mem_filter.mpr ⟨heS, heE⟩
    rcases lt_or_eq_of_le hze with hlt | heq
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hm, hes, hlt⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hm, heq.symm⟩))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (ending_card_le_one horder E z) _))

/-- At most t+1 constructed level-t hulls cover any original physical address.
No disjointness premise or rank-semantics axiom is used. -/
theorem level_coverage_le (A E : Finset ℕ) (bridge : ℕ → Hull → Hull → Prop)
    (t z : ℕ) : coverage (level A bridge t) E z ≤ t + 1 :=
  (coverage_le_crossing_add_one (level_strictlyOrdered A bridge t) E z).trans
    (Nat.add_le_add_right (level_crossing_card_le A E bridge t z) 1)

/-- Closed-interval restriction retains complete hulls, not truncated records. -/
noncomputable def restrict (S : Finset Hull) (a b : ℕ) : Finset Hull :=
  S.filter fun e => a ≤ e.start ∧ e.finish ≤ b

/-- Consecutivity is unchanged between retained hulls. Any hypothetical
intervening source is also contained in the interval by endpoint order. -/
theorem consecutive_restrict_iff {S : Finset Hull} (horder : StrictlyOrdered S)
    {a b : ℕ} {e f : Hull} (he : a ≤ e.start ∧ e.finish ≤ b)
    (hf : a ≤ f.start ∧ f.finish ≤ b) :
    Consecutive (restrict S a b) e f ↔ Consecutive S e f := by
  constructor
  · intro h
    refine ⟨(mem_filter.mp h.1).1, (mem_filter.mp h.2.1).1, h.2.2.1, ?_⟩
    intro g hg heg
    by_contra hn
    have hgf : g.start < f.start := lt_of_not_ge hn
    have hends := horder.2 g hg f (mem_filter.mp h.2.1).1 hgf
    have hgR : g ∈ restrict S a b :=
      mem_filter.mpr ⟨hg, he.1.trans heg.le, hends.le.trans hf.2⟩
    exact hn (h.2.2.2 g hgR heg)
  · intro h
    exact ⟨mem_filter.mpr ⟨h.1, he⟩, mem_filter.mpr ⟨h.2.1, hf⟩, h.2.2.1,
      fun g hg heg => h.2.2.2 g (mem_filter.mp hg).1 heg⟩

/-- A consecutive-pair hull lies in an interval precisely when both complete
source hulls do. This uses endpoint order, not disjointness of the sources. -/
theorem pairHull_within_iff {S : Finset Hull} (horder : StrictlyOrdered S)
    {e f : Hull} (hef : Consecutive S e f) (a b : ℕ) :
    (a ≤ (pairHull e f).start ∧ (pairHull e f).finish ≤ b) ↔
      (a ≤ e.start ∧ e.finish ≤ b) ∧ (a ≤ f.start ∧ f.finish ≤ b) := by
  constructor
  · intro h
    exact ⟨⟨h.1, (horder.2 e hef.1 f hef.2.1 hef.2.2.1).le.trans h.2⟩,
      h.1.trans hef.2.2.1.le, h.2⟩
  · intro h
    exact ⟨h.1.1, h.2.2⟩

/-- Interval restriction commutes with one bridge step. No new adjacency or
crossing event is created by removing hulls outside the closed interval. -/
theorem next_restrict {S : Finset Hull} (horder : StrictlyOrdered S)
    (bridge : Hull → Hull → Prop) (a b : ℕ) :
    next (restrict S a b) bridge = restrict (next S bridge) a b := by
  ext g
  constructor
  · intro hg
    obtain ⟨e, f, hef, hb, rfl⟩ := mem_next.mp hg
    have he := (mem_filter.mp hef.1).2
    have hf := (mem_filter.mp hef.2.1).2
    have hp := (consecutive_restrict_iff horder he hf).mp hef
    exact mem_filter.mpr ⟨mem_next.mpr ⟨e, f, hp, hb, rfl⟩,
      (pairHull_within_iff horder hp a b).mpr ⟨he, hf⟩⟩
  · intro hg
    obtain ⟨hnext, hwithin⟩ := mem_filter.mp hg
    obtain ⟨e, f, hef, hb, rfl⟩ := mem_next.mp hnext
    obtain ⟨he, hf⟩ := (pairHull_within_iff horder hef a b).mp hwithin
    exact mem_next.mpr ⟨e, f, (consecutive_restrict_iff horder he hf).mpr hef, hb, rfl⟩

/-- Closed restriction of singleton events agrees exactly with restricting
the original active physical addresses. -/
theorem points_restrict (A : Finset ℕ) (a b : ℕ) :
    points (A.filter fun z => a ≤ z ∧ z ≤ b) = restrict (points A) a b := by
  ext e
  simp only [points, restrict, mem_image, mem_filter]
  constructor
  · rintro ⟨z, ⟨hz, hbounds⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hbounds⟩
  · rintro ⟨⟨z, hz, rfl⟩, hbounds⟩
    exact ⟨z, ⟨hz, hbounds⟩, rfl⟩

/-- Every constructed event level is interval-local: restricting the physical
word's initial active addresses retains exactly the full contained hulls.
The bridge tests are the same tests before and after restriction. -/
theorem level_restrict (A : Finset ℕ) (bridge : ℕ → Hull → Hull → Prop)
    (t a b : ℕ) :
    level (A.filter fun z => a ≤ z ∧ z ≤ b) bridge t = restrict (level A bridge t) a b := by
  induction t with
  | zero => exact points_restrict A a b
  | succ t ih =>
    change next (level (A.filter fun z => a ≤ z ∧ z ≤ b) bridge t) (bridge t) = _
    rw [ih]
    exact next_restrict (level_strictlyOrdered A bridge t) (bridge t) a b

/-- All constructed levels consist of valid full physical hulls. -/
theorem level_valid (A : Finset ℕ) (bridge : ℕ → Hull → Hull → Prop) (t : ℕ) :
    ∀ e ∈ level A bridge t, e.start ≤ e.finish := by
  induction t with
  | zero =>
    intro e he
    obtain ⟨a, _, rfl⟩ := mem_image.mp he
    exact le_rfl
  | succ t ih => exact next_valid (level_strictlyOrdered A bridge t) ih (bridge t)

/-- The structural multiplicity bound discharges the initial depth-zero
admissibility promise of the weighted-overlap library on every public base. -/
theorem level_initial_admissible (A P E : Finset ℕ)
    (bridge : ℕ → Hull → Hull → Prop) (t : ℕ) :
    Admissible (t + 1) (level A bridge t) P E (fun _ => 0) := by
  intro z _
  simpa only [Nat.zero_add] using level_coverage_le A E bridge t z

end MonoidProduct.Jones.EventHierarchy
