/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.EventWord

/-!
# Minimal intervals are the event hierarchy

Source: `jones.tex`, `lem:events` (`square-root-products-and-optimization.tex`, `jg:events`,
`jg:rank-event`).  For an ordered list `L` of placed letters of `J_{k+2}`, `eventLevel k L t`
is the family of level-`t` event hulls: level `0` is the non-identity hulls, and level `t + 1`
is level `t` of the cup derivative `deriv L` (a list of letters of `J_k`).  The rank threshold
at level `t` is `p_t = (k + 2) - 2 (t + 1)`, written additively.

* `rank_wordProd_add_le_iff`: the product over an interval `J` has rank at most `p_t` exactly
  when `J` contains a level-`t` hull (induction on `t`, using `rank_wordProd_deriv`).
* `eventLevel_strictlyOrdered`, `eventLevel_valid`: hulls of one level have strictly increasing
  starts and ends.
* `mem_eventLevel_iff_minimal`: **the level-`t` hulls are exactly the inclusion-minimal intervals
  whose product has rank at most `p_t`.**
* `rank_wordProd_of_mem_eventLevel`: each level-`t` hull has rank exactly `p_t` (a hull of rank at
  most `p_{t+1}` would contain two level-`t` hulls; parity of the rank).
* `eventLevel_succ_eq_next`: level `t + 1` is the consecutive-pair family of level `t` selected
  by the rank bridge "the pair hull has rank at most `p_{t+1}`" (`EventHierarchy.next`).
-/

namespace MonoidProduct.Jones

open EventHierarchy

/-- **The level-`t` event hulls.** -/
def eventLevel : (k : ℕ) → List (Item k) → ℕ → Finset Hull
  | _, L, 0 => activeHulls L
  | k + 2, L, t + 1 => eventLevel k (deriv L) t
  | _, _, _ + 1 => ∅

/-- The rank of the product over `J` is at most the threshold of level `t`. -/
def RankAtMost {k : ℕ} (L : List (Item k)) (t : ℕ) (J : Hull) : Prop :=
  (wordProd L J).rank + 2 * (t + 1) ≤ k + 2

/-- `J` is an inclusion-minimal interval whose product has rank at most the level-`t`
threshold. -/
def IsMinimalInterval {k : ℕ} (L : List (Item k)) (t : ℕ) (J : Hull) : Prop :=
  RankAtMost L t J ∧ ∀ J' : Hull, Inside J' J → RankAtMost L t J' → J' = J

/-! ### Order facts -/

private theorem inside_refl (h : Hull) : Inside h h := ⟨le_rfl, le_rfl⟩

private theorem inside_trans {a b c : Hull} (hab : Inside a b) (hbc : Inside b c) :
    Inside a c :=
  ⟨hbc.1.trans hab.1, hab.2.trans hbc.2⟩

/-- In a strictly ordered family, a member inside another member is that member. -/
private theorem eq_of_inside {S : Finset Hull} (hS : StrictlyOrdered S) {h J : Hull}
    (hh : h ∈ S) (hJ : J ∈ S) (hin : Inside h J) : h = J := by
  rcases lt_or_eq_of_le hin.1 with hlt | heq
  · exact absurd hin.2 (not_le.mpr (hS.2 J hJ h hh hlt))
  · exact (hS.1 J hJ h hh heq).symm

/-- Both members of a strictly ordered pair lie in their pair hull. -/
private theorem inside_pairHull {S : Finset Hull} (hS : StrictlyOrdered S) {e f : Hull}
    (hef : Consecutive S e f) : Inside e (pairHull e f) ∧ Inside f (pairHull e f) :=
  ⟨⟨le_rfl, (hS.2 e hef.1 f hef.2.1 hef.2.2.1).le⟩, ⟨hef.2.2.1.le, le_rfl⟩⟩

/-- Two items of an ordered list are equal or strictly ordered one way or the other. -/
private theorem ItemsOrdered.trichotomy {k : ℕ} {L : List (Item k)} (hL : ItemsOrdered L)
    {x y : Item k} (hx : x ∈ L) (hy : y ∈ L) :
    x = y ∨ (x.hull.start < y.hull.start ∧ x.hull.finish < y.hull.finish) ∨
      (y.hull.start < x.hull.start ∧ y.hull.finish < x.hull.finish) := by
  exact List.Pairwise.forall_of_forall_of_flip (R := fun a b : Item k => a = b ∨
      (a.hull.start < b.hull.start ∧ a.hull.finish < b.hull.finish) ∨
      (b.hull.start < a.hull.start ∧ b.hull.finish < a.hull.finish)) (fun _ _ => Or.inl rfl)
    (hL.1.imp fun h => Or.inr (Or.inl h)) (hL.1.imp fun h => Or.inr (Or.inr h)) hx hy

private theorem mem_activeHulls {k : ℕ} {L : List (Item k)} {h : Hull} :
    h ∈ activeHulls L ↔ ∃ x ∈ L, x.letter.isSome ∧ x.hull = h := by
  simp [activeHulls, actives, and_assoc]

private theorem activeHulls_strictlyOrdered {k : ℕ} {L : List (Item k)} (hL : ItemsOrdered L) :
    StrictlyOrdered (activeHulls L) := by
  constructor
  · intro e he f hf hef
    obtain ⟨x, hx, -, rfl⟩ := mem_activeHulls.mp he
    obtain ⟨y, hy, -, rfl⟩ := mem_activeHulls.mp hf
    rcases hL.trichotomy hx hy with rfl | h | h
    · rfl
    · omega
    · omega
  · intro e he f hf hef
    obtain ⟨x, hx, -, rfl⟩ := mem_activeHulls.mp he
    obtain ⟨y, hy, -, rfl⟩ := mem_activeHulls.mp hf
    rcases hL.trichotomy hx hy with rfl | h | h
    · omega
    · exact h.2
    · omega

private theorem eventLevel_succ_of_lt_two {k : ℕ} (hk : k < 2) (L : List (Item k)) (t : ℕ) :
    eventLevel k L (t + 1) = ∅ := by
  rcases k with _ | _ | k
  · rfl
  · rfl
  · omega

/-- Every event hull contains a non-identity hull of the list. -/
private theorem exists_active_inside {k : ℕ} {L : List (Item k)} (hL : ItemsOrdered L) (t : ℕ) :
    ∀ h ∈ eventLevel k L t, ∃ e ∈ L, e.letter.isSome ∧ Inside e.hull h := by
  induction t generalizing k L with
  | zero =>
    intro h hh
    rw [eventLevel] at hh
    obtain ⟨e, he, hsome, rfl⟩ := mem_activeHulls.mp hh
    exact ⟨e, he, hsome, inside_refl _⟩
  | succ t ih =>
    rcases k with _ | _ | k
    · simp [eventLevel_succ_of_lt_two]
    · simp [eventLevel_succ_of_lt_two]
    · intro h hh
      obtain ⟨g, hg, -, hgin⟩ := ih hL.deriv h hh
      obtain ⟨e, f, hef, hgef⟩ := exists_consecutive_of_mem_deriv hL hg
      obtain ⟨x, hx, hsome, rfl⟩ := mem_activeHulls.mp hef.1
      exact ⟨x, hx, hsome, inside_trans (inside_pairHull (activeHulls_strictlyOrdered hL) hef).1
        (hgef ▸ hgin)⟩

/-- Every hull of level `t + 1` is the pair hull of two consecutive level-`t` hulls. -/
private theorem exists_consecutive_of_mem_eventLevel_succ {k : ℕ} {L : List (Item k)}
    (hL : ItemsOrdered L) (t : ℕ) :
    ∀ g ∈ eventLevel k L (t + 1),
      ∃ e f, Consecutive (eventLevel k L t) e f ∧ g = pairHull e f := by
  induction t generalizing k L with
  | zero =>
    rcases k with _ | _ | k
    · simp [eventLevel_succ_of_lt_two]
    · simp [eventLevel_succ_of_lt_two]
    · intro g hg
      change g ∈ eventLevel k (deriv L) 0 at hg
      rw [eventLevel] at hg
      obtain ⟨x, hx, -, rfl⟩ := mem_activeHulls.mp hg
      obtain ⟨e, f, hef, hx'⟩ := exists_consecutive_of_mem_deriv hL hx
      refine ⟨e, f, ?_, hx'⟩
      rw [eventLevel]
      exact hef
  | succ t ih =>
    rcases k with _ | _ | k
    · simp [eventLevel_succ_of_lt_two]
    · simp [eventLevel_succ_of_lt_two]
    · exact ih hL.deriv

/-- **Rank characterization.** -/
theorem rank_wordProd_add_le_iff {k : ℕ} {L : List (Item k)} (hL : ItemsOrdered L) (t : ℕ)
    (J : Hull) : RankAtMost L t J ↔ ∃ h ∈ eventLevel k L t, Inside h J := by
  induction t generalizing k L with
  | zero =>
    have key : RankAtMost L 0 J ↔ wordProd L J ≠ 1 := by
      unfold RankAtMost
      constructor
      · intro h h1
        rw [h1, Diagram.rank_one] at h
        omega
      · intro h
        have := Diagram.rank_add_two_le_of_ne_one _ h
        omega
    rw [key, Ne, wordProd_eq_one_iff, eventLevel]
    constructor
    · intro h
      simp only [not_forall] at h
      obtain ⟨e, he, hin, hne⟩ := h
      exact ⟨e.hull,
        mem_activeHulls.mpr ⟨e, he, Option.isSome_iff_ne_none.mpr hne, rfl⟩, hin⟩
    · rintro ⟨_, hh, hin⟩ h
      obtain ⟨e, he, hsome, rfl⟩ := mem_activeHulls.mp hh
      exact Option.isSome_iff_ne_none.mp hsome (h e he hin)
  | succ t ih =>
    rcases k with _ | _ | k
    · rw [eventLevel_succ_of_lt_two (by omega)]
      have := Diagram.rank_le (wordProd L J)
      simp only [RankAtMost, Finset.notMem_empty, false_and, exists_false, iff_false]
      omega
    · rw [eventLevel_succ_of_lt_two (by omega)]
      have := Diagram.rank_le (wordProd L J)
      simp only [RankAtMost, Finset.notMem_empty, false_and, exists_false, iff_false]
      omega
    · change RankAtMost L (t + 1) J ↔ ∃ h ∈ eventLevel k (deriv L) t, Inside h J
      by_cases hJ : ∃ e ∈ L, e.letter.isSome ∧ Inside e.hull J
      · refine Iff.trans ?_ (ih hL.deriv)
        unfold RankAtMost
        rw [rank_wordProd_deriv hL J hJ]
        omega
      · have h1 : wordProd L J = 1 := by
          rw [wordProd_eq_one_iff]
          intro e he hin
          by_contra hne
          exact hJ ⟨e, he, Option.isSome_iff_ne_none.mpr hne, hin⟩
        constructor
        · intro h
          unfold RankAtMost at h
          rw [h1, Diagram.rank_one] at h
          omega
        · rintro ⟨h, hh, hin⟩
          obtain ⟨e, he, hsome, hein⟩ := exists_active_inside hL (t + 1) h hh
          exact absurd ⟨e, he, hsome, inside_trans hein hin⟩ hJ

theorem eventLevel_strictlyOrdered {k : ℕ} {L : List (Item k)} (hL : ItemsOrdered L) (t : ℕ) :
    StrictlyOrdered (eventLevel k L t) := by
  induction t generalizing k L with
  | zero =>
    rw [eventLevel]
    exact activeHulls_strictlyOrdered hL
  | succ t ih =>
    rcases k with _ | _ | k
    · rw [eventLevel_succ_of_lt_two (by omega)]
      exact ⟨by simp, by simp⟩
    · rw [eventLevel_succ_of_lt_two (by omega)]
      exact ⟨by simp, by simp⟩
    · exact ih hL.deriv

theorem eventLevel_valid {k : ℕ} {L : List (Item k)} (hL : ItemsOrdered L) (t : ℕ) :
    ∀ h ∈ eventLevel k L t, h.start ≤ h.finish := by
  induction t generalizing k L with
  | zero =>
    intro h hh
    rw [eventLevel] at hh
    obtain ⟨e, he, -, rfl⟩ := mem_activeHulls.mp hh
    exact hL.2 e he
  | succ t ih =>
    rcases k with _ | _ | k
    · simp [eventLevel_succ_of_lt_two]
    · simp [eventLevel_succ_of_lt_two]
    · exact ih hL.deriv

/-- **`lem:events`: the level-`t` hulls are the minimal intervals of rank at most `p_t`.** -/
theorem mem_eventLevel_iff_minimal {k : ℕ} {L : List (Item k)} (hL : ItemsOrdered L) (t : ℕ)
    (J : Hull) : J ∈ eventLevel k L t ↔ IsMinimalInterval L t J := by
  have hS := eventLevel_strictlyOrdered hL t
  constructor
  · intro hJ
    refine ⟨(rank_wordProd_add_le_iff hL t J).2 ⟨J, hJ, inside_refl J⟩,
      fun J' hJ' hrank => ?_⟩
    obtain ⟨h, hh, hhJ'⟩ := (rank_wordProd_add_le_iff hL t J').1 hrank
    have hhJ : h = J := eq_of_inside hS hh hJ (inside_trans hhJ' hJ')
    rw [hhJ] at hhJ'
    obtain ⟨h1, h2⟩ := hJ'
    obtain ⟨h3, h4⟩ := hhJ'
    ext <;> omega
  · rintro ⟨hrank, hmin⟩
    obtain ⟨h, hh, hhJ⟩ := (rank_wordProd_add_le_iff hL t J).1 hrank
    rwa [← hmin h hhJ ((rank_wordProd_add_le_iff hL t h).2 ⟨h, hh, inside_refl h⟩)]

/-- Each level-`t` hull has rank exactly `p_t`. -/
theorem rank_wordProd_of_mem_eventLevel {k : ℕ} {L : List (Item k)} (hL : ItemsOrdered L)
    {t : ℕ} {h : Hull} (hh : h ∈ eventLevel k L t) : (wordProd L h).rank + 2 * (t + 1) = k + 2 := by
  have hle : RankAtMost L t h := (rank_wordProd_add_le_iff hL t h).2 ⟨h, hh, inside_refl h⟩
  unfold RankAtMost at hle
  have hpar := Diagram.rank_mod_two (wordProd L h)
  by_contra hne
  have hnext : RankAtMost L (t + 1) h := by
    unfold RankAtMost
    omega
  obtain ⟨g, hg, hgh⟩ := (rank_wordProd_add_le_iff hL (t + 1) h).1 hnext
  obtain ⟨e, f, hef, rfl⟩ := exists_consecutive_of_mem_eventLevel_succ hL t g hg
  have hS := eventLevel_strictlyOrdered hL t
  have he : e = h := eq_of_inside hS hef.1 hh (inside_trans (inside_pairHull hS hef).1 hgh)
  have hf : f = h := eq_of_inside hS hef.2.1 hh (inside_trans (inside_pairHull hS hef).2 hgh)
  have hlt := hef.2.2.1
  rw [he, hf] at hlt
  exact lt_irrefl _ hlt

/-- Level `t + 1` is selected from consecutive level-`t` pairs by the rank bridge. -/
theorem eventLevel_succ_eq_next {k : ℕ} {L : List (Item k)} (hL : ItemsOrdered L) (t : ℕ) :
    eventLevel k L (t + 1) =
      next (eventLevel k L t) (fun e f => RankAtMost L (t + 1) (pairHull e f)) := by
  have hS := eventLevel_strictlyOrdered hL t
  ext g
  rw [mem_next]
  constructor
  · intro hg
    obtain ⟨e, f, hef, rfl⟩ := exists_consecutive_of_mem_eventLevel_succ hL t g hg
    exact ⟨e, f, hef, (rank_wordProd_add_le_iff hL (t + 1) _).2 ⟨_, hg, inside_refl _⟩, rfl⟩
  · rintro ⟨e, f, hef, hrank, rfl⟩
    obtain ⟨g, hg, hgin⟩ := (rank_wordProd_add_le_iff hL (t + 1) _).1 hrank
    obtain ⟨e', f', he'f', rfl⟩ := exists_consecutive_of_mem_eventLevel_succ hL t g hg
    have hgin' : e.start ≤ e'.start ∧ f'.finish ≤ f.finish := hgin
    have hstart : e.start = e'.start := by
      by_contra hne
      have hf : f.start ≤ e'.start := hef.2.2.2 e' he'f'.1 (lt_of_le_of_ne hgin'.1 hne)
      exact absurd hgin'.2 (not_le.mpr (hS.2 f hef.2.1 f' he'f'.2.1 (hf.trans_lt he'f'.2.2.1)))
    obtain rfl : e = e' := hS.1 e hef.1 e' he'f'.1 hstart
    rwa [consecutive_successor_unique hS hef he'f']

end MonoidProduct.Jones
