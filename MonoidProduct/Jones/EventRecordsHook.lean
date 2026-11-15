/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.EventRecords
import MonoidProduct.Jones.EventsHook
import MonoidProduct.Jones.RankQuotientFinder

/-!
# Records of hook–identity words and rank-minimal windows

For a hook–identity word `w : Fin N → Option (Fin (k + 1))` of `J_{k+2}`, `jonesRecord w t h` is
the derivative record of the level-`t` event `h` (`eventRecord` on `hookItems w`).  This module
connects the closed event hulls with the half-open physical windows of the rank-quotient finders
(`RankFinder`), which is the form used by `lem:records`.

* `jonesRecord_zero`: the level-zero record of the position `i` is `(a, a)` for the hook `h_a`.
* `jonesRecord_succ`: the record recursion for hook–identity words.
* `hookProd_eq_winProd`: the closed interval product `w_a ⋯ w_b` is the window product over
  `[a, b + 1)`.
* `mem_jonesEvents_iff_rankMinimal`: when `p_t = k - 2t` is a possible rank, the level-`t` events
  are exactly the closed intervals `[a, b]` whose window `[a, b + 1)` is rank-minimal for the
  threshold `k - 2t` (`lem:events` in window form).
* `firstSpec_lastSpec_of_mem_jonesEvents_succ`: inside a level-`(t+1)` event `[a, b]`, the
  canonical first and last rank-minimal windows of `[a, b + 1)` for the threshold of level `t`
  are its two defining level-`t` events, and the event's record is the bridge of their records.
  This is the recursion step of `lem:records`.

`levelFact` supplies the standing quotient condition `(k + 2) % 2 ≤ k - 2t` of the rank-quotient
finders from `2t + k % 2 ≤ k`.
-/

namespace MonoidProduct.Jones

open EventHierarchy

variable {k N : ℕ}

/-- When `p_t = k - 2t` is a possible rank of `J_{k+2}`, its rank ideal is nonempty. -/
theorem levelFact {k t : ℕ} (h : 2 * t + k % 2 ≤ k) : Fact ((k + 2) % 2 ≤ k - 2 * t) :=
  ⟨by omega⟩

/-- Every threshold `k - 2t` is a proper rank of `J_{k+2}`. -/
instance levelFact_lt {k t : ℕ} : Fact (k - 2 * t < k + 2) := ⟨by omega⟩

/-- The derivative record of a level-`t` event of a hook–identity word. -/
def jonesRecord (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (h : Hull) :
    Option (Fin (k + 1) × Fin (k + 1)) :=
  eventRecord k (hookItems w) t h

/-- The level-zero record at a position is `(a, a)` for the hook `h_a`, and `none` for the
identity. -/
theorem jonesRecord_zero (w : Fin N → Option (Fin (k + 1))) (i : Fin N) :
    jonesRecord w 0 ⟨i.val, i.val⟩ = (w i).map fun a => (a, a) := by
  rw [jonesRecord, eventRecord, activeRecord]
  have huniq : ∀ x ∈ actives (hookItems w), x.hull = ⟨i.val, i.val⟩ →
      x = ⟨⟨i.val, i.val⟩, (w i).map fun a => (a, a)⟩ := by
    intro x hx hxh
    obtain ⟨hx, -⟩ := List.mem_filter.mp hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    obtain rfl : j = i := Fin.ext (congrArg Hull.start hxh)
    rfl
  cases hf : (actives (hookItems w)).find? (fun e => decide (e.hull = ⟨i.val, i.val⟩)) with
  | some x =>
    have hp := List.find?_some hf
    rw [decide_eq_true_eq] at hp
    rw [huniq x (List.mem_of_find?_eq_some hf) hp]
    rfl
  | none =>
    have hnot := List.find?_eq_none.mp hf ⟨⟨i.val, i.val⟩, (w i).map fun a => (a, a)⟩
    cases hw : w i with
    | none => rfl
    | some a =>
      have hmem : (⟨⟨i.val, i.val⟩, (w i).map fun a => (a, a)⟩ : Item k) ∈
          actives (hookItems w) := by
        refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
        simp [hw]
      exact absurd (by simp) (hnot hmem)

/-- A hull has a level-`t` record exactly when it is a level-`t` event. -/
theorem jonesRecord_isSome_iff (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (h : Hull) :
    (jonesRecord w t h).isSome ↔ h ∈ jonesEvents w t := by
  exact eventRecord_isSome_iff (itemsOrdered_hookItems w) t h

/-- **Record recursion for hook–identity words.** -/
theorem jonesRecord_succ (w : Fin N → Option (Fin (k + 1))) {t : ℕ} {h : Hull}
    (hh : h ∈ jonesEvents w (t + 1)) :
    ∃ e f, Consecutive (jonesEvents w t) e f ∧ h = pairHull e f ∧
      ∃ ρ σ, jonesRecord w t e = some ρ ∧ jonesRecord w t f = some σ ∧
        jonesRecord w (t + 1) h = recordBridge ρ σ := by
  exact eventRecord_succ (itemsOrdered_hookItems w) hh

/-- Filtering a list and multiplying is multiplying with the identity off the filter. -/
private theorem prod_map_filter_eq_ite {α M : Type*} [Monoid M] (l : List α) (p : α → Bool)
    (g : α → M) :
    ((l.filter p).map g).prod = (l.map fun x => if p x then g x else 1).prod := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : p x
    · simp [hx, ih]
    · simp [hx, ih]

/-- A window all of whose padded letters are the identity has product `1`. -/
private theorem rangeProd_eq_one_of_forall {M : Type*} [Monoid M] {n : ℕ} (x : Fin n → M)
    {lo hi : ℕ} (h : ∀ i, lo ≤ i → i < hi → padAt x i = 1) : rangeProd x lo hi = 1 := by
  rw [rangeProd]
  refine List.prod_eq_one fun m hm => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
  rw [List.mem_range] at hj
  exact h _ (by omega) (by omega)

/-- The closed interval product `w_a ⋯ w_b` is the half-open window product over `[a, b + 1)`,
with identity padding beyond the word. -/
theorem hookProd_eq_winProd (w : Fin N → Option (Fin (k + 1))) (a b : ℕ) :
    hookProd w a b = winProd (Diagram.hookLetter (k + 2)) w a (b + 1) := by
  set g : Fin N → Diagram (k + 2) := fun i =>
    if a ≤ i.val ∧ i.val ≤ b then Diagram.hookLetter (k + 2) (w i) else 1 with hg
  have hout : ∀ i, ¬ (a ≤ i ∧ i ≤ b) → padAt g i = 1 := by
    intro i hi
    by_cases hN : i < N
    · rw [padAt_of_lt g hN, hg]
      exact ite_eq_right hi
    · exact padAt_of_le g (by omega)
  have h1 : hookProd w a b = rangeProd g 0 N := by
    rw [hookProd, prod_map_filter_eq_ite, ← List.ofFn_eq_map, ← orderedProd_eq_prod_ofFn,
      orderedProd]
    simp only [decide_eq_true_eq, hg]
  have h2 : rangeProd g 0 N = rangeProd g 0 (N + b + 1) := by
    rw [← rangeProd_split g (Nat.zero_le N) (by omega : N ≤ N + b + 1),
      rangeProd_eq_one_of_forall g (fun i hi _ => padAt_of_le g hi), mul_one]
  rw [h1, h2, winProd]
  by_cases hab : a ≤ b + 1
  · rw [← rangeProd_split g (Nat.zero_le a) (by omega : a ≤ N + b + 1),
      ← rangeProd_split g hab (by omega : b + 1 ≤ N + b + 1),
      rangeProd_eq_one_of_forall g (lo := 0) (hi := a) (fun i _ hi => hout i (by omega)),
      rangeProd_eq_one_of_forall g (lo := b + 1) (hi := N + b + 1)
        (fun i hi _ => hout i (by omega)), one_mul, mul_one]
    refine rangeProd_congr fun i hai hib => ?_
    by_cases hN : i < N
    · rw [padAt_of_lt _ hN, padAt_of_lt _ hN, hg]
      exact ite_eq_left ⟨hai, show i ≤ b by omega⟩
    · rw [padAt_of_le _ (by omega), padAt_of_le _ (by omega)]
  · rw [rangeProd_eq_one_of_le (fun i => Diagram.hookLetter (k + 2) (w i)) (lo := a)
        (hi := b + 1) (by omega),
      rangeProd_eq_one_of_forall g (lo := 0) (hi := N + b + 1) (fun i _ _ => hout i (by omega))]

/-- An empty closed interval has product `1`. -/
private theorem hookProd_eq_one (w : Fin N → Option (Fin (k + 1))) {a b : ℕ} (h : b < a) :
    hookProd w a b = 1 := by
  rw [hookProd_eq_winProd, winProd, rangeProd_eq_one_of_le _ (by omega)]

/-- **Events are rank-minimal windows.**  When `p_t = k - 2t` is a possible rank, the level-`t`
events are exactly the closed intervals `[a, b]` whose window `[a, b + 1)` is rank-minimal for
the threshold `k - 2t`. -/
theorem mem_jonesEvents_iff_rankMinimal (w : Fin N → Option (Fin (k + 1))) {t : ℕ}
    (ht : 2 * t + k % 2 ≤ k) (a b : ℕ) :
    (⟨a, b⟩ : Hull) ∈ jonesEvents w t ↔
      RankFinder.RankMinimal (k - 2 * t) (Diagram.hookLetter (k + 2)) w a (b + 1) := by
  have := levelFact ht
  rw [mem_jonesEvents_iff]
  constructor
  · rintro ⟨hR, hmin⟩
    have hab : a ≤ b := by
      by_contra hba
      rw [hookProd_eq_one w (by omega), Diagram.rank_one] at hR
      omega
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [← hookProd_eq_winProd]
      omega
    · rw [← hookProd_eq_winProd]
      by_contra hle
      have := (hmin (a + 1) b (by omega) le_rfl (by omega)).1
      omega
    · rw [Nat.add_sub_cancel]
      rcases b with _ | b
      · obtain rfl : a = 0 := by omega
        rw [winProd, rangeProd_self, Diagram.rank_one]
        omega
      · rw [← hookProd_eq_winProd]
        by_contra hle
        have := (hmin a b le_rfl (by omega) (by omega)).2
        omega
  · intro hm
    have hab := hm.1
    have hR := hm.2.1
    rw [← hookProd_eq_winProd] at hR
    refine ⟨by omega, fun a' b' ha hb hr => ?_⟩
    have hab' : a' ≤ b' := by
      by_contra hba
      rw [hookProd_eq_one w (by omega), Diagram.rank_one] at hr
      omega
    by_contra hne
    have := RankFinder.RankMinimal.proper_rank_gt _ hm ha (by omega : a' ≤ b' + 1)
      (by omega : b' + 1 ≤ b + 1) (by omega)
    rw [← hookProd_eq_winProd] at this
    omega

/-- **The recursion step of `lem:records`.**  Inside a level-`(t+1)` event `[a, b]`, the
canonical first and last rank-minimal windows of `[a, b + 1)` for the threshold `k - 2t` of
level `t` are its two defining level-`t` events `e` (starting at `a`) and `f` (ending at `b`),
and the event's record is the bridge of their records. -/
theorem firstSpec_lastSpec_of_mem_jonesEvents_succ (w : Fin N → Option (Fin (k + 1))) {t : ℕ}
    (ht : 2 * t + k % 2 ≤ k) {a b : ℕ} (hh : (⟨a, b⟩ : Hull) ∈ jonesEvents w (t + 1))
    (hhi : b + 1 ≤ N) :
    haveI := levelFact ht
    ∃ e f : Hull, Consecutive (jonesEvents w t) e f ∧ e.start = a ∧ f.finish = b ∧
      (QuotientSearch.firstSpec
          (letter := Diagram.rankProjection (n := k + 2) (k - 2 * t) ∘ Diagram.hookLetter (k + 2))
          ⟨a, b + 1⟩ hhi w).map (fun p => (p.1.val, p.2.val)) = some (e.start, e.finish + 1) ∧
      (QuotientSearch.lastSpec
          (letter := Diagram.rankProjection (n := k + 2) (k - 2 * t) ∘ Diagram.hookLetter (k + 2))
          ⟨a, b + 1⟩ hhi w).map (fun p => (p.1.val, p.2.val)) = some (f.start, f.finish + 1) ∧
      ∃ ρ σ, jonesRecord w t e = some ρ ∧ jonesRecord w t f = some σ ∧
        jonesRecord w (t + 1) ⟨a, b⟩ = recordBridge ρ σ := by
  have := levelFact ht
  obtain ⟨e, f, hef, hpair, ρ, σ, hρ, hσ, hrec⟩ := jonesRecord_succ w hh
  have hea : e.start = a := (congrArg Hull.start hpair).symm
  have hfb : f.finish = b := (congrArg Hull.finish hpair).symm
  have hS := jonesEvents_strictlyOrdered w t
  have hfin : e.finish < f.finish := hS.2 e hef.1 f hef.2.1 hef.2.2.1
  have hst : e.start < f.start := hef.2.2.1
  have hev : e.start ≤ e.finish := eventLevel_valid (itemsOrdered_hookItems w) t e hef.1
  have hfv : f.start ≤ f.finish := eventLevel_valid (itemsOrdered_hookItems w) t f hef.2.1
  have hme := (mem_jonesEvents_iff_rankMinimal w ht e.start e.finish).mp hef.1
  have hmf := (mem_jonesEvents_iff_rankMinimal w ht f.start f.finish).mp hef.2.1
  refine ⟨e, f, hef, hea, hfb, ?_, ?_, ρ, σ, hρ, hσ, hrec⟩
  · have hfirst : QuotientSearch.First
        (Diagram.rankProjection (n := k + 2) (k - 2 * t) ∘ Diagram.hookLetter (k + 2)) w
        ⟨a, b + 1⟩ e.start (e.finish + 1) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · change a ≤ e.start
        omega
      · omega
      · change e.finish + 1 ≤ b + 1
        omega
      · exact (RankFinder.product_zero_iff _ w _ _).mpr hme.2.1
      · rintro s (hs : a ≤ s) hs' hz
        rw [RankFinder.product_zero_iff] at hz
        change (winProd (Diagram.hookLetter (k + 2)) w a s).rank ≤ _ at hz
        rw [← hea] at hz
        exact absurd hz (not_le.mpr (RankFinder.RankMinimal.proper_rank_gt _ hme le_rfl
          (by omega) (by omega) (Or.inr (by omega))))
      · intro s hs hs' hz
        rw [RankFinder.product_zero_iff] at hz
        exact absurd hz (not_le.mpr (RankFinder.RankMinimal.proper_rank_gt _ hme hs.le
          hs' le_rfl (Or.inl hs)))
    rw [QuotientSearch.firstSpec_of_first _ hhi w (⟨e.start, by omega⟩, ⟨e.finish + 1, by omega⟩)
      hfirst]
    rfl
  · have hlast : QuotientSearch.Last
        (Diagram.rankProjection (n := k + 2) (k - 2 * t) ∘ Diagram.hookLetter (k + 2)) w
        ⟨a, b + 1⟩ f.start (f.finish + 1) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · change a ≤ f.start
        omega
      · omega
      · change f.finish + 1 ≤ b + 1
        omega
      · exact (RankFinder.product_zero_iff _ w _ _).mpr hmf.2.1
      · intro s hs hs' hz
        rw [RankFinder.product_zero_iff] at hz
        exact absurd hz (not_le.mpr (RankFinder.RankMinimal.proper_rank_gt _ hmf le_rfl
          hs (by omega) (Or.inr hs')))
      · rintro s hs (hs' : s ≤ b + 1) hz
        rw [RankFinder.product_zero_iff] at hz
        change (winProd (Diagram.hookLetter (k + 2)) w s (b + 1)).rank ≤ _ at hz
        rw [← hfb] at hz
        exact absurd hz (not_le.mpr (RankFinder.RankMinimal.proper_rank_gt _ hmf hs.le
          (by omega) le_rfl (Or.inl hs)))
    rw [QuotientSearch.lastSpec_of_last _ hhi w (⟨f.start, by omega⟩, ⟨f.finish + 1, by omega⟩)
      hlast]
    rfl

end MonoidProduct.Jones
