/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.Events

/-!
# Derivative records of events

Source: `jones.tex`, the definition of the event hierarchy before `lem:events` and
`lem:records`.  A level-`t` event of an ordered list `L` of placed letters of `J_{k+2}` carries a
**derivative record**: the one-cup letter of `J_{k+2-2t}` placed on its hull in the `t`-th cup
derivative of `L`.  Level-zero records are the letters themselves; the record of a level-`(t+1)`
event is the bridge (`lem:derivative`) of the records of its two defining level-`t` events.
Records of every level are written with cup positions in the fixed type `Fin (k + 1)`.

* `recordBridge`: the bridge rule on cup positions: from the lower cup `b` of the first record and
  the upper cup `c` of the second, `D_{c', b'}` with `c' = c` or `c - 2` and `b' = b` or `b - 2`
  when `|b - c| ≥ 2`, and `none` (the identity) otherwise.
* `eventRecord k L t h`: the record of the hull `h` at level `t`.
* `eventRecord_isSome_iff`: a hull has a level-`t` record exactly when it is a level-`t` event.
* `eventRecord_bound`: a level-`t` record has cup positions at most `k - 2t`, so it is a one-cup
  diagram of `J_{k+2-2t}`.
* `eventRecord_succ`: **record recursion**: a level-`(t+1)` event is the pair hull of two
  consecutive level-`t` events, and its record is the bridge of their records.
* `inside_pairHull_iff`: the pair hull of consecutive members of a strictly ordered family contains
  exactly those two members; so a level-`(t+1)` event contains exactly two level-`t` events.
* `consecutive_iff_no_inside`: two members are consecutive exactly when no member lies inside
  `[e.start + 1, f.finish - 1]` (the exclusion test of `lem:records`).
-/

namespace MonoidProduct.Jones

open EventHierarchy

/-- **The bridge rule** of `lem:derivative` on cup positions: from the lower cup `b = ρ.2` of the
first record and the upper cup `c = σ.1` of the second, the record `D_{c', b'}` when
`|b - c| ≥ 2` (`c' = c` if `c < b`, else `c - 2`; `b' = b` if `b < c`, else `b - 2`), and `none`
(the identity) when `|b - c| ≤ 1`. -/
def recordBridge {m : ℕ} (ρ σ : Fin (m + 1) × Fin (m + 1)) :
    Option (Fin (m + 1) × Fin (m + 1)) :=
  if ρ.2.val + 2 ≤ σ.1.val ∨ σ.1.val + 2 ≤ ρ.2.val then
    some (⟨if σ.1.val < ρ.2.val then σ.1.val else σ.1.val - 2, by
        have := σ.1.isLt; split <;> omega⟩,
      ⟨if ρ.2.val < σ.1.val then ρ.2.val else ρ.2.val - 2, by
        have := ρ.2.isLt; split <;> omega⟩)
  else none

/-- Cup positions of a narrower strip, embedded in a wider one. -/
def castPair {m m' : ℕ} (h : m ≤ m') (ρ : Fin (m + 1) × Fin (m + 1)) :
    Fin (m' + 1) × Fin (m' + 1) :=
  (Fin.castLE (by omega) ρ.1, Fin.castLE (by omega) ρ.2)

/-- The letter of the first non-identity item of `L` placed on the hull `h`. -/
def activeRecord {k : ℕ} (L : List (Item k)) (h : Hull) : Option (Fin (k + 1) × Fin (k + 1)) :=
  ((actives L).find? fun e => e.hull = h).bind Item.letter

/-- **The derivative record of a level-`t` hull**: the letter on `h` in the `t`-th cup derivative,
a one-cup diagram of `J_{k+2-2t}` with cup positions written in `Fin (k + 1)`. -/
def eventRecord : (k : ℕ) → List (Item k) → ℕ → Hull → Option (Fin (k + 1) × Fin (k + 1))
  | _, L, 0, h => activeRecord L h
  | k + 2, L, t + 1, h => (eventRecord k (deriv L) t h).map (castPair (by omega))
  | _, _, _ + 1, _ => none

/-- Above level zero, a strip with fewer than two cups has no records. -/
private theorem eventRecord_succ_eq_none {k : ℕ} (hk : k < 2) (L : List (Item k)) (t : ℕ)
    (h : Hull) : eventRecord k L (t + 1) h = none := by
  rcases k with _ | _ | k
  · rfl
  · rfl
  · omega

/-- Above level zero, a strip with fewer than two cups has no events. -/
private theorem eventLevel_succ_eq_empty {k : ℕ} (hk : k < 2) (L : List (Item k)) (t : ℕ) :
    eventLevel k L (t + 1) = ∅ := by
  rcases k with _ | _ | k
  · rfl
  · rfl
  · omega

/-- Membership in the non-identity hulls. -/
private theorem mem_activeHulls_iff {k : ℕ} {L : List (Item k)} {h : Hull} :
    h ∈ activeHulls L ↔ ∃ x ∈ actives L, x.hull = h := by
  simp [activeHulls]

/-- Non-identity items of an ordered list are determined by their hulls. -/
private theorem eq_of_hull_eq {k : ℕ} {L : List (Item k)} (hL : ItemsOrdered L) {x y : Item k}
    (hx : x ∈ actives L) (hy : y ∈ actives L) (hxy : x.hull = y.hull) : x = y := by
  have hA : (actives L).Pairwise fun e f => e.hull.start < f.hull.start :=
    (hL.1.sublist List.filter_sublist).imp And.left
  refine List.Pairwise.forall_of_forall_of_flip (R := fun a b : Item k => a.hull = b.hull → a = b)
    (fun _ _ _ => rfl) (hA.imp fun h he => ?_) (hA.imp fun h he => ?_) hx hy hxy
  · rw [he] at h
    exact absurd h (lt_irrefl _)
  · rw [he] at h
    exact absurd h (lt_irrefl _)

/-- The record of the hull of a non-identity item of an ordered list is its letter. -/
private theorem activeRecord_hull {k : ℕ} {L : List (Item k)} (hL : ItemsOrdered L) {x : Item k}
    (hx : x ∈ actives L) : activeRecord L x.hull = x.letter := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome.2 ⟨x, hx, decide_eq_true rfl⟩ :
      ((actives L).find? fun e => decide (e.hull = x.hull)).isSome)
  have hyx : decide (y.hull = x.hull) = true :=
    List.find?_some (p := fun e : Item k => decide (e.hull = x.hull)) hy
  rw [activeRecord, hy, Option.bind_some,
    eq_of_hull_eq hL (List.mem_of_find?_eq_some hy) hx (of_decide_eq_true hyx)]

/-- A hull has a level-zero record exactly when it carries a non-identity item. -/
private theorem activeRecord_isSome_iff {k : ℕ} (L : List (Item k)) (h : Hull) :
    (activeRecord L h).isSome ↔ h ∈ activeHulls L := by
  rw [mem_activeHulls_iff]
  constructor
  · intro hs
    obtain ⟨y, hy⟩ : ∃ y, (actives L).find? (fun e => decide (e.hull = h)) = some y := by
      cases hf : (actives L).find? (fun e => decide (e.hull = h)) with
      | none => simp [activeRecord, hf] at hs
      | some y => exact ⟨y, rfl⟩
    have hyh : decide (y.hull = h) = true :=
      List.find?_some (p := fun e : Item k => decide (e.hull = h)) hy
    exact ⟨y, List.mem_of_find?_eq_some hy, of_decide_eq_true hyh⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1
      (List.find?_isSome.2 ⟨x, hx, decide_eq_true rfl⟩ :
        ((actives L).find? fun e => decide (e.hull = x.hull)).isSome)
    rw [activeRecord, hy, Option.bind_some]
    exact (List.mem_filter.1 (List.mem_of_find?_eq_some hy)).2

/-- The bridge rule commutes with embedding cup positions into a wider strip. -/
private theorem map_castPair_recordBridge {m m' : ℕ} (hm : m ≤ m')
    (ρ σ : Fin (m + 1) × Fin (m + 1)) :
    (recordBridge ρ σ).map (castPair hm) = recordBridge (castPair hm ρ) (castPair hm σ) := by
  have h₁ : (castPair hm ρ).2.val = ρ.2.val := rfl
  have h₂ : (castPair hm σ).1.val = σ.1.val := rfl
  by_cases hs : ρ.2.val + 2 ≤ σ.1.val ∨ σ.1.val + 2 ≤ ρ.2.val
  · simp only [recordBridge, h₁, h₂, hs, ↓reduceIte, Option.map_some]
    rfl
  · simp only [recordBridge, h₁, h₂, hs, ↓reduceIte, Option.map_none]

/-- The derivative letter of two non-identity items, embedded in the wider strip, is the bridge
rule applied to their letters. -/
private theorem map_castPair_bridgeLetter {k : ℕ} {x y : Item (k + 2)}
    {a b : Fin (k + 3) × Fin (k + 3)} (ha : x.letter = some a) (hb : y.letter = some b)
    (hk : k ≤ k + 2) : (bridgeLetter x y).map (castPair hk) = recordBridge a b := by
  obtain ⟨_, x⟩ := x
  obtain ⟨_, y⟩ := y
  simp only at ha hb
  subst ha hb
  by_cases hs : a.2.val + 2 ≤ b.1.val ∨ b.1.val + 2 ≤ a.2.val
  · simp only [bridgeLetter, recordBridge, hs, ↓reduceDIte, ↓reduceIte, Option.map_some]
    rfl
  · simp only [bridgeLetter, recordBridge, hs, ↓reduceDIte, ↓reduceIte, Option.map_none]

/-- In a strictly ordered family, members with the same end are equal. -/
private theorem eq_of_finish_eq {S : Finset Hull} (hS : StrictlyOrdered S) {a b : Hull}
    (ha : a ∈ S) (hb : b ∈ S) (h : a.finish = b.finish) : a = b := by
  rcases lt_trichotomy a.start b.start with hlt | heq | hlt
  · exact absurd h (hS.2 a ha b hb hlt).ne
  · exact hS.1 a ha b hb heq
  · exact absurd h (hS.2 b hb a ha hlt).ne'
/-- A hull has a level-`t` record exactly when it is a level-`t` event. -/
theorem eventRecord_isSome_iff {k : ℕ} {L : List (Item k)} (hL : ItemsOrdered L) (t : ℕ)
    (h : Hull) : (eventRecord k L t h).isSome ↔ h ∈ eventLevel k L t := by
  induction t generalizing k L with
  | zero =>
    rw [eventRecord, eventLevel]
    exact activeRecord_isSome_iff L h
  | succ t ih =>
    rcases k with _ | _ | k
    · simp [eventRecord_succ_eq_none, eventLevel_succ_eq_empty]
    · simp [eventRecord_succ_eq_none, eventLevel_succ_eq_empty]
    · change ((eventRecord k (deriv L) t h).map _).isSome ↔ h ∈ eventLevel k (deriv L) t
      rw [Option.isSome_map]
      exact ih hL.deriv

/-- A level-`t` record has cup positions at most `k - 2t`: it is a one-cup diagram of
`J_{k+2-2t}`. -/
theorem eventRecord_bound {k : ℕ} (L : List (Item k)) (t : ℕ) (h : Hull)
    {ρ : Fin (k + 1) × Fin (k + 1)} (hρ : eventRecord k L t h = some ρ) :
    ρ.1.val + 2 * t ≤ k ∧ ρ.2.val + 2 * t ≤ k := by
  induction t generalizing k L ρ with
  | zero => exact ⟨by have := ρ.1.isLt; omega, by have := ρ.2.isLt; omega⟩
  | succ t ih =>
    rcases k with _ | _ | k
    · simp [eventRecord_succ_eq_none] at hρ
    · simp [eventRecord_succ_eq_none] at hρ
    · obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hρ
      have := ih (deriv L) hσ
      simp only [castPair, Fin.val_castLE]
      omega

/-- **Record recursion**: a level-`(t+1)` event is the pair hull of two consecutive level-`t`
events, and its record is the bridge of their records. -/
theorem eventRecord_succ {k : ℕ} {L : List (Item k)} (hL : ItemsOrdered L) {t : ℕ} {h : Hull}
    (hh : h ∈ eventLevel k L (t + 1)) :
    ∃ e f, Consecutive (eventLevel k L t) e f ∧ h = pairHull e f ∧
      ∃ ρ σ, eventRecord k L t e = some ρ ∧ eventRecord k L t f = some σ ∧
        eventRecord k L (t + 1) h = recordBridge ρ σ := by
  induction t generalizing k L h with
  | zero =>
    rcases k with _ | _ | k
    · simp [eventLevel_succ_eq_empty] at hh
    · simp [eventLevel_succ_eq_empty] at hh
    · change h ∈ eventLevel k (deriv L) 0 at hh
      rw [eventLevel] at hh
      obtain ⟨g, hg, rfl⟩ := mem_activeHulls_iff.1 hh
      have hgd : g ∈ deriv L := (List.mem_filter.1 hg).1
      obtain ⟨e, f, hef, hgef⟩ := exists_consecutive_of_mem_deriv hL hgd
      obtain ⟨⟨x, y⟩, hp, rfl⟩ := List.mem_map.1 hgd
      have hx : x ∈ actives L := (List.of_mem_zip hp).1
      have hy : y ∈ actives L := List.mem_of_mem_tail (List.of_mem_zip hp).2
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (List.mem_filter.1 hx).2
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (List.mem_filter.1 hy).2
      have hS := eventLevel_strictlyOrdered hL 0
      rw [eventLevel] at hS
      have hmem : ∀ z ∈ actives L, z.hull ∈ activeHulls L := fun z hz =>
        mem_activeHulls_iff.2 ⟨z, hz, rfl⟩
      simp only [pairHull, Hull.mk.injEq] at hgef
      obtain rfl : e = x.hull := hS.1 e hef.1 x.hull (hmem x hx) hgef.1.symm
      obtain rfl : f = y.hull := eq_of_finish_eq hS hef.2.1 (hmem y hy) hgef.2.symm
      refine ⟨_, _, ?_, rfl, a, b, ?_, ?_, ?_⟩
      · rw [eventLevel]
        exact hef
      · rw [eventRecord, activeRecord_hull hL hx, ha]
      · rw [eventRecord, activeRecord_hull hL hy, hb]
      · change (eventRecord k (deriv L) 0 _).map _ = _
        rw [eventRecord, activeRecord_hull hL.deriv hg]
        exact map_castPair_bridgeLetter ha hb _
  | succ t ih =>
    rcases k with _ | _ | k
    · simp [eventLevel_succ_eq_empty] at hh
    · simp [eventLevel_succ_eq_empty] at hh
    · obtain ⟨e, f, hef, rfl, ρ, σ, hρ, hσ, hb⟩ := ih hL.deriv hh
      refine ⟨e, f, hef, rfl, castPair (by omega) ρ, castPair (by omega) σ, ?_, ?_, ?_⟩
      · change (eventRecord k (deriv L) t e).map _ = _
        rw [hρ, Option.map_some]
      · change (eventRecord k (deriv L) t f).map _ = _
        rw [hσ, Option.map_some]
      · change (eventRecord k (deriv L) (t + 1) (pairHull e f)).map _ = _
        rw [hb, map_castPair_recordBridge]

/-- The pair hull of two consecutive members of a strictly ordered family contains exactly those
two members. -/
theorem inside_pairHull_iff {S : Finset Hull} (hS : StrictlyOrdered S) {e f : Hull}
    (hef : Consecutive S e f) {g : Hull} (hg : g ∈ S) :
    Inside g (pairHull e f) ↔ g = e ∨ g = f := by
  obtain ⟨he, hf, hlt, hnext⟩ := hef
  constructor
  · rintro ⟨h₁, h₂⟩
    change e.start ≤ g.start at h₁
    change g.finish ≤ f.finish at h₂
    rcases h₁.lt_or_eq with h₁ | h₁
    · rcases (hnext g hg h₁).lt_or_eq with h₃ | h₃
      · exact absurd h₂ (not_le.2 (hS.2 f hf g hg h₃))
      · exact Or.inr (hS.1 g hg f hf h₃.symm)
    · exact Or.inl (hS.1 g hg e he h₁.symm)
  · rintro (rfl | rfl)
    · exact ⟨le_rfl, (hS.2 g he f hf hlt).le⟩
    · exact ⟨hlt.le, le_rfl⟩

/-- **The exclusion test**: two members `e, f` of a strictly ordered family of valid hulls are
consecutive exactly when `e` starts before `f` and no member lies inside
`[e.start + 1, f.finish - 1]`. -/
theorem consecutive_iff_no_inside {S : Finset Hull} (hS : StrictlyOrdered S)
    (hvalid : ∀ g ∈ S, g.start ≤ g.finish) {e f : Hull} (he : e ∈ S) (hf : f ∈ S) :
    Consecutive S e f ↔
      e.start < f.start ∧ ∀ g ∈ S, ¬ Inside g ⟨e.start + 1, f.finish - 1⟩ := by
  constructor
  · rintro ⟨-, -, hlt, hnext⟩
    refine ⟨hlt, fun g hg ⟨h₁, h₂⟩ => ?_⟩
    change e.start + 1 ≤ g.start at h₁
    change g.finish ≤ f.finish - 1 at h₂
    have h₃ := finish_le_of_start_le hS hf hg (hnext g hg (by omega))
    have h₄ := hvalid f hf
    omega
  · rintro ⟨hlt, hno⟩
    refine ⟨he, hf, hlt, fun g hg hg' => ?_⟩
    by_contra hgf
    have h₁ := hS.2 g hg f hf (not_le.1 hgf)
    exact hno g hg ⟨by change e.start + 1 ≤ g.start; omega,
      by change g.finish ≤ f.finish - 1; omega⟩

end MonoidProduct.Jones
