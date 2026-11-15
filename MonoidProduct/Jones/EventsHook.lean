/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.Events
import MonoidProduct.Jones.HookGeneration

/-!
# Events of a hook–identity word

A word `w : Fin N → Option (Fin (k + 1))` over the hook–identity alphabet of `J_{k+2}`
(`Diagram.hookLetter`) is placed on the singleton hulls `⟨i, i⟩` (`hookItems`).  Its interval
products are `hookProd w a b = w_a ⋯ w_b`, and its level-`t` events are
`jonesEvents w t := eventLevel k (hookItems w) t`.

* `wordProd_hookItems`: the placed product over `⟨a, b⟩` is `hookProd w a b`.
* `jonesEvents_eq_level`: the events are the consecutive-bridge hierarchy of
  `EventHierarchy.level` on the active positions, with the rank bridge at each level.
* `mem_jonesEvents_iff`: **`lem:events`** for hook–identity words: the level-`t` events are
  exactly the inclusion-minimal intervals `[a, b]` with `rank (w_a ⋯ w_b) ≤ p_t`, and each has
  rank exactly `p_t` (`rank_hookProd_of_mem_jonesEvents`).
* `jonesEvents_coverage_le`: at most `t + 1` level-`t` events cover a physical coordinate;
  `jonesEvents_restrict`: rebuilding from the active positions of a closed interval keeps exactly
  the events contained in it (from the generic hierarchy).
-/

namespace MonoidProduct.Jones

open EventHierarchy

variable {k N : ℕ}

/-- The hook–identity word placed on singleton hulls. -/
def hookItems (w : Fin N → Option (Fin (k + 1))) : List (Item k) :=
  (List.finRange N).map fun i : Fin N => ⟨⟨i.val, i.val⟩, (w i).map fun a => (a, a)⟩

/-- The interval product `w_a ⋯ w_b`. -/
noncomputable def hookProd (w : Fin N → Option (Fin (k + 1))) (a b : ℕ) : Diagram (k + 2) :=
  (((List.finRange N).filter fun i => decide (a ≤ i.val ∧ i.val ≤ b)).map
    fun i => Diagram.hookLetter (k + 2) (w i)).prod

/-- The active (non-identity) positions. -/
def activePositions (w : Fin N → Option (Fin (k + 1))) : Finset ℕ :=
  ((Finset.univ.filter fun i : Fin N => (w i).isSome).image Fin.val)

/-- The events of a hook–identity word. -/
def jonesEvents (w : Fin N → Option (Fin (k + 1))) (t : ℕ) : Finset Hull :=
  eventLevel k (hookItems w) t

/-- The rank bridge of level `t`. -/
noncomputable def rankBridge (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (e f : Hull) : Prop :=
  (hookProd w e.start f.finish).rank + 2 * (t + 2) ≤ k + 2

theorem itemsOrdered_hookItems (w : Fin N → Option (Fin (k + 1))) :
    ItemsOrdered (hookItems w) := by
  refine ⟨?_, ?_⟩
  · rw [hookItems, List.pairwise_map]
    exact (List.pairwise_lt_finRange N).imp fun hij => ⟨hij, hij⟩
  · intro e he
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
    exact le_rfl

/-- The diagram of a placed hook–identity letter is its hook letter. -/
private theorem diagram_hookItem (w : Fin N → Option (Fin (k + 1))) (i : Fin N) :
    Item.diagram (⟨⟨i.val, i.val⟩, (w i).map fun a => (a, a)⟩ : Item k) =
      Diagram.hookLetter (k + 2) (w i) := by
  cases w i with
  | none => rfl
  | some a => exact Diagram.oneCup_self_eq_hook a

theorem wordProd_hookItems (w : Fin N → Option (Fin (k + 1))) (a b : ℕ) :
    wordProd (hookItems w) ⟨a, b⟩ = hookProd w a b := by
  unfold wordProd hookItems hookProd
  rw [List.filter_map, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  exact diagram_hookItem w i

/-- The events are the consecutive-bridge hierarchy with the rank bridge. -/
theorem jonesEvents_eq_level (w : Fin N → Option (Fin (k + 1))) (t : ℕ) :
    jonesEvents w t = EventHierarchy.level (activePositions w) (rankBridge w) t := by
  induction t with
  | zero =>
    ext h
    simp [jonesEvents, eventLevel, level, activeHulls, actives, hookItems, points,
      activePositions, pointHull]
  | succ t ih =>
    rw [jonesEvents, eventLevel_succ_eq_next (itemsOrdered_hookItems w), ← jonesEvents, ih]
    change _ = next _ (rankBridge w t)
    congr 1
    funext e f
    simp only [RankAtMost, pairHull, wordProd_hookItems, rankBridge]

/-- The level-`t` rank test of a placed hook–identity word, as an interval product. -/
private theorem rankAtMost_hookItems (w : Fin N → Option (Fin (k + 1))) (t : ℕ) (J : Hull) :
    RankAtMost (hookItems w) t J ↔ (hookProd w J.start J.finish).rank + 2 * (t + 1) ≤ k + 2 := by
  rw [RankAtMost, ← wordProd_hookItems]

/-- **`lem:events` for hook–identity words.** -/
theorem mem_jonesEvents_iff (w : Fin N → Option (Fin (k + 1))) (t a b : ℕ) :
    (⟨a, b⟩ : Hull) ∈ jonesEvents w t ↔
      (hookProd w a b).rank + 2 * (t + 1) ≤ k + 2 ∧
        ∀ a' b', a ≤ a' → b' ≤ b → (hookProd w a' b').rank + 2 * (t + 1) ≤ k + 2 →
          a' = a ∧ b' = b := by
  rw [jonesEvents, mem_eventLevel_iff_minimal (itemsOrdered_hookItems w), IsMinimalInterval,
    rankAtMost_hookItems]
  refine and_congr_right fun _ => ⟨fun h a' b' ha hb hr => ?_, fun h J hJ hr => ?_⟩
  · have := h ⟨a', b'⟩ ⟨ha, hb⟩ ((rankAtMost_hookItems w t _).mpr hr)
    simpa using this
  · obtain ⟨h1, h2⟩ := h J.start J.finish hJ.1 hJ.2 ((rankAtMost_hookItems w t J).mp hr)
    exact Hull.ext h1 h2

theorem rank_hookProd_of_mem_jonesEvents (w : Fin N → Option (Fin (k + 1))) {t a b : ℕ}
    (h : (⟨a, b⟩ : Hull) ∈ jonesEvents w t) : (hookProd w a b).rank + 2 * (t + 1) = k + 2 := by
  rw [← wordProd_hookItems]
  exact rank_wordProd_of_mem_eventLevel (itemsOrdered_hookItems w) h

theorem jonesEvents_strictlyOrdered (w : Fin N → Option (Fin (k + 1))) (t : ℕ) :
    StrictlyOrdered (jonesEvents w t) :=
  eventLevel_strictlyOrdered (itemsOrdered_hookItems w) t

/-- At most `t + 1` level-`t` events (with eligible starts) cover a coordinate. -/
theorem jonesEvents_coverage_le (w : Fin N → Option (Fin (k + 1))) (E : Finset ℕ) (t z : ℕ) :
    coverage (jonesEvents w t) E z ≤ t + 1 := by
  rw [jonesEvents_eq_level]
  exact level_coverage_le _ E _ t z

/-- Restriction locality: the hierarchy rebuilt from the active positions in `[a, b]`, with the
same bridges, consists exactly of the events contained in `[a, b]`. -/
theorem jonesEvents_restrict (w : Fin N → Option (Fin (k + 1))) (t a b : ℕ) :
    EventHierarchy.level ((activePositions w).filter fun i => a ≤ i ∧ i ≤ b) (rankBridge w) t =
      restrict (jonesEvents w t) a b := by
  rw [jonesEvents_eq_level]
  exact level_restrict _ _ t a b

end MonoidProduct.Jones
