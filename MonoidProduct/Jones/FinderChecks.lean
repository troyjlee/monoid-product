/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.FinderGeometry
import MonoidProduct.Jones.SamplerTransferChecks

/-!
# Regression checks for the capped eligible finder

On the three hooks `h_0 h_2 h_4` of six strands (`k = 4`), on the host `[0, 2]` with every start
of `[0, 2)` eligible:

* the level-one sources are the overlapping events `[0, 1]` and `[1, 2]` (`sources_one`);
* at the cut `m = 1` the only crossing level-one event is `[1, 2]` (`crossing_one`), so the last
  eligible level-one event is found through the crossing list, not in a half: neither `[0, 1]`
  nor the right half `[2, 2]` contains it;
* the crossing list at level `0` is empty (`crossing_zero_three`);
* the level-two event `[0, 2]` is found at its start by one search (`eventAt_two`), while the
  level-one event at the start `2` does not exist (`eventAt_none`).
-/

namespace MonoidProduct.Jones.FinderChecks

open Continuation EligibleFinding SamplerTransferChecks

/-- The host `[0, 2]` with eligible starts `{0, 1}`. -/
def host : Node := ⟨0, 2, {0, 1}, {0, 1}, fun _ => 0⟩

/-- Its level-one sources. -/
theorem sources_one : host.sources threeHooks 1 = {⟨0, 1⟩, ⟨1, 2⟩} := by
  decide

/-- At the cut `1`, only `[1, 2]` crosses. -/
theorem crossing_one : crossingPairs threeHooks 1 host 1 = {(1, 2)} := by
  ext p
  simp only [crossingPairs, sourcePairs, Finset.mem_filter, Finset.mem_univ, true_and,
    sources_one, Finset.mem_insert, Finset.mem_singleton, Hull.ext_iff]
  constructor
  · rintro ⟨h, h1, h2⟩
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> ext <;> simp_all
  · rintro rfl
    simp

/-- No level-zero event crosses. -/
theorem crossing_zero_three : crossingPairs threeHooks 0 host 1 = ∅ :=
  crossing_zero threeHooks host 1

/-- The level-two event `[0, 2]` is the event at the start `0`. -/
theorem eventAt_two : eventAtPair threeHooks 2 0 2 0 = some (0, 2) := by
  rw [eventAtPair_eq_some_iff]
  refine ⟨rfl, ?_⟩
  decide

/-- There is no level-one event starting at `2` in `[0, 2]`. -/
theorem eventAt_none : eventAtPair threeHooks 1 0 2 2 = none := by
  rw [eventAtPair_eq_none_iff _ _ _ _ _ (by norm_num)]
  decide

end MonoidProduct.Jones.FinderChecks
