/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.EventsHook

/-!
# Regressions for the Jones event hierarchy

Concrete hook–identity words: distant hooks form a level-one event and adjacent hooks do not;
an identity letter between two active letters is skipped; three pairwise distant hooks on six
strands give a level-two event of rank zero.
-/

namespace MonoidProduct.Jones.EventsChecks

/-- `h_0 h_2` on four strands: one level-one event. -/
theorem events_distant : jonesEvents (k := 2) ![some 0, some 2] 1 = {⟨0, 1⟩} := by
  decide

/-- `h_0 h_1` on four strands: no level-one event (the bridge is the identity). -/
theorem events_adjacent : jonesEvents (k := 2) ![some 0, some 1] 1 = ∅ := by
  decide

/-- `h_0 · 1 · h_2`: the level-zero events skip the identity, and the level-one event spans it. -/
theorem events_gap_zero : jonesEvents (k := 2) ![some 0, none, some 2] 0 = {⟨0, 0⟩, ⟨2, 2⟩} := by
  decide

theorem events_gap_one : jonesEvents (k := 2) ![some 0, none, some 2] 1 = {⟨0, 2⟩} := by
  decide

/-- `h_0 h_2 h_4` on six strands: a level-two event. -/
theorem events_three : jonesEvents (k := 4) ![some 0, some 2, some 4] 2 = {⟨0, 2⟩} := by
  decide

/-- Hence `h_0 h_2 h_4` has rank zero. -/
theorem rank_three : (hookProd (k := 4) ![some 0, some 2, some 4] 0 2).rank = 0 := by
  have h := rank_hookProd_of_mem_jonesEvents _ (events_three ▸ Finset.mem_singleton_self _)
  omega

end MonoidProduct.Jones.EventsChecks
