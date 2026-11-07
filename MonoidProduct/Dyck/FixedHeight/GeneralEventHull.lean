import MonoidProduct.Dyck.FixedHeight.GeneralEventLift

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option allowUnsafeReducibility true

namespace MonoidProduct.FixedHeight
attribute [local reducible] upT downT DyckTriple.compT

set_option maxHeartbeats 2000000 in
/-- An endpoint-minimal signed zero factor lifts to the extreme singleton map. -/
theorem general_minimalZero_factor (q : ℕ) (s : Bool) (p : DyckNF (q + 1))
    (hz : dyckLetter (q + 1) s * p * dyckLetter (q + 1) s = DyckNF.zero)
    (hl : dyckLetter (q + 1) s * p ≠ DyckNF.zero)
    (hr : p * dyckLetter (q + 1) s ≠ DyckNF.zero) :
    dyckLetter (q + 2) s * generalLift p * dyckLetter (q + 2) s =
      singleton (generalHullInput (q+1) s) (generalHullOutput (q+1) s) := by
  cases p with
  | zero => simp at hl
  | live t =>
    have ht := t.budget
    have hlo := t.lower
    have hhi := t.upper
    cases s <;>
      simp only [dyckLetter, show 1 ≤ q + 1 by omega, dite_true,
        DyckNF.live_mul_live, DyckTriple.comp] at hz hl hr <;>
      split_ifs at hz hl hr <;>
      try { simp_all only [DyckNF.live_mul_live, DyckTriple.comp, reduceCtorEq, not_false_eq_true] } <;>
      simp_all [upT, downT, DyckTriple.compT] <;>
      unfold DyckTriple.comp at hz <;>
      split_ifs at hz <;> simp_all only [reduceCtorEq]
    · have ha : t.a = 0 := by simp_all [upT, downT]; omega
      have hb : t.b = q := by simp_all [upT, downT]; omega
      have he : t.e = q := by simp_all [upT, downT]; omega
      simp [dyckLetter, generalLift, singleton, generalHullInput, generalHullOutput,
        DyckNF.live_mul_live, DyckTriple.comp, DyckTriple.compT, upT, downT, ha, hb, he]
      split_ifs with h
      · apply congrArg DyckNF.live
        apply DyckTriple.ext <;> dsimp <;> omega
      · omega
    · have ha : t.a = q := by simp_all [upT, downT]; omega
      have hb : t.b = 0 := by simp_all [upT, downT]; omega
      have he : t.e = -(q : ℤ) := by simp_all [upT, downT]; omega
      simp [dyckLetter, generalLift, singleton, generalHullInput, generalHullOutput,
        DyckNF.live_mul_live, DyckTriple.comp, DyckTriple.compT, upT, downT, ha, hb, he]
      split_ifs with h
      · apply congrArg DyckNF.live
        apply DyckTriple.ext <;> dsimp <;> omega
      · omega

/-- Every recursively defined level-q event acts as the signed extreme
rank-one map at height q+1, including level-zero active singletons. -/
theorem event_q_product_singleton {q : ℕ} {x : ℕ → LazyLetter} {e : SignedEvent}
    (he : IsEvent x q e) :
    physicalProduct (q + 1) x ⟨e.start, e.finish + 1⟩ =
      singleton (generalHullInput q e.sign) (generalHullOutput q e.sign) := by
  cases q with
  | zero =>
    have hs : e.finish = e.start := he.1
    rw [hs, physicalProduct_singleton, he.2]
    cases e.sign <;> decide +revert
  | succ q =>
    obtain ⟨hz, hl, hr⟩ := event_q_minimal_zero he
    have hs := (event_endpoint_signs he).1
    have ht := (event_endpoint_signs he).2
    have hij : e.start < e.finish := by
      obtain ⟨a,b,hab,_,rfl⟩ := he
      have := event_start_le_finish hab.2.1
      exact lt_of_lt_of_le hab.2.2.1 this
    have whole (k : ℕ) : physicalProduct k x ⟨e.start, e.finish + 1⟩ =
        lazyLetter k (x e.start) * physicalProduct k x ⟨e.start + 1, e.finish⟩ *
          lazyLetter k (x e.finish) := by
      rw [physicalProduct_cut k x ⟨e.start,e.finish+1⟩ (e.start+1)
        (by simp) (by dsimp; omega), physicalProduct_singleton,
        physicalProduct_cut k x ⟨e.start+1,e.finish+1⟩ e.finish
        (by dsimp; omega) (by simp), physicalProduct_singleton, mul_assoc]
    have left : physicalProduct (q+1) x ⟨e.start+1,e.finish+1⟩ =
        physicalProduct (q+1) x ⟨e.start+1,e.finish⟩ * lazyLetter (q+1) (x e.finish) := by
      rw [physicalProduct_cut (q+1) x ⟨e.start+1,e.finish+1⟩ e.finish
        (by dsimp; omega) (by simp), physicalProduct_singleton]
    have right : physicalProduct (q+1) x ⟨e.start,e.finish⟩ =
        lazyLetter (q+1) (x e.start) * physicalProduct (q+1) x ⟨e.start+1,e.finish⟩ := by
      rw [physicalProduct_cut (q+1) x ⟨e.start,e.finish⟩ (e.start+1)
        (by simp) (by dsimp; omega), physicalProduct_singleton]
    rw [whole, hs, ht] at hz
    rw [left, ht] at hl
    rw [right, hs] at hr
    have hp : physicalProduct (q+1) x ⟨e.start+1,e.finish⟩ ≠ DyckNF.zero := by
      intro hp
      simp [hp] at hl
    have lift := physicalProduct_succ_of_no_event (q+1) x ⟨e.start+1,e.finish⟩
      ((physicalProduct_q_ne_zero_iff_no_event _ _ _).mp hp)
    rw [whole, hs, ht, lift]
    exact general_minimalZero_factor q e.sign _ hz hr hl

end MonoidProduct.FixedHeight
