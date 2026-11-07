import MonoidProduct.Dyck.M2.EligibleFinderSemantics

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 1000

/-! # Exact signed-reset correctness of the shrinking finder specification -/
namespace MonoidProduct.M2

/-- A genuine child reset lifts to a genuine parent-host reset without deleting any physical blockers. -/
theorem finder_child_pair_valid {n M : ℕ} (J : Window) (S : Finset ℕ)
    (hhi : J.hi ≤ n) (hJ : J.lo ≤ J.hi) (x : M2Word n) (p : EligibleLabel J.length)
    (hp : p.isPair = true)
    (hv : p.LocalValid (hostWindow J.length) (windowMask J S) M
      (physicalWindowWord (extendWord x) J)) :
    (p.map (windowEmb J hhi)).isPair = true ∧
      (p.map (windowEmb J hhi)).LocalValid (hostWindow n) S M x := by
  have hmap : (p.map (windowEmb J hhi)).isPair = true := by rwa [eligibleLabel_map_isPair]
  exact ⟨hmap, localPair_valid_host hhi hmap ((eligibleLabel_window_valid J hhi hJ S x p).mpr hv)⟩

/-- If a reset exists, the exact shrinking comparison function returns a correctly signed
eligible consecutive-active pair. The crossing step is explicit, not a decision-to-witness axiom. -/
theorem eligibleFinderSpec_valid (b M : ℕ) : ∀ (n : ℕ) (S : Finset ℕ)
    (hD : EligibleDensity b (hostWindow n) S) (x : M2Word n),
    0 < localResetCount x (hostWindow n) S →
    (eligibleFinderSpec b n S hD x).isPair = true ∧
      (eligibleFinderSpec b n S hD x).LocalValid (hostWindow n) S M x := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro S hD x hr
      by_cases hn : n ≤ b
      · rw [eligibleFinderSpec, dite_eq_left hn]
        exact finderBaseList_valid x S hr
      · let L := (hostWindow n).firstHalf
        let R := (hostWindow n).secondHalf
        have hLhi : L.hi ≤ n := (midpoint_host_bounds n).2.1
        have hRhi : R.hi ≤ n := (midpoint_host_bounds n).2.2.2
        have hL : L.lo ≤ L.hi := (midpoint_host_bounds n).1
        have hR : R.lo ≤ R.hi := (midpoint_host_bounds n).2.2.1
        have childL (hc : 0 < localResetCount x L S) :
            let p := eligibleFinderSpec b L.length (windowMask L S) (finder_left_density hD)
              (physicalWindowWord (extendWord x) L)
            (p.map (windowEmb L hLhi)).isPair = true ∧
              (p.map (windowEmb L hLhi)).LocalValid (hostWindow n) S M x := by
          have hh : 0 < localResetCount (physicalWindowWord (extendWord x) L)
              (hostWindow L.length) (windowMask L S) := by
            rw [(physicalWindowWord_host_geometry (extendWord x) L S hL).2.2.1]
            exact hc
          have hp := ih L.length (finder_children_smaller hD.1 hn).1 (windowMask L S)
            (finder_left_density hD) (physicalWindowWord (extendWord x) L) hh
          exact finder_child_pair_valid L S hLhi hL x _ hp.1 hp.2
        have childR (hc : 0 < localResetCount x R S) :
            let p := eligibleFinderSpec b R.length (windowMask R S) (finder_right_density hD)
              (physicalWindowWord (extendWord x) R)
            (p.map (windowEmb R hRhi)).isPair = true ∧
              (p.map (windowEmb R hRhi)).LocalValid (hostWindow n) S M x := by
          have hh : 0 < localResetCount (physicalWindowWord (extendWord x) R)
              (hostWindow R.length) (windowMask R S) := by
            rw [(physicalWindowWord_host_geometry (extendWord x) R S hR).2.2.1]
            exact hc
          have hp := ih R.length (finder_children_smaller hD.1 hn).2 (windowMask R S)
            (finder_right_density hD) (physicalWindowWord (extendWord x) R) hh
          exact finder_child_pair_valid R S hRhi hR x _ hp.1 hp.2
        rw [eligibleFinderSpec, dite_eq_right hn]
        dsimp only
        by_cases hl : eligiblePredicate L S x = true
        · rw [ite_eq_left hl]
          exact childL (eligiblePredicate_true.mp hl)
        · have hlf : eligiblePredicate L S x = false := Bool.eq_false_of_not_eq_true hl
          have hlzero := eligiblePredicate_false.mp hlf
          rw [ite_eq_right hl]
          cases hp : canonicalRightmost (finderList L S hLhi) x with
          | none =>
              simp only [hp]
              apply childR
              exact eligibleFinder_empty_left_route hr hlzero (finderList_rightmost_none L S hLhi x hp)
          | some i =>
              simp only [hp]
              have hi := finderList_rightmost_spec L S hLhi x i hp
              by_cases hpair : (canonicalEligibleLabel x i).isPair = true
              · rw [ite_eq_left hpair]
                refine ⟨hpair, ?_⟩
                apply (EligibleLabel.valid_iff_local_host S M x _).mp
                exact canonicalEligibleLabel_pair_valid x S i
                  (mem_eligible.mp (mem_eligibleActive.mp hi.1).1).1 hpair
              · rw [ite_eq_right hpair]
                apply childR
                exact eligibleFinder_right_route hr hlzero hi (canonicalPivot_no_crossing x S i hpair)

end MonoidProduct.M2
