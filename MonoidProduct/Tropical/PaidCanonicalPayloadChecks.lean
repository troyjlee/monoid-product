import MonoidProduct.Tropical.PaidCanonicalPayload

set_option linter.style.header false

/-! Boundary, rejection, original-address regressions and exact axiom guards
for paid canonical shorter payload records. -/

namespace MonoidProduct.Tropical.LocalQuery.PaidCanonical

open DyadicNode

-- Empty and reversed intervals retain no phantom records and return identity.
example {S : Type} [Fintype S] [DecidableEq S] {L : ℕ}
    (letter : S → TMat 4) (τ : ℝ) (x : Fin (2 ^ L) → S)
    (a b : ℕ) (hba : b ≤ a) :
    gap letter τ a b x = ([], some (tone 4)) := by
  have hempty : orderedCover L a b = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u hu
    have hs := (mem_maximalCover.mp ((mem_orderedCover a b u).mp hu)).1
    obtain ⟨i, hi⟩ := u.positions_nonempty
    have hw := mem_window.mp (hs hi)
    omega
  simp [gap, validatedGap, hempty, foldTiles]

-- Rejection is explicit while the actual canonical shorter records survive.
example {S : Type} [Fintype S] [DecidableEq S] {L : ℕ}
    (letter : S → TMat 4) (τ : ℝ) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) (hu : Saturated letter x τ u) :
    tile letter τ u x = (shorter letter u x, none) := by
  exact congrArg (fun answer => (shorter letter u x, answer))
    ((validatedTile_eq_none letter τ u x).mpr hu)

-- This is a non-root original tile: local positions 0,1 are physical 4,5.
private def shiftedTile : DyadicNode 3 := ⟨1, 2, by decide, by decide⟩

example {S : Type} [Fintype S] [DecidableEq S]
    (letter : S → TMat 4) (x : Fin 8 → S) (v w : ℝ)
    (hr : (shorter letter shiftedTile x).1.2.2 =
      (WidthThree.pairScore (0 : Fin 2) 1 v w : WithBot WidthThree.PairScore)) :
    letter (x 4) 0 1 = (v : Trop) ∧ letter (x 5) 1 2 = (w : Trop) := by
  have hh := leading_pair_authentic letter shiftedTile x 0 1 v w hr
  exact hh.2

-- The trailing principal uses original states 1,2,3, not relabelled 0,1,2.
example {S : Type} [Fintype S] [DecidableEq S]
    (letter : S → TMat 4) (x : Fin 8 → S) (v w : ℝ)
    (hr : (shorter letter shiftedTile x).2.2.2 =
      (WidthThree.pairScore (0 : Fin 2) 1 v w : WithBot WidthThree.PairScore)) :
    letter (x 4) 1 2 = (v : Trop) ∧ letter (x 5) 2 3 = (w : Trop) := by
  have hh := trailing_pair_authentic letter shiftedTile x 0 1 v w hr
  exact hh.2

end MonoidProduct.Tropical.LocalQuery.PaidCanonical

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.shorter_determines_tile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.shorter_determines_tile

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_tile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_tile

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_packedTile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_packedTile

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.gap_matrix_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.gap_matrix_readout

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_gap

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.gap_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.gap_exact

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_hull

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.hull_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.hull_exact

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.leading_pair_authentic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.leading_pair_authentic

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.trailing_pair_authentic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.trailing_pair_authentic

