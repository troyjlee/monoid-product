import MonoidProduct.Tropical.WidthParametricPayload

set_option linter.style.header false

/-! Exact axiom guards for the width-parametric paid payload interface. -/

namespace MonoidProduct.Tropical.LocalQuery.WidthParametricPayload
open DyadicNode
variable {S : Type} [Fintype S] [DecidableEq S] {k L : ℕ}
  (H : SmallerOutput S k)

-- Empty and reversed gaps retain no phantom records.
example (letter : S → TMat (k + 4)) (τ : ℝ) (x : Fin (2 ^ L) → S)
    (a b : ℕ) (hba : b ≤ a) : gap H letter τ a b x = ([], some (tone (k + 4))) := by
  have hempty : orderedCover L a b = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u hu
    have hs := (mem_maximalCover.mp ((mem_orderedCover a b u).mp hu)).1
    obtain ⟨i, hi⟩ := u.positions_nonempty
    have hw := mem_window.mp (hs hi)
    omega
  simp [gap, validatedGap, hempty, foldTiles]

-- Saturation rejects the matrix, but preserves both actually queried outputs.
example (letter : S → TMat (k + 4)) (τ : ℝ) (u : DyadicNode L)
    (x : Fin (2 ^ L) → S) (hu : Saturated letter x τ u) :
    tile H letter τ u x = (shorter H letter u x, none) :=
  congrArg (fun answer => (shorter H letter u x, answer))
    ((validatedTile_eq_none letter τ u x).mpr hu)

end MonoidProduct.Tropical.LocalQuery.WidthParametricPayload

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.shorter_determines_tile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.shorter_determines_tile

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_tile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_tile

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_packedTile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_packedTile

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gap_matrix_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gap_matrix_readout

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_gap

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gap_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.gap_exact

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_hull

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.hull_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.hull_exact

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_validatedTile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_validatedTile

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_checkedTile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.supported_checkedTile

