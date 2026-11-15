import MonoidProduct.Tropical.Block.RootJones

set_option linter.style.header false

/-!
# Regressions for the Jones reduction of the diagonal family

The small Jones monoids, the converse of the hook-alphabet reduction at `J_2`, the easy
inclusion of Auinger's theorem on a product of two Jones monoids of different widths, and the
fixed-length word extension with words of length zero.
-/

namespace MonoidProduct.BlockTriangular.RootJonesChecks

open MonoidProduct.Jones

theorem hasRootFamily_jones_zero : HasRootFamily (Diagram 0) :=
  hasRootFamily_jones_of_le_two (by norm_num)

theorem hasRootFamily_jones_one : HasRootFamily (Diagram 1) :=
  hasRootFamily_jones_of_le_two (by norm_num)

theorem hasRootFamily_jones_two : HasRootFamily (Diagram 2) :=
  hasRootFamily_jones_of_le_two le_rfl

/-- The hook–identity alphabet of `J_2` has a family. -/
theorem jonesHookRootFamily_two : ∃ A : ℝ, JonesHookRootFamily 2 A :=
  (hasRootFamily_jones_iff 2).1 hasRootFamily_jones_two

/-- A product of Jones monoids of widths `3` and `5` is aperiodic. -/
theorem isAperiodic_jones_pair : IsAperiodicMonoid (∀ i : Fin 2, Diagram (![3, 5] i)) :=
  isAperiodicMonoid_of_divides_jones ![3, 5] (Divides.refl _)

/-- Words of length zero: the trivial monoid has the family with coefficient `0`. -/
theorem diagonalRootFamily_unit_words : DiagonalRootFamily Unit 0 := by
  have h := DiagonalRootFamily.of_words (A := 0) (fun _ : Unit => ()) 0 (fun _ => Fin.elim0)
    (fun _ => rfl) fun _ =>
      (QuantumQueryComplexity.hasDual_const fun _ _ => rfl).mono (zero_mul _).symm.le
  simpa using h

end MonoidProduct.BlockTriangular.RootJonesChecks
