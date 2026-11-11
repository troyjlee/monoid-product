import MonoidProduct.Tropical.OrderedGapCover

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Original-order gap regressions

The mixed-height cover must be sorted physically, not multiplied in its public
height enumeration. Empty windows, complete roots, actual product identity,
total rejection semantics and promised gap factors are checked separately.
-/

namespace MonoidProduct.DyadicNode.OrderedGapCoverChecks

open MonoidProduct.Tropical.LocalQuery

example : ((orderedCover 3 1 7).map fun u => (u.lo, u.hi)) =
    [(1, 2), (2, 4), (4, 6), (6, 7)] := by
  have hp : WindowHullSearch.publicCover 3 1 7 =
      [⟨0, 1, by decide, by decide⟩, ⟨0, 6, by decide, by decide⟩,
       ⟨1, 1, by decide, by decide⟩, ⟨1, 2, by decide, by decide⟩] := by decide
  let xs : List (DyadicNode 3) :=
    [⟨0, 1, by decide, by decide⟩, ⟨1, 1, by decide, by decide⟩,
     ⟨1, 2, by decide, by decide⟩, ⟨0, 6, by decide, by decide⟩]
  have hperm : (orderedCover 3 1 7).Perm xs := by
    apply (List.mergeSort_perm _ _).trans
    rw [hp]
    decide
  have heq : orderedCover 3 1 7 = xs :=
    List.Perm.eq_of_pairwise (le := fun u v : DyadicNode 3 => u.hi ≤ v.lo)
      (fun u v _ _ huv hvu => by
        have := u.lo_lt_hi
        have := v.lo_lt_hi
        omega)
      (orderedCover_pairwise 3 1 7) (by decide) hperm
  rw [heq]
  rfl

example : orderedCover 3 2 2 = [] := by decide +kernel

example : ((orderedCover 3 0 8).map fun u => (u.lo, u.hi)) = [(0, 8)] := by decide +kernel

example : Tiles 1 7 (orderedCover 3 1 7) := orderedCover_tiles 1 7 (by decide) (by decide)

example {S : Type} [Fintype S] [DecidableEq S] (letter : S → TMat 4)
    (x : Fin 8 → S) :
    tileProduct letter x (orderedCover 3 1 7) =
      intervalProduct (L := 3) letter x 1 7 (by decide) (by decide) :=
  orderedCover_product (L := 3) letter x 1 7 (by decide) (by decide)

example {S : Type} [Fintype S] [DecidableEq S] {letter : S → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (τ : ℝ) (x : Fin 8 → S) :
    validatedGap (L := 3) letter τ 1 7 x = none ↔
      ∃ u, MinimalSaturated letter x τ u ∧ u.positions ⊆ window 3 1 7 :=
  validatedGap_eq_none (L := 3) hL τ 1 7 x

example {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
    {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (read : X → Fin 8 → S) (τ : ℝ) :
    HasSupportedDual read (fun x => validatedGap (L := 3) letter τ 1 7 (read x))
      (window 3 1 7 : Set (Fin 8))
      (16 * widthFourSaturationConstant * Real.sqrt (7 - 1 : ℕ)) :=
  supported_widthFour_validatedGap (L := 3) hL read τ 1 7 (by decide)

#print axioms orderedCover_pairwise
#print axioms orderedCover_tiles
#print axioms Tiles.tileProduct_eq
#print axioms orderedCover_product
#print axioms validatedGap_eq_none
#print axioms validatedGap_eq_cap
#print axioms supported_validatedGap_of_previous
#print axioms supported_widthFour_validatedGap
#print axioms supported_widthFour_gapProduct

end MonoidProduct.DyadicNode.OrderedGapCoverChecks
