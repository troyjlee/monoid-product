import MonoidProduct.Tropical.Block.Hulls.ScanFirst
import MonoidProduct.Tropical.Block.Hulls.ScanLast
import MonoidProduct.Tropical.HiddenAtoms.ScannerLocator

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Canonical atom access

`alg:atom-access` of [MS1]: the macroletter partition
`macroPart a letter read q` satisfies the strong hidden-atom interface used in
`hid:unitriangular`, with coefficient `c = 16 scanConst A C = 160000 (1 + A + C)`, conditional
on the diagonal square-root family `A` and the weighted products of the strictly higher classes
`C`, on every promise in the class whose last hull is `q`.

* `hasScanner_macroPart`: the size-capped atom-center scanner, coefficient `scanConst A C`: both
  scans of a window of length at most `R` cost `scanConst A C √R` (`ScanFirst.lean`,
  `ScanLast.lean`).
* `hasLocator_macroPart`: the containing locator, coefficient `16 scanConst A C`: a public tick
  in an atom of mass `d` gets the atom's endpoints and its full macroletter at cost
  `16 scanConst A C √d`.  It is derived from the scanner by the general doubling search
  `HasScanner.hasLocator` (scans of doubling scales around the tick), instead of the
  manuscript's direct doubling search over delimiter searches; the cost has the same form.
* `hasStrongInterface_macroPart`: both, in the form `HasStrongInterface read c (1/16)`, as for the
  inflated partitions of `massInflation`.
* `hasStrongInterface_lastHull`: on any promise in the class, the fiber of the paid last-hull
  search (`lastHull` of the root window, `80 A √(2^D)`) with value `q` carries the interface.
  This is the manuscript's "prepare the last hull once": its midpoint is replaced by the host end
  in the delimiters, and the last macroletter recomputes `q` and the final tail.

Whole-atom restrictions inherit the interface with the same coefficients by
`HasStrongInterface.restrict` (their two boundary delimiters are shared sentinels); see
`AccessChecks.lean`.
-/

namespace MonoidProduct.BlockTriangular.Hulls

open Finset MonoidProduct.HiddenAtoms MonoidProduct.HiddenAtoms.Partition
open MonoidProduct.Tropical.ExactHistory

variable {V : Type} [Monoid V] [DecidableEq V]
    {W : Type} [Monoid W] [Fintype W] [DecidableEq W] [cfg : HullProjection V W]
    {S X : Type} {n D : ℕ} [Finite S] [DecidableEq S] [Fintype X]
  {a : W} {letter : S → V} {read : X → Fin n → S} {q : DyadicNode D}
  {A C : ℝ}

/-- **The size-capped atom-center scanner of the macroletters** (`alg:atom-access`). -/
theorem hasScanner_macroPart (hA : DiagonalRootFamily W A) (hC : 0 ≤ C)
    (hF : ProjectedAbove V a C) (hx : ∀ x, InClass a letter read x)
    (hq : ∀ x, IsLastHull a letter read x q) :
    (macroPart a letter read q).HasScanner read (scanConst A C) :=
  fun _ _ _ hR hαβ =>
    ⟨hasProfile_firstIn_macro hA hC hF hx hq hR hαβ, hasProfile_lastIn_macro hA hC hF hx hq hR hαβ⟩

/-- **The containing locator of the macroletters** (`alg:atom-access`): the atom of a public tick,
with its full macroletter, at cost `16 scanConst A C √mass`. -/
theorem hasLocator_macroPart (hA : DiagonalRootFamily W A) (hC : 0 ≤ C)
    (hF : ProjectedAbove V a C) (hx : ∀ x, InClass a letter read x)
    (hq : ∀ x, IsLastHull a letter read x q) :
    (macroPart a letter read q).HasLocator read (16 * scanConst A C) :=
  (hasScanner_macroPart hA hC hF hx hq).hasLocator (scanConst_nonneg hA.nonneg hC)

/-- **Canonical atom access** (`alg:atom-access`): the macroletter partition satisfies the strong
hidden-atom interface with coefficient `16 scanConst A C = 160000 (1 + A + C)`. -/
theorem hasStrongInterface_macroPart (hA : DiagonalRootFamily W A) (hC : 0 ≤ C)
    (hF : ProjectedAbove V a C) (hx : ∀ x, InClass a letter read x)
    (hq : ∀ x, IsLastHull a letter read x q) :
    (macroPart a letter read q).HasStrongInterface read (16 * scanConst A C) (1 / 16) := by
  refine ⟨hasLocator_macroPart hA hC hF hx hq, ?_⟩
  have e : (1 / 16 : ℝ) * (16 * scanConst A C) = scanConst A C := by ring
  rw [e]
  exact hasScanner_macroPart hA hC hF hx hq

/-- **Canonical atom access on the fiber of the paid last-hull search**: on any promise in the
class, the inputs whose last hull is `q` carry the strong interface of their macroletters. -/
theorem hasStrongInterface_lastHull (hA : DiagonalRootFamily W A) (hC : 0 ≤ C)
    (hF : ProjectedAbove V a C) (hx : ∀ x, InClass a letter read x) (q : DyadicNode D) :
    (macroPart a letter (fun z : {x // lastHull a letter read x 0 (2 ^ D) = some q} => read z.1)
        q).HasStrongInterface (fun z => read z.1) (16 * scanConst A C) (1 / 16) :=
  hasStrongInterface_macroPart hA hC hF (fun z => hx z.1)
    fun z => lastHull_root_eq_some_iff.1 z.2

end MonoidProduct.BlockTriangular.Hulls
