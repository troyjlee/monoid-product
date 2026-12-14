import MonoidProduct.Tropical.Block.DiagonalRoot
import MonoidProduct.Aperiodic.CubeRoot.Rees

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The separated product problem

Products of individual pieces of a word need only be recovered within a fibre.
The exact transcript fixes an initial segment in the ideal and the projection
of the remaining suffix of every piece that has not already been recovered.
-/

namespace MonoidProduct.Sharp
open QuantumQueryComplexity Tropical.ExactHistory

variable {M T : Type} [Monoid M] [Monoid T] [DecidableEq M]

/-- Two piece products agree, or have a common initial factor in the ideal
and suffixes that agree after projection. -/
def Compatible (I : Finset M) (φ : M →* T) (x y : M) : Prop :=
  x = y ∨ ∃ a ∈ I, ∃ u w : M, φ u = φ w ∧ x = a * u ∧ y = a * w

/-- If each of the `m` pieces has clean cost `C` and the two possible values at each
position are either equal or share a left factor in `I` with suffixes in the same
`φ`-fibre, the cost of their ordered product is at most `E * C`. -/
def SeparatedCost (I : Finset M) (φ : M →* T) (E : ℝ) : Prop :=
  ∀ {m : ℕ} {X ι S : Type} [Fintype X] [Fintype ι] [DecidableEq ι] [DecidableEq S]
    (read : X → ι → S) (v : X → Fin m → M) (C : ℝ), 0 ≤ C →
    (∀ i, HasProfile read (fun x => v x i) (fun _ => C)) →
    (∀ i x y, Compatible I φ (v x i) (v y i)) →
    HasProfile read (fun x => orderedProd (v x)) (fun _ => E * C)

end MonoidProduct.Sharp
