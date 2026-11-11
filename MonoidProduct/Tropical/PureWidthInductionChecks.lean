import MonoidProduct.Tropical.PureWidthInduction

set_option linter.style.header false

/-- info: 'MonoidProduct.Tropical.LocalQuery.PureWidth.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PureWidth.uniform

/-- info: 'MonoidProduct.Tropical.LocalQuery.PureWidth.full_hasDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PureWidth.full_hasDual

/-- info: 'MonoidProduct.Tropical.LocalQuery.PureWidth.full_qQueryOn_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PureWidth.full_qQueryOn_upper

namespace MonoidProduct.Tropical.LocalQuery.PureWidth
open QuantumQueryComplexity

example {S : Type} [Fintype S] [DecidableEq S] {letter : S → TMat 5}
    (hL : ∀ a, IsPure (letter a)) :
    HasDual (linProd letter 7)
      ((2 * (coefficient 0 + 3) * (stepConstant + 2) ^ 2) * Real.sqrt 7) :=
  full_hasDual (k := 2) hL 7

example {S : Type} [Fintype S] [DecidableEq S] {letter : S → TMat 6}
    (hL : ∀ a, IsPure (letter a)) : HasDual (linProd letter 0) 0 := by
  simpa using full_hasDual (k := 3) hL 0

end MonoidProduct.Tropical.LocalQuery.PureWidth
