import MonoidProduct.Tropical.WidthParametricPathInstances

set_option linter.style.header false

/-! # Axiom and boundary regressions for canonical path decoding -/

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.recordJump_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.recordJump_mem

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.recordJump_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.recordJump_weight

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.adjacentBoundary_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.adjacentBoundary_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.pairBoundary_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.pairBoundary_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.threeTable_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.threeTable_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.canonicalThreePathReadout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.WidthParametricPayload.canonicalThreePathReadout

namespace MonoidProduct.Tropical.LocalQuery.WidthParametricPayload
open PaidCanonical CappedProduct

example (s t : Fin 3) : adjacentBoundary (⊥ : MaxRecord 0) s t = (fun _ => s) := rfl

example {S : Type} [Fintype S] [DecidableEq S] {letter : S → TMat 3}
    (hL : ∀ a, IsPure (letter a)) (x : Fin 0 → S) :
    ((canonicalThreePathReadout (S := S)).decode
      ((canonicalThree (S := S)).record letter x)).Valid letter x :=
  canonicalThreePathReadout.valid hL x

end MonoidProduct.Tropical.LocalQuery.WidthParametricPayload
