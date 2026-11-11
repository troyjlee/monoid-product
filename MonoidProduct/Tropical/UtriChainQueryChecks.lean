import MonoidProduct.Tropical.UtriChainQuery

set_option linter.style.header false

/-- info: 'MonoidProduct.Tropical.LocalQuery.hasDual_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.hasDual_family
/-- info: 'MonoidProduct.Tropical.LocalQuery.UtriChainQuery.of_pure_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.UtriChainQuery.of_pure_bound
/-- info: 'MonoidProduct.Tropical.LocalQuery.UtriChainQuery.pure_all_widths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.UtriChainQuery.pure_all_widths
/-- info: 'MonoidProduct.Tropical.LocalQuery.UtriChainQuery.full_hasDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.UtriChainQuery.full_hasDual
/-- info: 'MonoidProduct.Tropical.LocalQuery.UtriChainQuery.full_qQueryOn_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.UtriChainQuery.full_qQueryOn_upper

/-- info: 'MonoidProduct.Tropical.LocalQuery.UtriChainQuery.exponentialBase_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.UtriChainQuery.exponentialBase_pos
/-- info: 'MonoidProduct.Tropical.LocalQuery.UtriChainQuery.full_qQueryOn_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.UtriChainQuery.full_qQueryOn_zero

namespace MonoidProduct.Tropical.LocalQuery.UtriChainQuery
open QuantumQueryComplexity

example {S : Type} [Fintype S] [DecidableEq S] {L : S → TMat 0}
    (hL : ∀ a, IsUtri (L a)) (n : ℕ) :
    HasDual (linProd L n) (2 * prefactor * Real.sqrt n) := by
  simpa using full_hasDual hL n

example {S : Type} [Fintype S] [DecidableEq S] {k : ℕ} {L : S → TMat k}
    (hL : ∀ a, IsUtri (L a)) : HasDual (linProd L 0) 0 := by
  simpa using full_hasDual hL 0

example {S : Type} [Fintype S] [DecidableEq S] {L : S → TMat 7}
    (hL : ∀ a, IsUtri (L a)) (n : ℕ) :
    (qQueryOn (id : (Fin n → S) → Fin n → S) (linProd L n) (1 / 3) : ℝ) ≤
      32768 * prefactor * exponentialBase ^ 7 * Real.sqrt n := by
  simpa using full_qQueryOn_upper hL (id : (Fin n → S) → Fin n → S)

end MonoidProduct.Tropical.LocalQuery.UtriChainQuery
