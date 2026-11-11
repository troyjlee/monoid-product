import MonoidProduct.Tropical.PureTransitionCodes

set_option linter.style.header false

namespace MonoidProduct.PureTransitionCodes

example (p : Positions 0 0) : radixCode p = 0 := rfl

example (p : Positions 3 10) : radixCode p < 11^3 := radixCode_lt p

example {k n : ℕ} (p q : Positions k n) (h : radixCode p = radixCode q) : p = q :=
  radixCode_injective h

example {k n : ℕ} (A : Fin k → Fin n → Trop) (h : value A ≠ ⊥) :
    ∃ p, StrictMono p ∧ value A = ∑ r, A r (p r) := exists_attaining A h

end MonoidProduct.PureTransitionCodes

/-- info: 'MonoidProduct.PureTransitionCodes.weight_le_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.weight_le_value

/-- info: 'MonoidProduct.PureTransitionCodes.value_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.value_le

/-- info: 'MonoidProduct.PureTransitionCodes.value_eq_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.value_eq_bot_iff

/-- info: 'MonoidProduct.PureTransitionCodes.exists_attaining' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.exists_attaining

/-- info: 'MonoidProduct.PureTransitionCodes.radixCode_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.radixCode_lt

/-- info: 'MonoidProduct.PureTransitionCodes.radixCode_succ_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.radixCode_succ_lt_iff

/-- info: 'MonoidProduct.PureTransitionCodes.radixCode_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.radixCode_injective

/-- info: 'MonoidProduct.PureTransitionCodes.radixCode_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.radixCode_eq_sum

/-- info: 'MonoidProduct.PureTransitionCodes.radixCode_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.radixCode_lt_iff

/-- info: 'MonoidProduct.PureTransitionCodes.perturbedLetter_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.perturbedLetter_pure

/-- info: 'MonoidProduct.PureTransitionCodes.perturbedLetter_eq_bot_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.perturbedLetter_eq_bot_iff

/-- info: 'MonoidProduct.PureTransitionCodes.perturbedLetter_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.perturbedLetter_weight

/-- info: 'MonoidProduct.PureTransitionCodes.perturbedLetter_weight_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.perturbedLetter_weight_all

/-- info: 'MonoidProduct.PureTransitionCodes.weight_mem_candidateValues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.PureTransitionCodes.weight_mem_candidateValues

