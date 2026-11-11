import MonoidProduct.Tropical.WidthFourPathCodes

set_option linter.style.header false

namespace MonoidProduct.WidthFourPathCodesChecks

example (A B C : Fin 0 → Trop) : widthFourTripleValue A B C = ⊥ := by
  simp [widthFourTripleValue]

example {n : ℕ} (B C : Fin n → Trop) :
    widthFourTripleValue (fun _ => ⊥) B C = ⊥ := by
  apply (widthFourTripleValue_eq_bot_iff _ _ _).2
  intro i j k _ _
  exact Or.inl rfl

example (A B C : Fin 2 → Trop) : widthFourTripleValue A B C = ⊥ := by
  apply (widthFourTripleValue_eq_bot_iff _ _ _).2
  intro i j k hij hjk
  have := k.isLt
  change i.val < j.val at hij
  change j.val < k.val at hjk
  omega

end MonoidProduct.WidthFourPathCodesChecks

/-- info: 'MonoidProduct.le_widthFourTripleValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.le_widthFourTripleValue

/-- info: 'MonoidProduct.widthFourTripleValue_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.widthFourTripleValue_le

/-- info: 'MonoidProduct.widthFourTripleValue_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.widthFourTripleValue_succ

/-- info: 'MonoidProduct.linProd_pure_widthFour_two_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.linProd_pure_widthFour_two_eq

/-- info: 'MonoidProduct.linProd_pure_widthFour_top_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.linProd_pure_widthFour_top_eq

/-- info: 'MonoidProduct.widthFourTripleValue_eq_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.widthFourTripleValue_eq_bot_iff

/-- info: 'MonoidProduct.widthFourPerturbedLetter_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.widthFourPerturbedLetter_pure

/-- info: 'MonoidProduct.widthFourPerturbedLetter_eq_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.widthFourPerturbedLetter_eq_bot_iff

/-- info: 'MonoidProduct.widthFourPerturbedLetter_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.widthFourPerturbedLetter_triple

/-- info: 'MonoidProduct.exists_widthFourTripleValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.exists_widthFourTripleValue_eq

/-- info: 'MonoidProduct.mem_widthFourCandidateValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.mem_widthFourCandidateValues

/-- info: 'MonoidProduct.pure_widthFour_top_mem_candidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.pure_widthFour_top_mem_candidates

