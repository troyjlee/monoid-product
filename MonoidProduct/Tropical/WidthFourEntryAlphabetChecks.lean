import MonoidProduct.Tropical.WidthFourEntryAlphabet

set_option linter.style.header false

/-! Axiom guards for the length-independent scalar alphabet. -/

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.entryInv_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthFourScalar.entryInv_one

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.entryInv_letter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthFourScalar.entryInv_letter

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.entryInv_linProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthFourScalar.entryInv_linProd

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.entry_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthFourScalar.entry_mem

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.entryInv_eraseTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthFourScalar.entryInv_eraseTop

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.scalarEntry_fintype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthFourScalar.scalarEntry_fintype

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.top_mem_entrySums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthFourScalar.top_mem_entrySums

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.crossing_mem_entrySums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthFourScalar.crossing_mem_entrySums

