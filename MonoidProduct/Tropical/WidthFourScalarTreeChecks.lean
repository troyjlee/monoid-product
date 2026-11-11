import MonoidProduct.Tropical.WidthFourScalarTree
set_option linter.style.header false

/-! Axiom checks for concrete original-coordinate scalar tree semantics. -/

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.treeTop_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthFourScalar.treeTop_zero

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.tree_product_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthFourScalar.tree_product_children

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.treeTop_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthFourScalar.treeTop_succ

/-- info: 'MonoidProduct.Tropical.WidthFourScalar.treeTop_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.WidthFourScalar.treeTop_root

