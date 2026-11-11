import MonoidProduct.Tropical.ParametricTermination

set_option linter.style.header false

/-! # Axiom guards for arbitrary-width original termination -/

/-- info: 'MonoidProduct.Tropical.ParametricTermination.rejected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ParametricTermination.rejected

/-- info: 'MonoidProduct.Tropical.ParametricTermination.vertex_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ParametricTermination.vertex_correct

/-- info: 'MonoidProduct.Tropical.ParametricTermination.edge_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ParametricTermination.edge_correct

/-- info: 'MonoidProduct.Tropical.ParametricTermination.vertex_path' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ParametricTermination.vertex_path

/-- info: 'MonoidProduct.Tropical.ParametricTermination.edge_paths' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ParametricTermination.edge_paths

/-- info: 'MonoidProduct.Tropical.ParametricTermination.branch_none_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ParametricTermination.branch_none_iff

/-- info: 'MonoidProduct.Tropical.ParametricTermination.branch_negative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ParametricTermination.branch_negative

/-- info: 'MonoidProduct.Tropical.ParametricTermination.supported_branch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ParametricTermination.supported_branch

/-- info: 'MonoidProduct.Tropical.ParametricTermination.physical_split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ParametricTermination.physical_split

/-- info: 'MonoidProduct.Tropical.ParametricTermination.original_split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ParametricTermination.original_split

/-- info: 'MonoidProduct.Tropical.ParametricTermination.original_erase' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.ParametricTermination.original_erase

