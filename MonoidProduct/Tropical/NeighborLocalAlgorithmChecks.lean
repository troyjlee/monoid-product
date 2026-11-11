import MonoidProduct.Tropical.NeighborLocalAlgorithm

set_option linter.style.header false

namespace MonoidProduct.Tropical.NeighborLocalAlgorithmChecks
open NeighborLocalAlgorithm

-- Retained endpoints, rather than hidden block ranks, determine the children.
example : children (0, 100) (20, 90) = ((0, 20), (90, 100)) := rfl

-- An end erasure produces one empty child and still strictly decreases rank.
example : rank (children (0, 100) (0, 90)).1 < rank (0, 100) ∧
    rank (children (0, 100) (0, 90)).2 < rank (0, 100) :=
  children_smaller _ _ (by omega) (by omega) (by omega)

-- Different hidden partitions sharing endpoints have the same child names.
example {n m : ℕ} {F : PhysicalBlocks.HullFamily n} {G : PhysicalBlocks.HullFamily m}
    (C : NeighborBlockGeometry.IntegralCuts F) (D : NeighborBlockGeometry.IntegralCuts G)
    (p q : ℕ) (h : (C.cut p, C.cut (p + 1)) = (D.cut q, D.cut (q + 1))) :
    children (0, 100) (C.cut p, C.cut (p + 1)) =
      children (0, 100) (D.cut q, D.cut (q + 1)) := shared_children C D _ p q h

-- No false vertex or edge survives in a physical host of length zero.
example {n : ℕ} {F : PhysicalBlocks.HullFamily n}
    (C : NeighborBlockGeometry.IntegralCuts F) :
    ¬ physicalPath C (30, 30) (fun _ => True) (fun _ => True) :=
  physicalPath_empty C 30 _ _

end MonoidProduct.Tropical.NeighborLocalAlgorithmChecks

/-- info: 'MonoidProduct.Tropical.NeighborLocalAlgorithm.children_smaller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborLocalAlgorithm.children_smaller
/-- info: 'MonoidProduct.Tropical.NeighborLocalAlgorithm.cut_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborLocalAlgorithm.cut_lt
/-- info: 'MonoidProduct.Tropical.NeighborLocalAlgorithm.cut_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborLocalAlgorithm.cut_le
/-- info: 'MonoidProduct.Tropical.NeighborLocalAlgorithm.physicalPath_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborLocalAlgorithm.physicalPath_cuts
/-- info: 'MonoidProduct.Tropical.NeighborLocalAlgorithm.physicalPath_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborLocalAlgorithm.physicalPath_empty
/-- info: 'MonoidProduct.Tropical.NeighborLocalAlgorithm.physical_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborLocalAlgorithm.physical_erase
/-- info: 'MonoidProduct.Tropical.NeighborLocalAlgorithm.shared_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborLocalAlgorithm.shared_children
/-- info: 'MonoidProduct.Tropical.NeighborLocalAlgorithm.descriptor_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.NeighborLocalAlgorithm.descriptor_split
