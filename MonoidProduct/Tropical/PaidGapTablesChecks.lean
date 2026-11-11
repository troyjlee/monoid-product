import MonoidProduct.Tropical.PaidGapTables

set_option linter.style.header false

/-- info: 'MonoidProduct.Tropical.CappedProduct.RetainedTable.empty_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.CappedProduct.RetainedTable.empty_valid

/-- info: 'MonoidProduct.Tropical.CappedProduct.RetainedTable.Valid.cast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.CappedProduct.RetainedTable.Valid.cast

/-- info: 'MonoidProduct.DyadicNode.foldTables_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.foldTables_valid

/-- info: 'MonoidProduct.DyadicNode.foldTables_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.foldTables_congr

/-- info: 'MonoidProduct.DyadicNode.Tiles.tableLength_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.Tiles.tableLength_eq

/-- info: 'MonoidProduct.DyadicNode.Tiles.tableWord_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.Tiles.tableWord_apply

/-- info: 'MonoidProduct.DyadicNode.Tiles.tableWord_eq_interval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.Tiles.tableWord_eq_interval

/-- info: 'MonoidProduct.DyadicNode.Tiles.foldTables_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.Tiles.foldTables_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.gapTable_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.gapTable_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.packedTiles_determines_foldTables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.packedTiles_determines_foldTables

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.gap_determines_gapTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.gap_determines_gapTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.gapTable_valid_of_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.gapTable_valid_of_accepted

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_gapWithTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_gapWithTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.gapTable_positive_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.gapTable_positive_path

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.gapTable_positive_path_of_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.gapTable_positive_path_of_accepted

namespace MonoidProduct.DyadicNode

-- Adjacent distinct dyadic tiles retain their combined original length.
example : tableLength [(⟨1, 0, by decide, by decide⟩ : DyadicNode 2),
    ⟨1, 1, by decide, by decide⟩] = 4 := rfl

-- The last local position in the second tile is original position three.
example (x : Fin 4 → ℕ) :
    tableWord x [(⟨1, 0, by decide, by decide⟩ : DyadicNode 2),
      ⟨1, 1, by decide, by decide⟩] ⟨3, by decide⟩ = x 3 := rfl

end MonoidProduct.DyadicNode
