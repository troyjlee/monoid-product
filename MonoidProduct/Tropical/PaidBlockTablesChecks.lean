import MonoidProduct.Tropical.PaidBlockTables

set_option linter.style.header false

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.tiles_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.tiles_append

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.children_tiles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.children_tiles

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.blockTiles_tiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.blockTiles_tiles

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.table_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.table_valid

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.payload_determines_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.payload_determines_table

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.supported_withTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.supported_withTable

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.positive_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.positive_path

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.table_valid_of_rich_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.table_valid_of_rich_accepted

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.supported_intrinsic_withTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.supported_intrinsic_withTable

namespace MonoidProduct.DyadicNode.PaidBlockTables

/-- A leaf cannot be used as a two-child represented hull. -/
example (u : DyadicNode 0) (h : 0 < u.height) : False := by
  have := u.height_le
  omega

/-- Appending an empty tiling does not move the represented original cut. -/
example (a : ℕ) : Tiles (L := 0) a a ([] ++ []) := rfl

end MonoidProduct.DyadicNode.PaidBlockTables

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.richOutput_determines_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.richOutput_determines_table

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.supported_richWithTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.supported_richWithTable

/-- info: 'MonoidProduct.DyadicNode.PaidBlockTables.supported_intrinsic_richWithTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.PaidBlockTables.supported_intrinsic_richWithTable
