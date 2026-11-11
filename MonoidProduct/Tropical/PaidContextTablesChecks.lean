import MonoidProduct.Tropical.PaidContextTables

set_option linter.style.header false

/-! Exact axiom guards and absent-label regression for complete right-context tables. -/
namespace MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context

example {S : Type} [Fintype S] [DecidableEq S] {L : ℕ}
    (letter : S → TMat 4) (τ : ℝ) (x : Fin (2 ^ L) → S) :
    tableOutput letter τ none x = none := rfl

example {S : Type} [Fintype S] [DecidableEq S] {L : ℕ}
    (letter : S → TMat 4) (τ : ℝ) (x : Fin (2 ^ L) → S)
    (u : DyadicNode L) (h : u.height = 0) :
    tableOutput letter τ (some u) x = none := by simp [tableOutput, h]

end MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.tiles_tiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.tiles_tiles

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.tiles_unsaturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.tiles_unsaturated

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.table_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.table_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.payload_determines_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.payload_determines_table

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.tableOutput_discovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.tableOutput_discovered

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.table_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.table_matrix

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_payloadWithTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_payloadWithTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_contextWithTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_contextWithTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.table_positive_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.table_positive_path

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.tiles_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.tiles_append

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.finalTiles_tiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.finalTiles_tiles

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.finalTable_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.finalTable_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.finalTable_determined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.finalTable_determined

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_finalWithTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_finalWithTable

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.finalTable_positive_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.finalTable_positive_path

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.singleBlock_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.singleBlock_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_singleOutput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_singleOutput

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_singleContext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.supported_singleContext

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.singleContext_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidCanonical.Context.singleContext_valid

