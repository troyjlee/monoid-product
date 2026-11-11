import MonoidProduct.Tropical.CappedPathRecords
set_option linter.style.header false

/-! # Regression and axiom checks for original capped path records -/

namespace MonoidProduct.Tropical.CappedProduct

example (τ : ℝ) : Nonempty (PathRecord τ (fun _ : Unit => tone 2)
    (Fin.elim0 : Fin 0 → Unit) 0 0) := by
  apply pathRecord_nonempty (fun _ => isUtri_tone)
  simp [cappedLinProd, tone]

example (τ : ℝ) : ¬ Nonempty (PathRecord τ (fun _ : Unit => tone 2)
    (Fin.elim0 : Fin 0 → Unit) 0 1) := by
  rintro ⟨r⟩
  exact r.retained (by simp [cappedLinProd, tone])

example : (0 : Fin 1) ∈ tpathStrict
    (Fin.snoc (fun _ : Fin 1 => (0 : Fin 2)) 1) := by
  decide

example : (0 : Fin 1) ∉ tpathStrict
    (Fin.snoc (fun _ : Fin 1 => (0 : Fin 2)) 0) := by
  decide

/-- info: 'MonoidProduct.Tropical.CappedProduct.retained_entry_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retained_entry_eq
/-- info: 'MonoidProduct.Tropical.CappedProduct.pathRecord_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pathRecord_nonempty
/-- info: 'MonoidProduct.Tropical.CappedProduct.PathRecord.support_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PathRecord.support_card
/-- info: 'MonoidProduct.Tropical.CappedProduct.PathRecord.mask_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PathRecord.mask_eq
/-- info: 'MonoidProduct.Tropical.CappedProduct.snoc_mem_tpathMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms snoc_mem_tpathMono
/-- info: 'MonoidProduct.Tropical.CappedProduct.PathRecord.snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PathRecord.snoc
/-- info: 'MonoidProduct.Tropical.CappedProduct.PathRecord.snoc_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PathRecord.snoc_prefix
/-- info: 'MonoidProduct.Tropical.CappedProduct.snoc_strict_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms snoc_strict_prefix
/-- info: 'MonoidProduct.Tropical.CappedProduct.snoc_strict_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms snoc_strict_last
/-- info: 'MonoidProduct.Tropical.CappedProduct.cap_entry_eq_of_ne_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cap_entry_eq_of_ne_bot
/-- info: 'MonoidProduct.Tropical.CappedProduct.exists_snoc_pathRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_snoc_pathRecord
/-- info: 'MonoidProduct.Tropical.CappedProduct.exists_canonical_pathRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_canonical_pathRecord
/-- info: 'MonoidProduct.Tropical.CappedProduct.canonical_path_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms canonical_path_unique

end MonoidProduct.Tropical.CappedProduct
