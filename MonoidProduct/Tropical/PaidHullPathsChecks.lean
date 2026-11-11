import MonoidProduct.Tropical.PaidHullPaths

set_option linter.style.header false
set_option linter.unusedSectionVars false

namespace MonoidProduct.Tropical.LocalQuery.PaidCanonical

open DyadicNode

private noncomputable def emptyShort (n : ℕ) : ShortRecord n :=
  (fun _ _ => ⊥, (⊥, ⊥), ⊥)

-- Missing records cannot invent a positive path, even at a negative threshold.
example (τ : ℝ) (u : DyadicNode L) (h : 0 < u.height) :
    positiveReadout τ u h (emptyShort _, emptyShort _) (emptyShort _, emptyShort _) = none := by
  classical
  by_contra hn
  obtain ⟨r, hr, _⟩ := (positiveReadout_ne_none_iff τ u h _ _).mp hn
  rcases hr with ⟨i, j, k, _, _, _, hi, _⟩ | ⟨i, j, k, _, _, _, hi, _⟩
  · simp [emptyShort, finiteMaxRecord] at hi
  · simp [emptyShort] at hi

private noncomputable def singleShort : ShortRecord 2 :=
  (fun _ _ => ⊥, (finiteMaxRecord 2 0, ⊥), ⊥)
private noncomputable def pairShort : ShortRecord 2 :=
  (fun _ _ => ⊥, (⊥, ⊥), (WidthThree.pairScore (0 : Fin 2) 1 3 4 : WithBot WidthThree.PairScore))

-- The one-plus-two branch reads a positive triple without an original word.
example : positiveReadout 8 (root 2) (by decide)
    (singleShort, emptyShort _) (emptyShort _, pairShort) ≠ none := by
  apply (positiveReadout_ne_none_iff _ _ _ _ _).mpr
  let r : Triple 4 := ⟨0, 2, 3, 2, 3, 4⟩
  refine ⟨r, Or.inl ⟨0, 0, 1, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  norm_num [r]

private noncomputable def lastSingleShort : ShortRecord 2 :=
  (fun _ _ => ⊥, (⊥, finiteMaxRecord 4 1), ⊥)

-- The two-plus-one branch also decodes directly from records.
example : positiveReadout 9 (root 2) (by decide)
    (pairShort, emptyShort _) (emptyShort _, lastSingleShort) ≠ none := by
  apply (positiveReadout_ne_none_iff _ _ _ _ _).mpr
  let r : Triple 4 := ⟨0, 1, 3, 3, 4, 4⟩
  refine ⟨r, Or.inr ⟨0, 1, 1, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  norm_num [r]

-- The path is exactly the three jumps, including a gap before the second jump.
example : (Triple.path (⟨0, 2, 3, 2, 3, 4⟩ : Triple 4)) = ![0, 1, 1, 2, 3] := by
  funext i
  fin_cases i <;> rfl

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Triple.path_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Triple.path_mem
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Triple.path_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Triple.path_strict
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.Triple.path_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Triple.path_weight
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.positiveReadout_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms positiveReadout_spec
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.encodes_authentic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms encodes_authentic
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.positiveReadout_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms positiveReadout_path
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.leading_single_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms leading_single_value
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.trailing_single_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms trailing_single_value
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.leading_pair_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms leading_pair_value
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.trailing_pair_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms trailing_pair_value
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.positiveReadout_ne_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms positiveReadout_ne_none_iff
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.encodes_of_cross_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms encodes_of_cross_one
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.encodes_of_cross_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms encodes_of_cross_two
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.positiveReadout_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms positiveReadout_complete
/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidCanonical.supported_hullWithPath' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms supported_hullWithPath

end MonoidProduct.Tropical.LocalQuery.PaidCanonical
