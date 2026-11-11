import MonoidProduct.Tropical.CanonicalFirstTransition

set_option linter.style.header false

/-! Axiom guards and regressions for first-transition canonicalization. -/

namespace MonoidProduct.CanonicalFirstTransitionChecks

open CanonicalFirstTransition

private def step : TMat 2 := fun s t => if s ≤ t then 0 else ⊥

private theorem step_utri : IsUtri step where
  diag s := by simp [step]
  below s t h := by simp [step, not_le.mpr h]

-- An empty prefix cannot borrow its first transition from the cached suffix.
example (S : TMat 1) : value (tone 2) S 0 = ⊥ := value_empty S 0

-- A finite direct transition uses the current-width scalar term.
example : value step (tone 1) 0 = 0 := by
  simp [value, step, tone]

-- Both halves can attain zero; the prescribed equality test selects the left.
example : value step (updateCache step (tone 1)) 0 =
    value (tmul step step) (tone 1) 0 := by
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  norm_num [value, updateCache, tmul, trailingPrincipal, step, tone, hu]

-- Missing cache entries are absorbing, never treated as finite thresholds.
example : value step (fun _ _ => ⊥) 0 = ⊥ := by
  simp [value]

-- The scalar/proper split includes width two, whose remaining proper sup is empty.
example (X : TMat 2) : value X (tone 1) 0 = X 0 1 := by
  simp [value, tone]

end MonoidProduct.CanonicalFirstTransitionChecks

/-- info: 'MonoidProduct.CanonicalFirstTransition.pathValue_eq_value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.CanonicalFirstTransition.pathValue_eq_value
/-- info: 'MonoidProduct.CanonicalFirstTransition.positive_endpoint_iff_transition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.CanonicalFirstTransition.positive_endpoint_iff_transition
/-- info: 'MonoidProduct.CanonicalFirstTransition.exists_first_transition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.CanonicalFirstTransition.exists_first_transition
/-- info: 'MonoidProduct.CanonicalFirstTransition.exists_attaining_path' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.CanonicalFirstTransition.exists_attaining_path
/-- info: 'MonoidProduct.CanonicalFirstTransition.path_le_value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.CanonicalFirstTransition.path_le_value
/-- info: 'MonoidProduct.CanonicalFirstTransition.exists_canonical_first_transition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.CanonicalFirstTransition.exists_canonical_first_transition
/-- info: 'MonoidProduct.CanonicalFirstTransition.updateCache_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.CanonicalFirstTransition.updateCache_exact
/-- info: 'MonoidProduct.CanonicalFirstTransition.value_split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.CanonicalFirstTransition.value_split
/-- info: 'MonoidProduct.CanonicalFirstTransition.value_scalar_proper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.CanonicalFirstTransition.value_scalar_proper
/-- info: 'MonoidProduct.CanonicalFirstTransition.updateCache_utri' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.CanonicalFirstTransition.updateCache_utri
/-- info: 'MonoidProduct.CanonicalFirstTransition.first_transition_formula' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.CanonicalFirstTransition.first_transition_formula
/-- info: 'MonoidProduct.CanonicalFirstTransition.updateCache_word' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.CanonicalFirstTransition.updateCache_word
/-- info: 'MonoidProduct.CanonicalFirstTransition.value_empty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.CanonicalFirstTransition.value_empty
/-- info: 'MonoidProduct.CanonicalFirstTransition.choose_half' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.CanonicalFirstTransition.choose_half
/-- info: 'MonoidProduct.CanonicalFirstTransition.choose_left_iff_path' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.CanonicalFirstTransition.choose_left_iff_path
/-- info: 'MonoidProduct.CanonicalFirstTransition.missing_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.CanonicalFirstTransition.missing_iff
