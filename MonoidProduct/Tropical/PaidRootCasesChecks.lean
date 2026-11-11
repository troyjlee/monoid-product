import MonoidProduct.Tropical.PaidRootCases

set_option linter.style.header false

/-! Exact axiom guards and zero, single, and multiple-hull root regressions. -/
namespace MonoidProduct.Tropical.LocalQuery.PaidRootCases
open DyadicNode

-- A one-letter root can never contain a saturated intrinsic hull.
example {S : Type} [Fintype S] [DecidableEq S] {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (τ : ℝ) (x : Fin (2 ^ 0) → S) :
    solved (prepare letter τ x).2 ≠ none := by
  have hn : PaidRightContext.discover letter τ x = none :=
    (PaidRightContext.discover_none_iff hL τ x).mpr
      (not_saturated_leaf hL x τ (root 0) rfl)
  obtain ⟨hh, _⟩ := zero_solved hL τ x hn
  rw [hh]
  exact Option.some_ne_none _

private def flatStep : TMat 4 := fun i j =>
  if i ≤ j ∧ j.val ≤ i.val + 1 then 0 else ⊥

private theorem flatStep_pure : IsPure flatStep where
  diag i := by simp [flatStep]
  below i j h := by simp [flatStep, not_le.mpr h]
  skip i j h := by simp [flatStep, not_le.mpr h]

private theorem univ_four : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide

private theorem flat_minimal {L : ℕ} (u : DyadicNode L) (h : u.height = 1) :
    MinimalSaturated (fun _ : Unit => flatStep) (fun _ => ()) (-1) u := by
  apply (minimalSaturated_iff_children (fun _ => flatStep_pure) _ _ _).mpr
  refine ⟨?_, by omega, ?_, ?_⟩
  · change ((-1 : ℝ) : Trop) < switchingBound
      (nodeProd (fun _ : Unit => flatStep) L u.height u.prefix (fun _ => ())) 0 3 1 2
    have hb : (u.prefix + 1) * 2 ≤ 2 ^ L := by
      simpa [hi, h] using u.hi_le_length
    have h0 : 2 * u.prefix < 2 ^ L := by omega
    have h1 : 2 * u.prefix + 1 < 2 ^ L := by omega
    norm_num [h, nodeProd, switchingBound,
      switchingValue, h0, h1, tmul, univ_four, flatStep]
  · exact not_saturated_leaf (fun _ => flatStep_pure) _ _ _ (by simp [left, h])
  · exact not_saturated_leaf (fun _ => flatStep_pure) _ _ _ (by simp [right, h])

-- A two-letter saturated root is the unique hull and returns a solved table.
example : solved (prepare (fun _ : Unit => flatStep) (-1)
    (fun _ : Fin (2 ^ 1) => ())).2 ≠ none := by
  intro hn
  obtain ⟨u, v, hu, hv, hne⟩ :=
    (unsolved_iff_multiple (fun _ => flatStep_pure) (-1) _).mp hn
  have hr := flat_minimal (root 1) rfl
  exact hne ((minimalSaturated_antichain hu hr (below_root u)).trans
    (minimalSaturated_antichain hv hr (below_root v)).symm)

-- Four flat letters have two distinct original minimal hulls: recurse.
example : solved (prepare (fun _ : Unit => flatStep) (-1)
    (fun _ : Fin (2 ^ 2) => ())).2 = none := by
  apply (unsolved_iff_multiple (fun _ => flatStep_pure) (-1) _).mpr
  let u : DyadicNode 2 := ⟨1, 0, by omega, by norm_num⟩
  let v : DyadicNode 2 := ⟨1, 1, by omega, by norm_num⟩
  exact ⟨u, v, flat_minimal u rfl, flat_minimal v rfl, by decide⟩

-- Malformed absent candidates cannot manufacture solved tables.
example : solved (L := 0) (Sum.inr none) = none := rfl

end MonoidProduct.Tropical.LocalQuery.PaidRootCases

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootCases.supported_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootCases.supported_payload

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootCases.supported_prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootCases.supported_prepare

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootCases.prefix_accepted_iff_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootCases.prefix_accepted_iff_unique

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootCases.zero_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootCases.zero_accepted

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootCases.zero_solved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootCases.zero_solved

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootCases.single_solved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootCases.single_solved

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootCases.solved_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootCases.solved_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootCases.unsolved_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootCases.unsolved_multiple

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootCases.unsolved_iff_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootCases.unsolved_iff_multiple

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootCases.retained_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootCases.retained_last

/-- info: 'MonoidProduct.Tropical.LocalQuery.PaidRootCases.supported_prepareWithSolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.PaidRootCases.supported_prepareWithSolution

