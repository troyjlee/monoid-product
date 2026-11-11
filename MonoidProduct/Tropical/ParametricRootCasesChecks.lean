import MonoidProduct.Tropical.ParametricRootCases

set_option linter.style.header false

namespace MonoidProduct.Tropical.LocalQuery.ParametricRootCases
open DyadicNode WidthParametricPayload
variable {S : Type} [Fintype S] [DecidableEq S] {k L : ℕ}
  {H : SmallerOutput S k} (D : PathReadout H)

-- At every width, a one-letter input terminates without any hull.
example {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (x : Fin (2 ^ 0) → S) :
    solved (prepare D letter τ x).2 ≠ none := by
  have hn : PaidRightContext.discover letter τ x = none :=
    (PaidRightContext.discover_none_iff hL τ x).mpr
      (not_saturated_leaf hL x τ (root 0) rfl)
  obtain ⟨hh, _⟩ := zero_solved D hL τ x hn
  rw [hh]
  exact Option.some_ne_none _

-- An actual unique intrinsic hull always gives a valid solved root.
example {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (x : Fin (2 ^ L) → S) (u : DyadicNode L)
    (hs : ∀ v, MinimalSaturated letter x τ v → v = u) :
    solved (prepare D letter τ x).2 ≠ none := by
  intro hn
  obtain ⟨a, b, ha, hb, hne⟩ := (unsolved_iff_multiple D hL τ x).mp hn
  exact hne ((hs a ha).trans (hs b hb).symm)

-- Malformed absent candidates cannot manufacture solved tables.
example : solved (H := H) (L := L) (Sum.inr none) = none := rfl

end MonoidProduct.Tropical.LocalQuery.ParametricRootCases

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.supported_payload' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.supported_payload

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.supported_prepare' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.supported_prepare

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.prefix_accepted_iff_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.prefix_accepted_iff_unique

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.zero_accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.zero_accepted

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.zero_solved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.zero_solved

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.single_solved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.single_solved

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.solved_valid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.solved_valid

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.unsolved_multiple' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.unsolved_multiple

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.unsolved_iff_multiple' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.unsolved_iff_multiple

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.retained_last' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.retained_last

/-- info: 'MonoidProduct.Tropical.LocalQuery.ParametricRootCases.supported_prepareWithSolution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.LocalQuery.ParametricRootCases.supported_prepareWithSolution

