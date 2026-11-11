import MonoidProduct.Tropical.PaidBlockAccess

set_option linter.style.header false

/-! Regression and axiom checks for paid discovery followed by block access. -/
namespace MonoidProduct.DyadicNode.PaidBlockAccess

/-- A height-zero root has no hull; access returns absent labels without
requiring a containing block index or a previously supplied cut. -/
theorem heightZero_access {S : Type} [Fintype S] [DecidableEq S]
    {letter : S → TMat 4} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (c : ℕ) (x : Fin (2 ^ 0) → S) :
    access letter τ c x = (none, (none, none)) := by
  apply (access_none hL τ c x _).1
  apply (PaidRightContext.discover_none_iff hL τ x).mpr
  exact not_saturated_leaf hL x τ (root 0) rfl

/-- The no-hull matrix-context branch retains neither fabricated boundary
labels nor a fabricated matrix. -/
theorem context_none {S : Type} [Fintype S] [DecidableEq S]
    {k L : ℕ} (letter : S → TMat (k + 4)) (τ : ℝ) (c : ℕ)
    (x : Fin (2 ^ L) → S) (hn : PaidRightContext.discover letter τ x = none) :
    context letter τ c x = ((none, (none, none)), none) := by
  simp [context, access, hn, boundaries, PaidRightContext.payload]

end MonoidProduct.DyadicNode.PaidBlockAccess

/-- info: 'MonoidProduct.DyadicNode.PaidBlockAccess.supported_access' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.PaidBlockAccess.supported_access
/-- info: 'MonoidProduct.DyadicNode.PaidBlockAccess.supported_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.PaidBlockAccess.supported_context
/-- info: 'MonoidProduct.DyadicNode.PaidBlockAccess.access_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.PaidBlockAccess.access_exact
/-- info: 'MonoidProduct.DyadicNode.PaidBlockAccess.access_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.PaidBlockAccess.access_none
/-- info: 'MonoidProduct.DyadicNode.PaidBlockAccess.heightZero_access' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.PaidBlockAccess.heightZero_access
/-- info: 'MonoidProduct.DyadicNode.PaidBlockAccess.context_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.PaidBlockAccess.context_none

/-- info: 'MonoidProduct.DyadicNode.PaidBlockAccess.context_matrix_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MonoidProduct.DyadicNode.PaidBlockAccess.context_matrix_exact
