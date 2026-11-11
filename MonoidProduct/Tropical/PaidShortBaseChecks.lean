import MonoidProduct.Tropical.PaidShortBase

set_option linter.style.header false

/-! Exact axiom guards and promised-state empty/off-promise regressions. -/
namespace MonoidProduct.DyadicNode.PaidShortBase
open Tropical Tropical.NeighborLocalAlgorithm
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] {L : ℕ}
    {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))

-- Equal physical endpoints have zero budget, with no invented host.
example (a : ℕ) (x : X) : profile hL read τ h (a, a) x = 0 :=
  profile_empty hL read τ h (a, a) (by simp [rank]) x

-- An invalid state receives zero potential, not an off-promise partition.
example (u : State) (x : X) (hx : ¬ valid hL read τ h u x) :
    potential hL read τ h u x = 0 := by simp [potential, hx]

-- A genuinely valid empty state always has the false target.
example (q : DyadicNode L) (a : ℕ) (x : X) (hx : valid hL read τ h (a, a) x) :
    target hL read τ h q (a, a) x = false :=
  target_empty hL read τ h q (a, a) (by simp [rank]) x hx

end MonoidProduct.DyadicNode.PaidShortBase

/-- info: 'MonoidProduct.DyadicNode.PaidShortBase.potential_of_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortBase.potential_of_cuts

/-- info: 'MonoidProduct.DyadicNode.PaidShortBase.target_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortBase.target_empty

/-- info: 'MonoidProduct.DyadicNode.PaidShortBase.profile_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortBase.profile_empty

/-- info: 'MonoidProduct.DyadicNode.PaidShortBase.potential_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortBase.potential_host

/-- info: 'MonoidProduct.DyadicNode.PaidShortBase.terminal_eq_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortBase.terminal_eq_target

/-- info: 'MonoidProduct.DyadicNode.PaidShortBase.family_of_bool_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortBase.family_of_bool_profile

/-- info: 'MonoidProduct.DyadicNode.PaidShortBase.base_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidShortBase.base_family

