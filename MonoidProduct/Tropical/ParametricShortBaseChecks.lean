import MonoidProduct.Tropical.ParametricShortBase

set_option linter.style.header false

/-! Exact axiom guards and promised-state empty/off-promise regressions. -/
namespace MonoidProduct.DyadicNode.ParametricShortBase
open Tropical Tropical.NeighborLocalAlgorithm
open Tropical.LocalQuery.WidthParametricPayload
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] {L k : ℕ}
    (H : SmallerOutput S k)
    {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))

-- Equal physical endpoints have zero budget, with no invented host.
example (a : ℕ) (x : X) : profile H hL read τ h (a, a) x = 0 :=
  profile_empty H hL read τ h (a, a) (by simp [rank]) x

-- An invalid state receives zero potential, not an off-promise partition.
example (u : State) (x : X) (hx : ¬ valid hL read τ h u x) :
    potential hL read τ h u x = 0 := by simp [potential, hx]

-- A genuinely valid empty state always has the false target.
example (q : DyadicNode L) (a : ℕ) (x : X) (hx : valid hL read τ h (a, a) x) :
    target H hL read τ h q (a, a) x = false :=
  target_empty H hL read τ h q (a, a) (by simp [rank]) x hx

end MonoidProduct.DyadicNode.ParametricShortBase

/-- info: 'MonoidProduct.DyadicNode.ParametricShortBase.potential_of_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricShortBase.potential_of_cuts

/-- info: 'MonoidProduct.DyadicNode.ParametricShortBase.target_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricShortBase.target_empty

/-- info: 'MonoidProduct.DyadicNode.ParametricShortBase.profile_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricShortBase.profile_empty

/-- info: 'MonoidProduct.DyadicNode.ParametricShortBase.potential_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricShortBase.potential_host

/-- info: 'MonoidProduct.DyadicNode.ParametricShortBase.terminal_eq_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricShortBase.terminal_eq_target

/-- info: 'MonoidProduct.DyadicNode.ParametricShortBase.family_of_bool_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricShortBase.family_of_bool_profile

/-- info: 'MonoidProduct.DyadicNode.ParametricShortBase.base_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.ParametricShortBase.base_family

