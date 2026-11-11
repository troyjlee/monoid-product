import MonoidProduct.Tropical.PaidRecursiveProfile

set_option linter.style.header false

/-! Actual promised-factor and zero-rank envelope regressions. -/
namespace MonoidProduct.DyadicNode.PaidRecursiveProfile
open QuantumQueryComplexity Tropical Tropical.NeighborLocalAlgorithm
open Tropical.NeighborORContinuation Tropical.ExactHistory
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] {L : ℕ}
    {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))

-- The envelope does not invent a positive cost for an empty state.
example (a : ℕ) (x : X) : PaidShortBase.profile hL read τ h (a, a) x ≤ 0 := by
  simpa [rank] using (profile_le_root hL read τ h (a, a) x)

-- Invalid original states still have nonnegative (zero) chosen potential.
example (u : State) (x : X) (hx : ¬ PaidShortBase.valid hL read τ h u x) :
    PaidShortBase.potential hL read τ h u x = 0 := by
  simp [PaidShortBase.potential, hx]

-- Arbitrary ranks now construct families, not a conditional local-data premise.
example (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (u : State) : ∃ F : Family X (Fin (2 ^ L)),
      F.FeasibleOn read (PaidShortBase.valid hL read τ h u)
        (PaidShortBase.target hL read τ h q u) ∧
      ∀ x, PaidShortBase.valid hL read τ h u x →
        F.load x ≤ PaidShortBase.profile hL read τ h u x :=
  state_family hL read τ h q hq u

end MonoidProduct.DyadicNode.PaidRecursiveProfile

/-- info: 'MonoidProduct.DyadicNode.PaidRecursiveProfile.potential_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRecursiveProfile.potential_nonneg

/-- info: 'MonoidProduct.DyadicNode.PaidRecursiveProfile.profile_le_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRecursiveProfile.profile_le_root

/-- info: 'MonoidProduct.DyadicNode.PaidRecursiveProfile.state_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRecursiveProfile.state_family

/-- info: 'MonoidProduct.DyadicNode.PaidRecursiveProfile.root_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidRecursiveProfile.root_profile
