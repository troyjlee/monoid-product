import MonoidProduct.Tropical.PaidNonBaseRecursion

set_option linter.style.header false

/-! Exact axiom guards and regressions for the actual promised local construction. -/

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseData.children_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseData.children_valid

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseData.smaller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseData.smaller

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseData.branch_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseData.branch_valid

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseData.host_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseData.host_state

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseData.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseData.positive

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseData.erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseData.erase

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseData.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseData.terminal

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseData.decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseData.decomposition

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseData.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseData.history

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseData.preparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseData.preparation

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseRecursion.localData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseRecursion.localData

/-- info: 'MonoidProduct.DyadicNode.PaidNonBaseRecursion.exists_localData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.DyadicNode.PaidNonBaseRecursion.exists_localData

namespace MonoidProduct.DyadicNode.PaidNonBaseRecursion
open Tropical Tropical.NeighborLocalAlgorithm PaidNonBaseData
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] {L : ℕ}
    {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (u : State) (hu : 16 < rank u) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)

open Classical in
-- Fresh auxiliary seeds cannot change the retained primary branch.
example (r t t' : PublicCellSeeds.Seed (rank u)) (a : Primary hL read τ h u hu q) :
    (localData hL read τ h u hu q hq).branch (r, t) a =
      (localData hL read τ h u hu q hq).branch (r, t') a := rfl

open Classical in
-- Even incompatible auxiliary labels have strictly positive shared weights.
example (r t : PublicCellSeeds.Seed (rank u)) (a : Primary hL read τ h u hu q)
    (b : Auxiliary hL read τ h u hu q) (j : Fin 2) :
    0 < (localData hL read τ h u hu q hq).gamma (r, t) a b j :=
  (localData hL read τ h u hu q hq).gamma_pos (r, t) a b j

open Classical in
-- Rank descent is uniform over every label, without choosing an input fiber.
example (r t : PublicCellSeeds.Seed (rank u)) (a : Primary hL read τ h u hu q)
    (l v : State) (ha : (localData hL read τ h u hu q hq).branch (r, t) a = some (l, v)) :
    rank l < rank u ∧ rank v < rank u :=
  (localData hL read τ h u hu q hq).smaller (r, t) a l v ha

end MonoidProduct.DyadicNode.PaidNonBaseRecursion
