import MonoidProduct.Tropical.ParametricNonBaseContinuation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Actual non-base local data for the width-parametric promised recursion. -/
namespace MonoidProduct.DyadicNode.ParametricNonBaseRecursion
open QuantumQueryComplexity Tropical Tropical.NeighborLocalAlgorithm
open Tropical.NeighborORContinuation Tropical.ExactHistory ParametricNonBaseData
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] {L k : ℕ}
    (H : Tropical.LocalQuery.WidthParametricPayload.SmallerOutput S k)
    {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (u : State) (hu : 16 < rank u)

open Classical in
/-- The actual paid programs instantiate every promised-recursion obligation.
Primary labels alone select smaller original children; auxiliary labels only
set positive reciprocal weights. The continuation estimate holds for every
bounded smaller-child vector family, without assuming its feasibility. -/
noncomputable def localData (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q) :
    NeighborORPromised.LocalData
      (R := PublicCellSeeds.Seed (rank u) × PublicCellSeeds.Seed (rank u))
      (P := Primary H hL read τ h u hu q) (A := Auxiliary hL read τ h u hu q)
      read (ParametricShortBase.valid hL read τ h) (ParametricShortBase.target H hL read τ h q)
      rank (ParametricShortBase.profile H hL read τ h) u := by
  refine NeighborPromisedSeeds.localData read (ParametricShortBase.valid hL read τ h)
    (ParametricShortBase.target H hL read τ h q) rank (ParametricShortBase.profile H hL read τ h) u
    (PublicCellSeeds.weight _) (PublicCellSeeds.weight _)
    (PublicCellSeeds.weight_nonneg _) (PublicCellSeeds.weight_nonneg _)
    (PublicCellSeeds.weight_sum _) (PublicCellSeeds.weight_sum _)
    (FiniteRange.primaryLabel (primary H hL read τ h u hu q))
    (FiniteRange.auxiliaryLabel (auxiliary hL read τ h u hu q))
    (fun _ => branch H hL read τ h u hu q)
    (fun _ => smaller H hL read τ h u hu q)
    (branch_valid H hL read τ h u hu q)
    (terminal H hL read τ h u hu q hq)
    (decomposition H hL read τ h u hu q hq)
    (fun _ _ a b => PaidSharedWeights.weights u.1 (rank u) a.val.1.1.1 b.val)
    (fun _ _ a b => PaidSharedWeights.weights_pos u.1 (rank u) a.val.1.1.1 b.val)
    (ParametricPaidHistoryFullPreparation.primaryCost H (host hL read τ h u hu) hu le_rfl)
    (ParametricPaidHistoryFullPreparation.auxiliaryCost H (host hL read τ h u hu) hu le_rfl)
    (history H hL read τ h u hu q hq)
    (fun _ x => (ParametricRecursionBudget.coefficient H.coefficient) *
      ParametricShortBase.potential hL read τ h u x.val / (rank u : ℝ) / 10)
    (preparation H hL read τ h u hu) ?_
  intro child hchild r x
  exact ParametricNonBaseContinuation.continuation H hL read τ h u hu q hq child hchild r x

include hu in
open Classical in
/-- Finite seed and label types may vary with the parent state, as required
by promised rank induction. No local factor or continuation obligation remains. -/
theorem exists_localData (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q) :
    ∃ (R P A : Type) (_ : Fintype R) (_ : Fintype P) (_ : DecidableEq P)
      (_ : Fintype A) (_ : DecidableEq A),
      Nonempty (NeighborORPromised.LocalData (R := R) (P := P) (A := A)
        read (ParametricShortBase.valid hL read τ h) (ParametricShortBase.target H hL read τ h q)
        rank (ParametricShortBase.profile H hL read τ h) u) :=
  ⟨PublicCellSeeds.Seed (rank u) × PublicCellSeeds.Seed (rank u),
    Primary H hL read τ h u hu q, Auxiliary hL read τ h u hu q,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨localData H hL read τ h u hu q hq⟩⟩

end MonoidProduct.DyadicNode.ParametricNonBaseRecursion
