import MonoidProduct.Tropical.ParametricNonBaseData
import MonoidProduct.Tropical.PaidNonBaseContinuation
import MonoidProduct.Tropical.ParametricShortBase
import MonoidProduct.Tropical.NeighborContinuationCases

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Actual paid conditional continuation, including empty original children. -/
namespace MonoidProduct.DyadicNode.ParametricNonBaseContinuation
open Tropical Tropical.NeighborBlockGeometry Tropical.NeighborORContinuation
open Tropical.NeighborORPreparation
open PaidAuxiliaryCalls PaidPrimaryHistory
open MonoidProduct.ColoredInversion MonoidProduct.ColoredInversion.StochasticWeights
open scoped BigOperators

variable {L k : ℕ}

section Promised
open Tropical.LocalQuery Tropical.NeighborLocalAlgorithm
variable {σ Z : Type} [Fintype σ] [DecidableEq σ] [Fintype Z] [DecidableEq Z]
    (H : Tropical.LocalQuery.WidthParametricPayload.SmallerOutput σ k)
    {letter : σ → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (read : Z → Fin (2 ^ L) → σ) (τ : ℝ)
    (hh : ∀ z, 0 < hullCount (Saturated letter (read z) τ))

/-- A family bounded by an empty state's profile has zero actual load.
Neither validity nor feasibility is needed for this consequence of rank zero. -/
theorem empty_family_load (u : State) (hu : rank u = 0)
    (F : Family Z (Fin (2 ^ L))) (z : Z)
    (hF : F.load z ≤ ParametricShortBase.profile H hL read τ hh u z) : F.load z = 0 := by
  rw [ParametricShortBase.profile_empty H hL read τ hh u hu z] at hF
  exact le_antisymm hF (F.load_nonneg z)

/-- Any original integral-cut interval identifies the promised state profile
with its actual geometric budget, including empty intervals. -/
theorem profile_of_cuts (z : Z)
    (C : IntegralCuts (physicalFamily (Saturated letter (read z) τ) (hh z)))
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ hullCount (Saturated letter (read z) τ)) :
    ParametricShortBase.profile H hL read τ hh (C.cut a, C.cut b) z =
      ReciprocalWeightBudget.budget (ParametricRecursionBudget.coefficient H.coefficient)
        (length (physicalFamily (Saturated letter (read z) τ) (hh z)) a b)
        (potential (physicalFamily (Saturated letter (read z) τ) (hh z)) a b) := by
  have hc := hh z
  have ha : a ≤ hullCount (Saturated letter (read z) τ) := by omega
  have ea : (physicalIntegralCuts (hh z) (not_saturated_leaf hL (read z) τ)).cut a = C.cut a := by
    rw [PaidRetainedHosts.cut_eq_boundary (hh z) _ ha,
      PaidRetainedHosts.cut_eq_boundary (hh z) C ha]
  have eb : (physicalIntegralCuts (hh z) (not_saturated_leaf hL (read z) τ)).cut b = C.cut b := by
    rw [PaidRetainedHosts.cut_eq_boundary (hh z) _ hb,
      PaidRetainedHosts.cut_eq_boundary (hh z) C hb]
  unfold ParametricShortBase.profile
  rw [ParametricShortBase.potential_of_cuts hL read τ hh _ z a b hab hb ea eb]
  congr 1
  exact C.length_eq hab (by omega)

/-- Actual descriptor children have the two original interval profiles.
This is an equality of budgets, not an inference from bounded vector loads. -/
theorem child_profiles (z : Z)
    (C : IntegralCuts (physicalFamily (Saturated letter (read z) τ) (hh z)))
    (a b i : ℕ) (hai : a ≤ i) (hib : i < b)
    (hb : b ≤ hullCount (Saturated letter (read z) τ)) :
    let cs := PaidTermination.childHosts (C.cut a, C.cut b)
      (descriptor (Saturated letter (read z) τ) (hh z) i)
    ParametricShortBase.profile H hL read τ hh cs.1 z =
      ReciprocalWeightBudget.budget (ParametricRecursionBudget.coefficient H.coefficient)
        (length (physicalFamily (Saturated letter (read z) τ) (hh z)) a i)
        (potential (physicalFamily (Saturated letter (read z) τ) (hh z)) a i) ∧
    ParametricShortBase.profile H hL read τ hh cs.2 z =
      ReciprocalWeightBudget.budget (ParametricRecursionBudget.coefficient H.coefficient)
        (length (physicalFamily (Saturated letter (read z) τ) (hh z)) (i + 1) b)
        (potential (physicalFamily (Saturated letter (read z) τ) (hh z)) (i + 1) b) := by
  dsimp only [PaidTermination.childHosts, descriptor]
  rw [← PaidRetainedHosts.cut_eq_boundary (hh z) C (by omega : i ≤ hullCount _),
    ← PaidRetainedHosts.cut_eq_boundary (hh z) C (by omega : i + 1 ≤ hullCount _)]
  exact ⟨profile_of_cuts H hL read τ hh z C a i hai (by omega),
    profile_of_cuts H hL read τ hh z C (i + 1) b (by omega) hb⟩

/-- For each actual primary history the genuine branch-family continuation,
with the publicly decoded paid weights, saves the promised state potential.
The only child assumption is the smaller-state load bound on valid inputs.
In particular no child feasibility or scalar branch-charge inequality is assumed. -/
theorem continuation (u : State) (hu : 16 < rank u) (q : DyadicNode L)
    (hq : ∀ z, WindowHullSearch.Last (Saturated letter (read z) τ) 0 (2 ^ L) q)
    (child : State → Family Z (Fin (2 ^ L)))
    (hchild : ∀ v, rank v < rank u → ∀ z, ParametricShortBase.valid hL read τ hh v z →
      (child v).load z ≤ ParametricShortBase.profile H hL read τ hh v z)
    (r : PublicCellSeeds.Seed (rank u))
    (x : {z // ParametricShortBase.valid hL read τ hh u z}) :
    expect (PublicCellSeeds.weight (PublicCellSeeds.Seed (rank u))) (fun t =>
      (NeighborORRecursion.branchFamily (ParametricShortBase.target H hL read τ hh q) u
        (ParametricTerminationPrimary.branch H τ u (ParametricNonBaseData.primary H hL read τ
      hh u hu q r x))
        (PaidSharedWeights.weights u.1 (rank u)
          (ParametricNonBaseData.primary H hL read τ hh u hu q r x).1.1.1
          (ParametricNonBaseData.auxiliary hL read τ hh u hu q r t x)) child).load x.val) ≤
      ParametricShortBase.profile H hL read τ hh u x.val -
        (ParametricRecursionBudget.coefficient H.coefficient) * ParametricShortBase.potential
      hL read τ hh u x.val /
          (rank u : ℝ) / 10 := by
  classical
  let G := ParametricNonBaseData.host hL read τ hh u hu
  let i := PaidCentralDiscovery.index G hu le_rfl r x
  let p := ParametricNonBaseData.primary H hL read τ hh u hu q r x
  let cs := PaidTermination.childHosts u p.1.1.1
  have hv := ParametricNonBaseData.children_valid H hL read τ hh u hu q r x
  change ParametricShortBase.valid hL read τ hh cs.1 x.val ∧
    ParametricShortBase.valid hL read τ hh cs.2 x.val ∧
    rank cs.1 < rank u ∧ rank cs.2 < rank u at hv
  have hl := hchild cs.1 hv.2.2.1 x.val hv.1
  have hr := hchild cs.2 hv.2.2.2 x.val hv.2.1
  have hi := PaidCentralDiscovery.index_mem G hu le_rfl r x
  have hc := child_profiles H hL read τ hh x.val (G.cuts x) (G.host x).left
    (G.host x).right i hi.1 hi.2 (by
      have := (G.host x).bounded
      have := hh x.val
      omega)
  have hstate := ParametricNonBaseData.host_state hL read τ hh u hu x
  change ((G.cuts x).cut (G.host x).left, (G.cuts x).cut (G.host x).right) = u at hstate
  dsimp only at hc
  rw [hstate] at hc
  change ParametricShortBase.profile H hL read τ hh cs.1 x.val = _ ∧
    ParametricShortBase.profile H hL read τ hh cs.2 x.val = _ at hc
  rw [hc.1] at hl
  rw [hc.2] at hr
  have hs := PaidNonBaseContinuation.saved G hu le_rfl r
    (fun z v => saturationBit τ (v.product letter (read z.val)))
    (fun z v => saturationBit_eq_true _ _) (fun z => saturated_hereditary hL (read z.val) τ)
    (fun z => not_saturated_leaf hL (read z.val) τ) q (fun z => hq z.val) x
    (ParametricRecursionBudget.coefficient_nonneg H.nonneg) (ParametricShortBase.target H hL
      read τ hh q u)
    (ParametricShortBase.target H hL read τ hh q cs.1) (child cs.1) (child cs.2) x.val
    (ParametricTerminationBlocks.terminalBit H τ (ParametricTerminationPrimary.retained H p)) hl hr
  have hp := ParametricShortBase.potential_host hL read τ hh u (by omega) x
  change ParametricShortBase.potential hL read τ hh u x.val = (G.host x).pot at hp
  rw [ParametricShortBase.profile, hp]
  convert hs using 1
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  dsimp only [NeighborORRecursion.branchFamily, ParametricTerminationPrimary.branch]
  split_ifs <;> rfl

end Promised

end MonoidProduct.DyadicNode.ParametricNonBaseContinuation
