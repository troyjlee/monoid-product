import MonoidProduct.Tropical.ParametricNonBaseRecursion

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Physical-path recursion and its root envelope
The state budget uses actual original-block potential. No invalid-input geometry
or query to test state validity is added by its uniform envelope.
-/
namespace MonoidProduct.DyadicNode.ParametricRecursiveProfile
open QuantumQueryComplexity Tropical Tropical.LocalQuery Tropical.NeighborLocalAlgorithm
open Tropical.NeighborORContinuation Tropical.NeighborORPreparation Tropical.ExactHistory

variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] {L k : ℕ}
    (H : Tropical.LocalQuery.WidthParametricPayload.SmallerOutput S k)
    {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))

/-- Actual original-block potential is nonnegative. Off-promise potential is
zero, without asserting any off-promise Boolean feasibility. -/
theorem potential_nonneg (u : State) (x : X) :
    0 ≤ ParametricShortBase.potential hL read τ h u x := by
  classical
  unfold ParametricShortBase.potential
  split_ifs with hx
  · have hs := PaidStatePromises.interval_spec (fun x => Saturated letter (read x) τ) h
      (fun x => not_saturated_leaf hL (read x) τ) u ⟨x, hx⟩
    dsimp only at hs
    exact (NeighborBlockGeometry.potential_bounds _ hs.1 (by
      have := h x
      omega)).1
  · exact le_rfl

/-- Every state budget is bounded by the same square-root physical-rank
coefficient, independently of its number of original hidden blocks. -/
theorem profile_le_root (u : State) (x : X) :
    ParametricShortBase.profile H hL read τ h u x ≤
      40947200000 * H.coefficient * Real.sqrt (rank u : ℝ) :=
  ParametricRecursionBudget.budget_le_root H.nonneg (Nat.cast_nonneg _) (potential_nonneg hL
      read τ h u x)

open Classical in
/-- Actual finite families solve every original-cut promised state. Short states
use the paid cell enumeration, and larger states use the concrete paid local
recursion. No child-factor or continuation-budget premise remains. -/
theorem state_family (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (u : State) :
    ∃ F : Family X (Fin (2 ^ L)),
      F.FeasibleOn read (ParametricShortBase.valid hL read τ h u)
        (ParametricShortBase.target H hL read τ h q u) ∧
      ∀ x, ParametricShortBase.valid hL read τ h u x →
        F.load x ≤ ParametricShortBase.profile H hL read τ h u x := by
  classical
  apply NeighborORPromised.family_exists read (ParametricShortBase.valid hL read τ h)
    (ParametricShortBase.target H hL read τ h q) rank (ParametricShortBase.profile H hL read τ h)
    (fun u => rank u ≤ 16)
  · exact fun u hu => ParametricShortBase.base_family H hL read τ h q hq u hu
  · intro v hv
    have hv' : 16 < rank v := by omega
    exact ⟨PublicCellSeeds.Seed (rank v) × PublicCellSeeds.Seed (rank v),
      ParametricNonBaseData.Primary H hL read τ h v hv' q,
      ParametricNonBaseData.Auxiliary hL read τ h v hv' q,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨ParametricNonBaseRecursion.localData H hL read τ h v hv' q hq⟩⟩

open Classical in
/-- The complete promised rank recursion gives an actual square-root profile
for the physical-path root. The globally retained last hull remains an explicit
promise, to be discharged on the paid root-preparation fibers. -/
theorem root_profile (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q) :
    HasProfile read (ParametricShortBase.target H hL read τ h q (0, 2 ^ L))
      (fun _ => 40947200000 * H.coefficient *
        Real.sqrt ((2 ^ L : ℕ) : ℝ)) := by
  classical
  obtain ⟨F, hF, hload⟩ := state_family H hL read τ h q hq (0, 2 ^ L)
  have hv (x : X) : ParametricShortBase.valid hL read τ h (0, 2 ^ L) x :=
    PaidStatePromises.root_valid (fun x => Saturated letter (read x) τ) h
      (fun x => not_saturated_leaf hL (read x) τ) x
  have hp := NeighborORRecursion.hasProfile_of_family F read
    (ParametricShortBase.target H hL read τ h q (0, 2 ^ L))
    (fun x y _ _ hx hy => hF x y (hv x) (hv y) hx hy)
    (fun x => hload x (hv x))
  apply hp.mono
  intro x
  simpa only [rank, Nat.sub_zero] using (profile_le_root H hL read τ h (0, 2 ^ L) x)

end MonoidProduct.DyadicNode.ParametricRecursiveProfile
