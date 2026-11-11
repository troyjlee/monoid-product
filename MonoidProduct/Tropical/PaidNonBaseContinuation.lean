import MonoidProduct.Tropical.PaidNonBaseData
import MonoidProduct.Tropical.PaidSharedWeights
import MonoidProduct.Tropical.PaidShortBase
import MonoidProduct.Tropical.NeighborContinuationCases

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Actual paid conditional continuation, including empty original children. -/
namespace MonoidProduct.DyadicNode.PaidNonBaseContinuation
open Tropical Tropical.NeighborBlockGeometry Tropical.NeighborORContinuation
open Tropical.NeighborORPreparation
open PaidAuxiliaryCalls PaidPrimaryHistory
open MonoidProduct.ColoredInversion MonoidProduct.ColoredInversion.StochasticWeights
open scoped BigOperators

variable {L N lo m : ℕ} {X : Type} {S : X → DyadicNode L → Prop}
  {h : ∀ x, 0 < hullCount (S x)}

/-- Both public child lengths equal original geometric lengths, including zero
length children. No nonempty-child assumption is needed for this identity. -/
theorem lengths_actual (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N) (x : X) :
    PaidSharedWeights.lengths lo m (descriptor (S x) (h x)
      (PaidCentralDiscovery.index G hm hN r x)) =
    ![length (physicalFamily (S x) (h x)) (G.host x).left
        (PaidCentralDiscovery.index G hm hN r x),
      length (physicalFamily (S x) (h x)) (PaidCentralDiscovery.index G hm hN r x + 1)
        (G.host x).right] := by
  have hi := PaidCentralDiscovery.index_mem G hm hN r x
  have hb := (G.host x).bounded
  have hc := h x
  have he₁ := PaidRetainedHosts.cut_eq_boundary (h x) (G.cuts x)
    (show PaidCentralDiscovery.index G hm hN r x ≤ hullCount (S x) by omega)
  have he₂ := PaidRetainedHosts.cut_eq_boundary (h x) (G.cuts x)
    (show PaidCentralDiscovery.index G hm hN r x + 1 ≤ hullCount (S x) by omega)
  funext j
  fin_cases j
  · change ((_ - lo : ℕ) : ℝ) = length _ _ _
    rw [← (G.cuts x).length_eq hi.1 (by omega), G.left_eq x, he₁]
    rfl
  · change ((lo + m - _ : ℕ) : ℝ) = length _ _ _
    rw [← (G.cuts x).length_eq (by omega : PaidCentralDiscovery.index G hm hN r x + 1 ≤ _) hb,
      PaidRetainedHosts.RetainedHost.right_eq G x, he₂]
    rfl

/-- Unit fallback weights never charge more than the sum of the two actual
child loads, irrespective of Boolean feasibility or the positive selector. -/
theorem unit_load_le {Y I : Type} [Fintype I] (f g : Y → Bool)
    (left right : Family Y I) (y : Y) :
    (continuation f g 1 1 left right).load y ≤ left.load y + right.load y := by
  cases hf : f y
  · rw [continuation_negative_load _ _ (by norm_num) (by norm_num) _ _ _ hf]
    simp
  · rw [continuation_positive_load _ _ (by norm_num) (by norm_num) _ _ _ hf]
    cases hg : g y <;> simp <;>
      linarith [left.load_nonneg y, right.load_nonneg y]

/-- Conditional on the primary seed, every actual paid continuation saves the
original potential budget. The terminal flag and both families are fixed before
the auxiliary seed. Empty children have zero load by their zero budget alone;
no feasibility or supplied scalar-saving premise is used. -/
theorem saved {Y I : Type} [Finite Y] [Fintype I]
    (G : RetainedHost S h lo m) (hm : 16 < m) (hN : m ≤ N)
    (r : PublicCellSeeds.Seed N)
    (test : X → DyadicNode L → Bool) (hexact : ∀ x u, test x u = true ↔ S x u)
    (hmono : ∀ x, Hereditary (S x)) (hleaf : ∀ x u, u.height = 0 → ¬ S x u)
    (q : DyadicNode L) (hq : ∀ x, WindowHullSearch.Last (S x) 0 (2 ^ L) q)
    (x : X) {B : ℝ} (hB : 0 ≤ B) (f g : Y → Bool)
    (left right : Family Y I) (y : Y) (terminal : Bool)
    (hleft : left.load y ≤ ReciprocalWeightBudget.budget B
      (length (physicalFamily (S x) (h x)) (G.host x).left (PaidCentralDiscovery.index G hm hN r x))
      (potential (physicalFamily (S x) (h x)) (G.host x).left
        (PaidCentralDiscovery.index G hm hN r x)))
    (hright : right.load y ≤ ReciprocalWeightBudget.budget B
      (length (physicalFamily (S x) (h x))
        (PaidCentralDiscovery.index G hm hN r x + 1) (G.host x).right)
      (potential (physicalFamily (S x) (h x))
        (PaidCentralDiscovery.index G hm hN r x + 1) (G.host x).right)) :
    let i := PaidCentralDiscovery.index G hm hN r
    let d := descriptor (S x) (h x) (i x)
    let c := PaidCentralDiscovery.pivot (lo := lo) hm hN r
    expect (PublicCellSeeds.weight (PublicCellSeeds.Seed N)) (fun t =>
      (if terminal then (zeroFamily : Family Y I) else
        continuation f g
          (PaidSharedWeights.weights lo m d
            (PaidSharedWeights.outputs G hN i (PaidCentralDiscovery.index_mem G hm hN r)
              c d (test x) q t) 0)
          (PaidSharedWeights.weights lo m d
            (PaidSharedWeights.outputs G hN i (PaidCentralDiscovery.index_mem G hm hN r)
              c d (test x) q t) 1) left right).load y) ≤
      ReciprocalWeightBudget.budget B (m : ℝ) (G.host x).pot -
        B * (G.host x).pot / (m : ℝ) / 10 := by
  classical
  let := Fintype.ofFinite Y
  let i := PaidCentralDiscovery.index G hm hN r x
  have hi := PaidCentralDiscovery.index_mem G hm hN r x
  change (G.host x).left ≤ i ∧ i < (G.host x).right at hi
  have hb := (G.host x).bounded
  have mass_eq : length (physicalFamily (S x) (h x))
      (G.host x).left (G.host x).right = (m : ℝ) := by
    rw [← (G.cuts x).length_eq (G.host x).ordered hb, G.length_eq x]
  have nonneg : 0 ≤ ReciprocalWeightBudget.budget B (m : ℝ) (G.host x).pot -
      B * (G.host x).pot / (m : ℝ) / 10 := by
    have hh := NeighborContinuationCases.terminal_load (F := physicalFamily (S x) (h x))
      (I := I) (by omega : (G.host x).left < (G.host x).right) hb hB y
    simpa only [zeroFamily_load, mass_eq, NeighborAuxiliaryLedger.Host.pot] using hh
  dsimp only
  cases ht : terminal
  · simp only [Bool.false_eq_true, ite_false]
    by_cases hl : (G.host x).left < i
    · by_cases hr : i + 1 < (G.host x).right
      · simp_rw [PaidSharedWeights.weights_reached G hm hN r test hexact hmono hleaf q hq x hl hr]
        exact PaidGatedContinuation.two_child_saved G hm hN r test hexact hmono hleaf q hq x hl hr
          hB f g left right y hleft hright
      · have he : PaidCentralDiscovery.index G hm hN r x + 1 = (G.host x).right := by omega
        have hz : right.load y = 0 := by
          apply le_antisymm _ (right.load_nonneg y)
          simpa [he, ReciprocalWeightBudget.budget] using hright
        have hs := NeighborContinuationCases.left_single_load (G.cuts x) (G.host x).ordered hb
          (PaidCentralDiscovery.cell G hm hN r x) (PaidCentralDiscovery.cell_central G hm hN r x)
          he hB left y hleft
        have hs' : left.load y ≤ _ := hs
        rw [mass_eq] at hs'
        have hfall : ¬ ∀ k, 0 < PaidSharedWeights.lengths lo m
            (descriptor (S x) (h x) i) k := by
          rw [lengths_actual G hm hN r x]
          intro hp
          have hh := hp 1
          simp [he] at hh
        dsimp only [i] at hfall
        simp_rw [PaidSharedWeights.weights, ite_eq_right hfall]
        apply le_trans (Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (unit_load_le f g left right y)
            (PublicCellSeeds.weight_nonneg _ t))
        simpa only [hz, add_zero, ← Finset.sum_mul, PublicCellSeeds.weight_sum, one_mul,
          NeighborAuxiliaryLedger.Host.pot]
          using hs'
    · have he : PaidCentralDiscovery.index G hm hN r x = (G.host x).left := by omega
      have hz : left.load y = 0 := by
        apply le_antisymm _ (left.load_nonneg y)
        simpa [he, ReciprocalWeightBudget.budget] using hleft
      have hs := NeighborContinuationCases.right_single_load (G.cuts x) (G.host x).ordered hb
        (PaidCentralDiscovery.cell G hm hN r x) (PaidCentralDiscovery.cell_central G hm hN r x)
        he hB right y (by simpa [he] using hright)
      rw [mass_eq] at hs
      have hfall : ¬ ∀ k, 0 < PaidSharedWeights.lengths lo m
          (descriptor (S x) (h x) i) k := by
        rw [lengths_actual G hm hN r x]
        intro hp
        have hh := hp 0
        simp [he] at hh
      dsimp only [i] at hfall
      simp_rw [PaidSharedWeights.weights, ite_eq_right hfall]
      apply le_trans (Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (unit_load_le f g left right y)
          (PublicCellSeeds.weight_nonneg _ t))
      simpa only [hz, zero_add, ← Finset.sum_mul, PublicCellSeeds.weight_sum, one_mul,
          NeighborAuxiliaryLedger.Host.pot]
        using hs
  · simpa [zeroFamily_load, expect] using nonneg

section Promised
open Tropical.LocalQuery Tropical.NeighborLocalAlgorithm
variable {σ Z : Type} [Fintype σ] [DecidableEq σ] [Fintype Z] [DecidableEq Z]
    {letter : σ → TMat 4} (hL : ∀ a, IsPure (letter a))
    (read : Z → Fin (2 ^ L) → σ) (τ : ℝ)
    (hh : ∀ z, 0 < hullCount (Saturated letter (read z) τ))

/-- A family bounded by an empty state's profile has zero actual load.
Neither validity nor feasibility is needed for this consequence of rank zero. -/
theorem empty_family_load (u : State) (hu : rank u = 0)
    (F : Family Z (Fin (2 ^ L))) (z : Z)
    (hF : F.load z ≤ PaidShortBase.profile hL read τ hh u z) : F.load z = 0 := by
  rw [PaidShortBase.profile_empty hL read τ hh u hu z] at hF
  exact le_antisymm hF (F.load_nonneg z)

/-- Any original integral-cut interval identifies the promised state profile
with its actual geometric budget, including empty intervals. -/
theorem profile_of_cuts (z : Z)
    (C : IntegralCuts (physicalFamily (Saturated letter (read z) τ) (hh z)))
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ hullCount (Saturated letter (read z) τ)) :
    PaidShortBase.profile hL read τ hh (C.cut a, C.cut b) z =
      ReciprocalWeightBudget.budget PaidRecursionBudget.coefficient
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
  unfold PaidShortBase.profile
  rw [PaidShortBase.potential_of_cuts hL read τ hh _ z a b hab hb ea eb]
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
    PaidShortBase.profile hL read τ hh cs.1 z =
      ReciprocalWeightBudget.budget PaidRecursionBudget.coefficient
        (length (physicalFamily (Saturated letter (read z) τ) (hh z)) a i)
        (potential (physicalFamily (Saturated letter (read z) τ) (hh z)) a i) ∧
    PaidShortBase.profile hL read τ hh cs.2 z =
      ReciprocalWeightBudget.budget PaidRecursionBudget.coefficient
        (length (physicalFamily (Saturated letter (read z) τ) (hh z)) (i + 1) b)
        (potential (physicalFamily (Saturated letter (read z) τ) (hh z)) (i + 1) b) := by
  dsimp only [PaidTermination.childHosts, descriptor]
  rw [← PaidRetainedHosts.cut_eq_boundary (hh z) C (by omega : i ≤ hullCount _),
    ← PaidRetainedHosts.cut_eq_boundary (hh z) C (by omega : i + 1 ≤ hullCount _)]
  exact ⟨profile_of_cuts hL read τ hh z C a i hai (by omega),
    profile_of_cuts hL read τ hh z C (i + 1) b (by omega) hb⟩

/-- For each actual primary history the genuine branch-family continuation,
with the publicly decoded paid weights, saves the promised state potential.
The only child assumption is the smaller-state load bound on valid inputs.
In particular no child feasibility or scalar branch-charge inequality is assumed. -/
theorem continuation (u : State) (hu : 16 < rank u) (q : DyadicNode L)
    (hq : ∀ z, WindowHullSearch.Last (Saturated letter (read z) τ) 0 (2 ^ L) q)
    (child : State → Family Z (Fin (2 ^ L)))
    (hchild : ∀ v, rank v < rank u → ∀ z, PaidShortBase.valid hL read τ hh v z →
      (child v).load z ≤ PaidShortBase.profile hL read τ hh v z)
    (r : PublicCellSeeds.Seed (rank u))
    (x : {z // PaidShortBase.valid hL read τ hh u z}) :
    expect (PublicCellSeeds.weight (PublicCellSeeds.Seed (rank u))) (fun t =>
      (NeighborORRecursion.branchFamily (PaidShortBase.target hL read τ hh q) u
        (PaidPrimaryTermination.branch τ u (PaidNonBaseData.primary hL read τ hh u hu q r x))
        (PaidSharedWeights.weights u.1 (rank u)
          (PaidNonBaseData.primary hL read τ hh u hu q r x).1.1.1
          (PaidNonBaseData.auxiliary hL read τ hh u hu q r t x)) child).load x.val) ≤
      PaidShortBase.profile hL read τ hh u x.val -
        PaidRecursionBudget.coefficient * PaidShortBase.potential hL read τ hh u x.val /
          (rank u : ℝ) / 10 := by
  classical
  let G := PaidNonBaseData.host hL read τ hh u hu
  let i := PaidCentralDiscovery.index G hu le_rfl r x
  let p := PaidNonBaseData.primary hL read τ hh u hu q r x
  let cs := PaidTermination.childHosts u p.1.1.1
  have hv := PaidNonBaseData.children_valid hL read τ hh u hu q r x
  change PaidShortBase.valid hL read τ hh cs.1 x.val ∧
    PaidShortBase.valid hL read τ hh cs.2 x.val ∧
    rank cs.1 < rank u ∧ rank cs.2 < rank u at hv
  have hl := hchild cs.1 hv.2.2.1 x.val hv.1
  have hr := hchild cs.2 hv.2.2.2 x.val hv.2.1
  have hi := PaidCentralDiscovery.index_mem G hu le_rfl r x
  have hc := child_profiles hL read τ hh x.val (G.cuts x) (G.host x).left
    (G.host x).right i hi.1 hi.2 (by
      have := (G.host x).bounded
      have := hh x.val
      omega)
  have hstate := PaidNonBaseData.host_state hL read τ hh u hu x
  change ((G.cuts x).cut (G.host x).left, (G.cuts x).cut (G.host x).right) = u at hstate
  dsimp only at hc
  rw [hstate] at hc
  change PaidShortBase.profile hL read τ hh cs.1 x.val = _ ∧
    PaidShortBase.profile hL read τ hh cs.2 x.val = _ at hc
  rw [hc.1] at hl
  rw [hc.2] at hr
  have hs := saved G hu le_rfl r
    (fun z v => saturationBit τ (v.product letter (read z.val)))
    (fun z v => saturationBit_eq_true _ _) (fun z => saturated_hereditary hL (read z.val) τ)
    (fun z => not_saturated_leaf hL (read z.val) τ) q (fun z => hq z.val) x
    PaidRecursionBudget.coefficient_nonneg (PaidShortBase.target hL read τ hh q u)
    (PaidShortBase.target hL read τ hh q cs.1) (child cs.1) (child cs.2) x.val
    (PaidTermination.terminalBit τ (PaidPrimaryTermination.retained p)) hl hr
  have hp := PaidShortBase.potential_host hL read τ hh u (by omega) x
  change PaidShortBase.potential hL read τ hh u x.val = (G.host x).pot at hp
  rw [PaidShortBase.profile, hp]
  convert hs using 1
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  dsimp only [NeighborORRecursion.branchFamily, PaidPrimaryTermination.branch]
  split_ifs <;> rfl

end Promised

end MonoidProduct.DyadicNode.PaidNonBaseContinuation
