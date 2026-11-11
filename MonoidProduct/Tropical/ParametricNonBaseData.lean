import MonoidProduct.Tropical.ParametricPreparationBudget
import MonoidProduct.Tropical.ParametricShortBase
import MonoidProduct.Tropical.ParametricTerminationPrimary
import MonoidProduct.Tropical.PaidSharedWeights
import MonoidProduct.Tropical.ExactHistoryFiniteRange
import MonoidProduct.Tropical.NeighborPromisedSeeds

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Concrete reached histories for the non-base promised physical recursion. -/
namespace MonoidProduct.DyadicNode.ParametricNonBaseData
open QuantumQueryComplexity Tropical Tropical.LocalQuery Tropical.NeighborLocalAlgorithm
open Tropical.NeighborORContinuation Tropical.ExactHistory
open ParametricPaidHistoryFullBlocks PaidPrimaryHistory ParametricTerminationBlocks
variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] {L k : ℕ}
    (H : Tropical.LocalQuery.WidthParametricPayload.SmallerOutput S k)
    {letter : S → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (read : X → Fin (2 ^ L) → S) (τ : ℝ)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (u : State) (hu : 16 < rank u)

/-- Only valid inputs supply original host geometry. -/
noncomputable abbrev host := PaidStatePromises.host
  (fun x => Saturated letter (read x) τ) h
  (fun x => not_saturated_leaf hL (read x) τ) u (by omega : 0 < rank u)

/-- The complete actual primary record at a public central seed. -/
noncomputable def primary (q : DyadicNode L) (r : PublicCellSeeds.Seed (rank u))
    (x : {x // ParametricShortBase.valid hL read τ h u x}) :
      ParametricTerminationPrimary.Record H L :=
  ParametricTerminationPrimary.record H letter τ q u.1 (u.1 + rank u)
    (descriptor (Saturated letter (read x.val) τ) (h x.val)
      (PaidCentralDiscovery.index (host hL read τ h u hu) hu le_rfl r x)) (read x.val)

/-- Fresh auxiliary seeds execute exactly the two gated programs after the primary. -/
noncomputable def auxiliary (q : DyadicNode L)
    (r t : PublicCellSeeds.Seed (rank u))
    (x : {x // ParametricShortBase.valid hL read τ h u x}) : PaidSharedWeights.Labels L :=
 
  let G := host hL read τ h u hu
  let i := PaidCentralDiscovery.index G hu le_rfl r
  PaidSharedWeights.outputs G le_rfl i (PaidCentralDiscovery.index_mem G hu le_rfl r)
    (PaidCentralDiscovery.pivot (lo := u.1) hu le_rfl r)
    (descriptor (Saturated letter (read x.val) τ) (h x.val) (i x))
    (fun v => saturationBit τ (v.product letter (read x.val))) q t

/-- Both children of every actual primary are valid and strictly smaller. -/
theorem children_valid (q : DyadicNode L) (r : PublicCellSeeds.Seed (rank u))
    (x : {x // ParametricShortBase.valid hL read τ h u x}) :
    let cs := childHosts u (primary H hL read τ h u hu q r x).1.1.1
    ParametricShortBase.valid hL read τ h cs.1 x.val ∧
    ParametricShortBase.valid hL read τ h cs.2 x.val ∧
    rank cs.1 < rank u ∧ rank cs.2 < rank u := by
  exact PaidStatePromises.central_children_valid
    (fun x => Saturated letter (read x) τ) h
    (fun x => not_saturated_leaf hL (read x) τ) u hu le_rfl r x _ _ rfl rfl

/-- Independent finite images retain every paid primary and auxiliary output. -/
abbrev Primary (q : DyadicNode L) := FiniteRange.PrimaryLabel (primary H hL read τ h u hu q)

/-- Auxiliary labels are finite without imposing finiteness on real payload matrices. -/
abbrev Auxiliary (q : DyadicNode L) := FiniteRange.AuxiliaryLabel (auxiliary hL read τ h u hu q)

/-- The branch reads only the primary label, before fresh auxiliary randomness. -/
noncomputable def branch (q : DyadicNode L) (a : Primary H hL read τ h u hu q) :=
  ParametricTerminationPrimary.branch H τ u a.val

/-- Every image label has smaller children, even when it arose at another seed. -/
theorem smaller (q : DyadicNode L) (a : Primary H hL read τ h u hu q)
    (l v : State) (ha : branch H hL read τ h u hu q a = some (l, v)) :
    rank l < rank u ∧ rank v < rank u := by
  obtain ⟨⟨r, x⟩, he⟩ := a.property
  have hc := children_valid H hL read τ h u hu q r x
  dsimp only at he hc
  unfold branch ParametricTerminationPrimary.branch at ha
  split_ifs at ha with ht
  have hs := Option.some.inj ha
  rw [← he] at hs
  rw [hs] at hc
  exact hc.2.2

/-- Reached label fibers inherit actual child validity; no global host is assumed. -/
theorem branch_valid (q : DyadicNode L) (r : PublicCellSeeds.Seed (rank u))
    (a : Primary H hL read τ h u hu q) (l v : State)
    (ha : branch H hL read τ h u hu q a = some (l, v))
    (x : {x // ParametricShortBase.valid hL read τ h u x})
    (hx : FiniteRange.primaryLabel (primary H hL read τ h u hu q) r x = a) :
    ParametricShortBase.valid hL read τ h l x.val ∧ ParametricShortBase.valid hL read τ h v
      x.val := by
  have he := congrArg Subtype.val hx
  change primary H hL read τ h u hu q r x = a.val at he
  have hc := children_valid H hL read τ h u hu q r x
  unfold branch ParametricTerminationPrimary.branch at ha
  split_ifs at ha with ht
  have hs := Option.some.inj ha
  rw [← he] at hs
  rw [hs] at hc
  exact ⟨hc.1, hc.2.1⟩

/-- The original chosen host has precisely the public state endpoints. -/
theorem host_state (x : {x // ParametricShortBase.valid hL read τ h u x}) :
    ((host hL read τ h u hu).cuts x |>.cut
      ((host hL read τ h u hu).host x).left,
     (host hL read τ h u hu).cuts x |>.cut
      ((host hL read τ h u hu).host x).right) = u := by
  have hs := PaidStatePromises.interval_spec (fun x => Saturated letter (read x) τ) h
    (fun x => not_saturated_leaf hL (read x) τ) u x
  exact Prod.ext hs.2.2.1 hs.2.2.2

/-- An actual terminal record forces the original physical-path target true. -/
theorem positive (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (r : PublicCellSeeds.Seed (rank u))
    (x : {x // ParametricShortBase.valid hL read τ h u x})
    (ht : ParametricTerminationPrimary.branch H τ u (primary H hL read τ h u hu q r x) = none) :
    ParametricShortBase.target H hL read τ h q u x.val = true := by
  classical
  let G := host hL read τ h u hu
  let i := PaidCentralDiscovery.index G hu le_rfl r x
  have hi := PaidCentralDiscovery.index_mem G hu le_rfl r x
  have hs := host_state hL read τ h u hu x
  have he : (G.cuts x).cut (G.host x).right = u.1 + rank u :=
    PaidRetainedHosts.RetainedHost.right_eq G x
  have hp := ParametricTerminationPrimary.actual_positive H hL τ q (read x.val) (hq x.val)
    (h x.val) (G.cuts x) (G.host x).left (G.host x).right i hi.1 hi.2
    (by have := (G.host x).bounded; have := h x.val; omega)
  rw [hs] at hp
  rw [G.left_eq x, he] at hp
  exact (decide_eq_true_eq).mpr (hp ht)

/-- A negative actual record is exactly the OR of its two original children. -/
theorem erase (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (r : PublicCellSeeds.Seed (rank u))
    (x : {x // ParametricShortBase.valid hL read τ h u x}) (l v : State)
    (ht : ParametricTerminationPrimary.branch H τ u (primary H hL read τ h u hu q r x) =
      some (l, v)) :
    ParametricShortBase.target H hL read τ h q u x.val =
      (ParametricShortBase.target H hL read τ h q l x.val ||
        ParametricShortBase.target H hL read τ h q v x.val) := by
  classical
  let G := host hL read τ h u hu
  let i := PaidCentralDiscovery.index G hu le_rfl r x
  have hi := PaidCentralDiscovery.index_mem G hu le_rfl r x
  have hs := host_state hL read τ h u hu x
  have he : (G.cuts x).cut (G.host x).right = u.1 + rank u :=
    PaidRetainedHosts.RetainedHost.right_eq G x
  have hn : ¬ Tropical.NeighborPrimaryHistory.terminal (vertex H τ) (edge H τ)
      (ParametricTerminationPrimary.retained H (primary H hL read τ h u hu q r x)) := by
    intro hn
    have hz := (ParametricTerminationPrimary.branch_none_iff H τ u _).mpr hn
    rw [ht] at hz
    contradiction
  have hp := ParametricTerminationPrimary.actual_erase H hL τ q (read x.val) (hq x.val)
    (h x.val) (G.cuts x) (G.host x).left (G.host x).right i hi.1 hi.2
    (by have := (G.host x).bounded; have := h x.val; omega)
  rw [hs] at hp
  rw [G.left_eq x, he] at hp
  have hp := hp hn
  have hc := ParametricTerminationPrimary.branch_negative H τ u _ hn
  rw [ht] at hc
  have hc := (Option.some.inj hc).symm
  change childHosts u (descriptor (Saturated letter (read x.val) τ) (h x.val) i) =
    (l, v) at hc
  rw [hc] at hp
  apply Bool.eq_iff_iff.mpr
  simpa only [ParametricShortBase.target, decide_eq_true_eq, Bool.or_eq_true, G, host,
    PaidStatePromises.host] using hp

/-- On every terminal primary-label fiber the parent Boolean is constant. -/
theorem terminal (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (r : PublicCellSeeds.Seed (rank u)) (a : Primary H hL read τ h u hu q)
    (ha : branch H hL read τ h u hu q a = none)
    (x y : {x // ParametricShortBase.valid hL read τ h u x})
    (hx : FiniteRange.primaryLabel (primary H hL read τ h u hu q) r x = a)
    (hy : FiniteRange.primaryLabel (primary H hL read τ h u hu q) r y = a) :
    ParametricShortBase.target H hL read τ h q u x.val = ParametricShortBase.target H hL read τ
      h q u y.val := by
  have ex := congrArg Subtype.val hx
  change primary H hL read τ h u hu q r x = a.val at ex
  have ey := congrArg Subtype.val hy
  change primary H hL read τ h u hu q r y = a.val at ey
  exact (positive H hL read τ h u hu q hq r x (by simpa only [branch, ← ex] using ha)).trans
    (positive H hL read τ h u hu q hq r y (by simpa only [branch, ← ey] using ha)).symm

/-- Every nonterminal reached primary label has the original child OR semantics. -/
theorem decomposition (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (r : PublicCellSeeds.Seed (rank u)) (a : Primary H hL read τ h u hu q)
    (l v : State) (ha : branch H hL read τ h u hu q a = some (l, v))
    (x : {x // ParametricShortBase.valid hL read τ h u x})
    (hx : FiniteRange.primaryLabel (primary H hL read τ h u hu q) r x = a) :
    ParametricShortBase.target H hL read τ h q u x.val =
      (ParametricShortBase.target H hL read τ h q l x.val ||
        ParametricShortBase.target H hL read τ h q v x.val) := by
  have ex := congrArg Subtype.val hx
  change primary H hL read τ h u hu q r x = a.val at ex
  exact erase H hL read τ h u hu q hq r x l v (by simpa only [branch, ← ex] using ha)

private theorem redecide {I S X A : Type} [Fintype I] [DecidableEq S] [Fintype X]
    {d e : DecidableEq A} {read : X → I → S} {f : X → A}
    {support : X → Set I} {cost : X → ℝ}
    (h : @HasSupportedProfile I S X A _ _ _ d read f support cost) :
    @HasSupportedProfile I S X A _ _ _ e read f support cost := by
  cases Subsingleton.elim d e
  exact h

open Classical in
/-- The independently recoded histories preserve the exact paid factor and load. -/
theorem history (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (r t : PublicCellSeeds.Seed (rank u)) :
    HasProfile (fun x : {x // ParametricShortBase.valid hL read τ h u x} => read x.val)
      (fun x => (FiniteRange.primaryLabel (primary H hL read τ h u hu q) r x,
        FiniteRange.auxiliaryLabel (auxiliary hL read τ h u hu q) r t x))
      (fun x => ParametricPaidHistoryFullPreparation.primaryCost H (host hL read τ h u hu) hu
      le_rfl r x +
        ParametricPaidHistoryFullPreparation.auxiliaryCost H (host hL read τ h u hu) hu le_rfl
      r t x) := by
  classical
  have hp := (redecide (ParametricPaidHistoryFullPreparation.supported H hL
    (fun x : {x // ParametricShortBase.valid hL read τ h u x} => read x.val) τ q
    (fun x => hq x.val) (fun x => h x.val) (host hL read τ h u hu)
    hu le_rfl r t)).hasProfile
  change HasProfile _ (fun x => (primary H hL read τ h u hu q r x,
    auxiliary hL read τ h u hu q r t x)) _ at hp
  apply hp.ofKer
  intro x y
  exact (FiniteRange.joint_eq_iff _ _ r r t t x y).symm

open scoped BigOperators in
/-- The complete paid preparation fits the same actual original-host saving. -/
theorem preparation (x : {x // ParametricShortBase.valid hL read τ h u x}) :
    (∑ r : PublicCellSeeds.Seed (rank u), PublicCellSeeds.weight _ r *
      (ParametricPaidHistoryFullPreparation.primaryCost H (host hL read τ h u hu) hu le_rfl r x +
        ∑ t : PublicCellSeeds.Seed (rank u), PublicCellSeeds.weight _ t *
          ParametricPaidHistoryFullPreparation.auxiliaryCost H (host hL read τ h u hu) hu
      le_rfl r t x)) ≤
    ∑ r : PublicCellSeeds.Seed (rank u), PublicCellSeeds.weight _ r *
      ((ParametricRecursionBudget.coefficient H.coefficient) * ParametricShortBase.potential hL
      read τ h u x.val /
        (rank u : ℝ) / 10) := by
  classical
  have hp := ParametricPreparationBudget.preparation_paid H (host hL read τ h u hu) hu le_rfl x
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    PublicCellSeeds.weight_sum, one_mul] at hp
  rw [← Finset.sum_mul, PublicCellSeeds.weight_sum, one_mul]
  rw [ParametricShortBase.potential_host hL read τ h u (by omega) x]
  simpa only [mul_add, Finset.sum_add_distrib] using hp

end MonoidProduct.DyadicNode.ParametricNonBaseData
