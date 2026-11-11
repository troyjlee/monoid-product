import MonoidProduct.Tropical.NeighborAuxiliaryLedger
import MonoidProduct.Tropical.PublicCellSeeds

set_option linter.style.header false

/-!
# Actual auxiliary cells from a common public seed

All bounded original child hosts use one input-independent finite law. Equal
length children may use the same cell coordinate: only the proved marginals are
needed for the reciprocal saving. Exact-history implementation of locating these
cells remains separate from this sampling and scalar-load calculation.
-/
namespace MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds
open PhysicalBlocks NeighborBlockGeometry NeighborAuxiliaryLedger
open MonoidProduct.ColoredInversion MonoidProduct.ColoredInversion.StochasticWeights
open NeighborORContinuation
open scoped BigOperators

variable {n N : ℕ} {F : HullFamily n} {C : IntegralCuts F}

/-- The actual containing-block observation from the public seed coordinate
selected by this original host's length. -/
noncomputable def observe (H : Host C) (hN : C.cut H.right - C.cut H.left ≤ N)
    (r : PublicCellSeeds.Seed N) : ℝ :=
  H.sample (PublicCellSeeds.cell r _ H.nonempty hN)

/-- Every public-seed observation is in the unit interval. -/
theorem observe_range (H : Host C) (hN : C.cut H.right - C.cut H.left ≤ N)
    (r : PublicCellSeeds.Seed N) : 0 ≤ observe H hN r ∧ observe H hN r ≤ 1 :=
  H.range _

/-- Any paid cell statistic has exactly its actual uniform cell expectation
under the same public law, even when the host is chosen by a fixed input. -/
theorem host_marginal (H : Host C) (hN : C.cut H.right - C.cut H.left ≤ N)
    (v : H.Cell → ℝ) :
    (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
      v (PublicCellSeeds.cell r _ H.nonempty hN)) = ∑ p, H.weight p * v p := by
  rw [PublicCellSeeds.cell_mean, Host.weight, NeighborSampling.uniformWeight_sum]

/-- Exact first moment under the common public law. -/
theorem observe_mean (H : Host C) (hN : C.cut H.right - C.cut H.left ≤ N) :
    expect (PublicCellSeeds.weight (PublicCellSeeds.Seed N)) (observe H hN) =
      H.pot / (H.mass * Real.sqrt H.mass) :=
  (host_marginal H hN H.sample).trans H.mean

/-- Second moment under that same common public law. -/
theorem observe_second (H : Host C) (hN : C.cut H.right - C.cut H.left ≤ N) :
    expect (PublicCellSeeds.weight (PublicCellSeeds.Seed N))
      (fun r => observe H hN r ^ 2) ≤ H.pot / (H.mass * Real.sqrt H.mass) :=
  (host_marginal H hN (fun p => H.sample p ^ 2)).trans_le H.second

/-- Actual locator charges retain their expected potential-per-length bound
under a public seed, rather than an input-dependent probability space. -/
theorem locator_load (H : Host C) (hN : C.cut H.right - C.cut H.left ≤ N)
    (load : H.Cell → ℝ) {c : ℝ}
    (hload : ∀ p, load p ≤ c * Real.sqrt
      (NeighborSampling.cellMass (C.block H.ordered H.bounded)
        (C.block H.ordered H.bounded p))) :
    (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
      load (PublicCellSeeds.cell r _ H.nonempty hN)) ≤ c * H.pot / H.mass := by
  rw [host_marginal]
  exact H.locator_load load hload

variable (H K : Host C)
  (hH : C.cut H.right - C.cut H.left ≤ N)
  (hK : C.cut K.right - C.cut K.left ≤ N)

/-- The combined paid auxiliary locator load under the same public seed is
bounded by the sum of the two original potential-per-length charges. -/
theorem pair_locator_load (left : H.Cell → ℝ) (right : K.Cell → ℝ) {c : ℝ}
    (hl : ∀ p, left p ≤ c * Real.sqrt
      (NeighborSampling.cellMass (C.block H.ordered H.bounded)
        (C.block H.ordered H.bounded p)))
    (hr : ∀ p, right p ≤ c * Real.sqrt
      (NeighborSampling.cellMass (C.block K.ordered K.bounded)
        (C.block K.ordered K.bounded p))) :
    (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
      (left (PublicCellSeeds.cell r _ H.nonempty hH) +
        right (PublicCellSeeds.cell r _ K.nonempty hK))) ≤
      c * H.pot / H.mass + c * K.pot / K.mass := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  exact add_le_add (locator_load H hH left hl) (locator_load K hK right hr)

/-- Two possibly correlated actual observations from one public seed. -/
noncomputable def observations (r : PublicCellSeeds.Seed N) : Fin 2 → ℝ :=
  ![observe H hH r, observe K hK r]

/-- The two-coordinate common-seed law has the exact physical first moments. -/
theorem observations_mean (j : Fin 2) :
    expect (PublicCellSeeds.weight (PublicCellSeeds.Seed N))
      (fun r => observations H K hH hK r j) =
        physicalF ![H.mass, K.mass] ![H.pot, K.pot] j := by
  fin_cases j
  · exact observe_mean H hH
  · exact observe_mean K hK

/-- The same common-seed law has both required second moments. -/
theorem observations_second (j : Fin 2) :
    expect (PublicCellSeeds.weight (PublicCellSeeds.Seed N))
      (fun r => observations H K hH hK r j ^ 2) ≤
        physicalF ![H.mass, K.mass] ![H.pot, K.pot] j := by
  fin_cases j
  · exact observe_second H hH
  · exact observe_second K hK

/-- The continuation ledger under one public input-independent seed law.
Children and the positive selector are fixed before the auxiliary seed varies;
there is no independence assumption, no abstract moment hypothesis, and no
assumed continuation-saving ledger. -/
theorem continuation_saved {X I : Type} [Finite X] [Fintype I]
    {L d P B : ℝ} (e : ReciprocalWeightBudget.Erasure L d P)
    (hlen : e.lengths = ![H.mass, K.mass])
    (hpot : e.potentials = ![H.pot, K.pot])
    (hB : 0 ≤ B) (hq : ∀ j, 1 / 4 ≤ physicalQ e.lengths j)
    (f g : X → Bool) (left right : Family X I) (x : X)
    (hl : left.load x ≤ physicalChildProfile B e.lengths e.potentials 0)
    (hr : right.load x ≤ physicalChildProfile B e.lengths e.potentials 1) :
    expect (PublicCellSeeds.weight (PublicCellSeeds.Seed N)) (fun r =>
      (continuation f g
        (gamma (physicalQ e.lengths) (observations H K hH hK r) 0)
        (gamma (physicalQ e.lengths) (observations H K hH hK r) 1) left right).load x) ≤
      ReciprocalWeightBudget.budget B L P - B * P / L / 10 := by
  let := Fintype.ofFinite X
  apply NeighborORRecursion.small_continuation_expected_load e hB hq
    (PublicCellSeeds.weight _) (observations H K hH hK)
    (PublicCellSeeds.weight_nonneg _) (PublicCellSeeds.weight_sum _) _ _ _
    f g left right x hl hr
  · intro r j
    fin_cases j
    · exact observe_range H hH r
    · exact observe_range K hK r
  · intro j; rw [hlen, hpot]; exact observations_mean H K hH hK j
  · intro j; rw [hlen, hpot]; exact observations_second H K hH hK j

/-- A literal sampled central erasure instantiates the continuation saving on
one public seed space. Only the public ambient length bounds are additional. -/
theorem sampled_continuation_saved {X I : Type} [Finite X] [Fintype I]
    (C : IntegralCuts F) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1)
    (p : Fin (C.cut b - C.cut a)) (hp : CentralPivot (C.cut b - C.cut a) p)
    (hl : a < (C.block hab hb p).val) (hr : (C.block hab hb p).val + 1 < b)
    (hd : 8 * F.mass (C.block hab hb p).val ≤ length F a b)
    (hH : C.cut (C.block hab hb p).val - C.cut a ≤ N)
    (hK : C.cut b - C.cut ((C.block hab hb p).val + 1) ≤ N)
    {B : ℝ} (hB : 0 ≤ B) (f g : X → Bool) (left right : Family X I) (x : X)
    (hleft : left.load x ≤ physicalChildProfile B
      (C.sampledErasure hab hb p hp hl hr).lengths
      (C.sampledErasure hab hb p hp hl hr).potentials 0)
    (hright : right.load x ≤ physicalChildProfile B
      (C.sampledErasure hab hb p hp hl hr).lengths
      (C.sampledErasure hab hb p hp hl hr).potentials 1) :
    let H := leftHost C hab hb p hl
    let K := rightHost C hab hb p hr
    let e := C.sampledErasure hab hb p hp hl hr
    expect (PublicCellSeeds.weight (PublicCellSeeds.Seed N)) (fun s => (continuation f g
      (gamma (physicalQ e.lengths) (observations H K hH hK s) 0)
      (gamma (physicalQ e.lengths) (observations H K hH hK s) 1) left right).load x) ≤
      ReciprocalWeightBudget.budget B (length F a b) (potential F a b) -
        B * potential F a b / length F a b / 10 := by
  exact continuation_saved (leftHost C hab hb p hl) (rightHost C hab hb p hr)
    hH hK (C.sampledErasure hab hb p hp hl hr) rfl rfl hB
    (sampled_balance C hab hb p hp hl hr hd) f g left right x hleft hright

end MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds
