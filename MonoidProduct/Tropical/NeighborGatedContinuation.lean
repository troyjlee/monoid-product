import MonoidProduct.Tropical.NeighborContinuationCases

set_option linter.style.header false

/-! # Reciprocal continuation with no large-erasure auxiliary queries

Small erasures use genuine paid-cell observations. Large erasures may use the
public constant zero: their pointwise saving requires no moment hypothesis.
This matches a preparation schedule that skips unnecessary auxiliary queries.
The positive child is always selected before the auxiliary seed varies.
-/
namespace MonoidProduct.Tropical.NeighborGatedContinuation
open PhysicalBlocks NeighborBlockGeometry NeighborAuxiliaryLedger
open NeighborAuxiliaryPublicSeeds NeighborORContinuation NeighborContinuationCases
open MonoidProduct.ColoredInversion MonoidProduct.ColoredInversion.StochasticWeights
open scoped BigOperators
variable {n N : ℕ} {F : HullFamily n} {C : IntegralCuts F}

/-- A small-erasure gate retains genuine cell observations only when needed.
The false branch is entirely public and requests no auxiliary sample. -/
noncomputable def observations (small : Bool) (H K : Host C)
    (hH : C.cut H.right - C.cut H.left ≤ N)
    (hK : C.cut K.right - C.cut K.left ≤ N) (r : PublicCellSeeds.Seed N) : Fin 2 → ℝ :=
  if small then NeighborAuxiliaryPublicSeeds.observations H K hH hK r else fun _ => 0

/-- Disabled observations are constant and independent of every auxiliary seed. -/
@[simp] theorem observations_false (H K : Host C)
    (hH : C.cut H.right - C.cut H.left ≤ N)
    (hK : C.cut K.right - C.cut K.left ≤ N) (r : PublicCellSeeds.Seed N) :
    observations false H K hH hK r = fun _ => 0 := rfl

/-- Both enabled genuine observations and disabled constants lie in [0,1]. -/
theorem observations_range (small : Bool) (H K : Host C)
    (hH : C.cut H.right - C.cut H.left ≤ N)
    (hK : C.cut K.right - C.cut K.left ≤ N) (r : PublicCellSeeds.Seed N) (j : Fin 2) :
    0 ≤ observations small H K hH hK r j ∧ observations small H K hH hK r j ≤ 1 := by
  cases small
  · simp [observations]
  · fin_cases j
    · exact observe_range H hH r
    · exact observe_range K hK r

/-- The actual reciprocal vector family saves the parent budget under the
common public seed law while large erasures use no sample. The gate is certified
by the actual erased block mass; child factors and selector are fixed beforehand. -/
theorem two_child_saved {X I : Type} [Finite X] [Fintype I]
    (C : IntegralCuts F) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1)
    (p : Fin (C.cut b - C.cut a)) (hp : CentralPivot (C.cut b - C.cut a) p)
    (hl : a < (C.block hab hb p).val) (hr : (C.block hab hb p).val + 1 < b)
    (hH : C.cut (C.block hab hb p).val - C.cut a ≤ N)
    (hK : C.cut b - C.cut ((C.block hab hb p).val + 1) ≤ N)
    (small : Bool) (hsmall : small = true ↔
      8 * F.mass (C.block hab hb p).val ≤ length F a b)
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
    expect (PublicCellSeeds.weight (PublicCellSeeds.Seed N)) (fun r => (continuation f g
      (gamma (physicalQ e.lengths) (observations small H K hH hK r) 0)
      (gamma (physicalQ e.lengths) (observations small H K hH hK r) 1) left right).load x) ≤
      ReciprocalWeightBudget.budget B (length F a b) (potential F a b) -
        B * potential F a b / length F a b / 10 := by
  dsimp only
  cases small
  · have hd : length F a b / 8 ≤ F.mass (C.block hab hb p).val := by
      have hn : ¬ 8 * F.mass (C.block hab hb p).val ≤ length F a b := by
        intro he
        exact Bool.false_ne_true (hsmall.mpr he)
      linarith
    have hpoint := large_continuation_load (C.sampledErasure hab hb p hp hl hr) hB hd
      (potential_bounds F hab hb).2 (fun _ => 0) (fun _ => by norm_num)
      f g left right x hleft hright
    change (∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
      (continuation f g
        (gamma (physicalQ (C.sampledErasure hab hb p hp hl hr).lengths) (fun _ => 0) 0)
        (gamma (physicalQ (C.sampledErasure hab hb p hp hl hr).lengths) (fun _ => 0) 1)
        left right).load x) ≤ _
    calc
      _ ≤ ∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
          (ReciprocalWeightBudget.budget B (length F a b) (potential F a b) -
            B * potential F a b / length F a b / 10) :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left hpoint
          (PublicCellSeeds.weight_nonneg _ r)
      _ = _ := by rw [← Finset.sum_mul, PublicCellSeeds.weight_sum, one_mul]
  · exact NeighborAuxiliaryPublicSeeds.sampled_continuation_saved C hab hb p hp hl hr
      (hsmall.mp rfl) hH hK hB f g left right x hleft hright

end MonoidProduct.Tropical.NeighborGatedContinuation
