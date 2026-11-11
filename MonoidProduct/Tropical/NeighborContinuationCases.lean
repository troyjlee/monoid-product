import MonoidProduct.Tropical.NeighborAuxiliaryPublicSeeds
import MonoidProduct.Tropical.NeighborLocalAlgorithm

set_option linter.style.header false

/-!
# Remaining original-host continuation cases

Actual shared-query vector loads for large erasures, one surviving child, and
terminal histories in `constant.tex`, `lem:ut-hidden-or`. The endpoint geometry
is that of the unchanged original block family.
-/
namespace MonoidProduct.Tropical.NeighborContinuationCases
open PhysicalBlocks NeighborBlockGeometry NeighborORContinuation NeighborORPreparation
open MonoidProduct.ColoredInversion MonoidProduct.ColoredInversion.StochasticWeights
open scoped BigOperators

/-- Large erasures bound the actual reciprocal vector load pointwise, for either
output and either fixed positive selector. Physical query supports may overlap. -/
theorem large_continuation_load {X I : Type} [Fintype I]
    {L d P B : ℝ} (e : ReciprocalWeightBudget.Erasure L d P)
    (hB : 0 ≤ B) (hd : L / 8 ≤ d) (hP : P ≤ L * Real.sqrt L)
    (u : Fin 2 → ℝ) (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1)
    (f g : X → Bool) (left right : Family X I) (x : X)
    (hl : left.load x ≤ physicalChildProfile B e.lengths e.potentials 0)
    (hr : right.load x ≤ physicalChildProfile B e.lengths e.potentials 1) :
    (continuation f g (gamma (physicalQ e.lengths) u 0)
      (gamma (physicalQ e.lengths) u 1) left right).load x ≤
      ReciprocalWeightBudget.budget B L P - B * P / L / 10 := by
  have hg j : 0 ≤ gamma (physicalQ e.lengths) u j :=
    (gamma_pos (fun j => (physicalQ_pos e.lengths_pos j).le)
      (physicalQ_sum e.lengths_pos) hu j (physicalQ_pos e.lengths_pos j)).le
  cases hx : f x
  · rw [continuation_negative_load _ _ (hg 0) (hg 1) _ _ _ hx]
    apply (add_le_add (mul_le_mul_of_nonneg_left hl (hg 0))
      (mul_le_mul_of_nonneg_left hr (hg 1))).trans
    simpa only [Fin.sum_univ_two] using
      ReciprocalWeightBudget.large_negative_continuation e hB hd hP u hu
  · rw [continuation_positive_load _ _ (hg 0) (hg 1) _ _ _ hx]
    cases h : g x
    · simp only [Bool.false_eq_true, ite_false]
      exact (div_le_div_of_nonneg_right hr (hg 1)).trans
        (ReciprocalWeightBudget.large_positive_continuation e hB hd hP u hu 1)
    · simp only [ite_true]
      exact (div_le_div_of_nonneg_right hl (hg 0)).trans
        (ReciprocalWeightBudget.large_positive_continuation e hB hd hP u hu 0)

variable {n : ℕ} {F : HullFamily n}

/-- If one original child is empty, a central cell forces its containing block
to erase at least three eighths of the parent, hence more than the large-erasure
threshold. This is derived from the actual original endpoints. -/
theorem edge_erasure_large (C : IntegralCuts F) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ n + 1) (p : Fin (C.cut b - C.cut a))
    (hp : CentralPivot (C.cut b - C.cut a) p)
    (he : (C.block hab hb p).val = a ∨ (C.block hab hb p).val + 1 = b) :
    length F a b / 8 ≤ F.mass (C.block hab hb p).val := by
  have hs := C.block_spec hab hb p
  have hc := C.central_coordinates hab hb p hp
  have hL := length_nonneg F hab hb
  have hm : F.mass (C.block hab hb p).val =
      F.logicalCut ((C.block hab hb p).val + 1) -
        F.logicalCut (C.block hab hb p).val := rfl
  have hsx := hs.2.2
  change F.logicalCut _ < _ ∧ _ ≤ F.logicalCut _ at hsx
  rcases he with he | he
  · rw [he] at hm hsx ⊢
    dsimp [length] at hc hL ⊢
    linarith [hsx.2]
  · rw [he] at hm hsx
    dsimp [length] at hc hL ⊢
    linarith [hsx.1]

/-- The surviving right child's actual load saves the parent budget when the
central block is the first original block. No auxiliary sample is necessary. -/
theorem right_single_load {X I : Type} [Fintype I]
    (C : IntegralCuts F) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1)
    (p : Fin (C.cut b - C.cut a)) (hp : CentralPivot (C.cut b - C.cut a) p)
    (he : (C.block hab hb p).val = a) {B : ℝ} (hB : 0 ≤ B)
    (child : Family X I) (x : X)
    (hchild : child.load x ≤ ReciprocalWeightBudget.budget B
      (length F (a + 1) b) (potential F (a + 1) b)) :
    child.load x ≤ ReciprocalWeightBudget.budget B (length F a b) (potential F a b) -
      B * potential F a b / length F a b / 10 := by
  have hs := C.block_spec hab hb p
  rw [he] at hs
  have hd := edge_erasure_large C hab hb p hp (Or.inl he)
  rw [he] at hd
  apply hchild.trans
  apply ReciprocalWeightBudget.large_single_child (length_pos F hs.2.1 hb) hd
    (potential_bounds F hab hb).2 hB
    (length_nonneg F (by omega) hb) _ (potential_bounds F (by omega) hb).1
  have h := length_split F a b a
  simpa using le_of_eq h

/-- The surviving left child's actual load saves the same parent budget when
the central block is the last original block. -/
theorem left_single_load {X I : Type} [Fintype I]
    (C : IntegralCuts F) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1)
    (p : Fin (C.cut b - C.cut a)) (hp : CentralPivot (C.cut b - C.cut a) p)
    (he : (C.block hab hb p).val + 1 = b) {B : ℝ} (hB : 0 ≤ B)
    (child : Family X I) (x : X)
    (hchild : child.load x ≤ ReciprocalWeightBudget.budget B
      (length F a (C.block hab hb p).val) (potential F a (C.block hab hb p).val)) :
    child.load x ≤ ReciprocalWeightBudget.budget B (length F a b) (potential F a b) -
      B * potential F a b / length F a b / 10 := by
  have hs := C.block_spec hab hb p
  apply hchild.trans
  apply ReciprocalWeightBudget.large_single_child (length_pos F (by omega) hb)
    (edge_erasure_large C hab hb p hp (Or.inr he)) (potential_bounds F hab hb).2 hB
    (length_nonneg F hs.1 (by omega)) _ (potential_bounds F hs.1 (by omega)).1
  have h := length_split F a b (C.block hab hb p).val
  rw [he, length_empty, add_zero] at h
  exact h.le

/-- A terminated nonempty original host has zero actual continuation load and
satisfies the same intrinsic potential saving. -/
theorem terminal_load {X I : Type} [Finite X] [Fintype I] {a b : ℕ}
    (hab : a < b) (hb : b ≤ n + 1) {B : ℝ} (hB : 0 ≤ B) (x : X) :
    (zeroFamily : Family X I).load x ≤
      ReciprocalWeightBudget.budget B (length F a b) (potential F a b) -
        B * potential F a b / length F a b / 10 := by
  let := Fintype.ofFinite X
  rw [zeroFamily_load]
  exact ReciprocalWeightBudget.terminal_continuation (length_pos F hab hb)
    (potential_bounds F hab.le hb).2 hB

/-- An empty original host has exactly zero budget and zero continuation load. -/
theorem empty_load {X I : Type} [Finite X] [Fintype I] (a : ℕ) (B : ℝ) (x : X) :
    (zeroFamily : Family X I).load x =
      ReciprocalWeightBudget.budget B (length F a a) (potential F a a) := by
  let := Fintype.ofFinite X
  simp [zeroFamily_load, ReciprocalWeightBudget.budget]

open NeighborAuxiliaryLedger NeighborAuxiliaryPublicSeeds

/-- Every sampled central erasure with two genuine children saves the parent
load under the actual common public seed law, with no small-erasure assumption.
The selected positive child is fixed before this auxiliary expectation. -/
theorem sampled_two_child_saved {X I : Type} {N : ℕ} [Finite X] [Fintype I]
    (C : IntegralCuts F) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1)
    (p : Fin (C.cut b - C.cut a)) (hp : CentralPivot (C.cut b - C.cut a) p)
    (hl : a < (C.block hab hb p).val) (hr : (C.block hab hb p).val + 1 < b)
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
  dsimp only
  by_cases hd : 8 * F.mass (C.block hab hb p).val ≤ length F a b
  · exact NeighborAuxiliaryPublicSeeds.sampled_continuation_saved C hab hb p hp hl hr
      hd hH hK hB f g left right x hleft hright
  · have hd' : length F a b / 8 ≤ F.mass (C.block hab hb p).val := by linarith
    have hpoint (r : PublicCellSeeds.Seed N) :=
      large_continuation_load (C.sampledErasure hab hb p hp hl hr) hB hd'
        (potential_bounds F hab hb).2
        (observations (leftHost C hab hb p hl) (rightHost C hab hb p hr) hH hK r)
        (by
          intro j; fin_cases j
          · exact observe_range _ _ r
          · exact observe_range _ _ r)
        f g left right x hleft hright
    calc
      _ ≤ ∑ r : PublicCellSeeds.Seed N, PublicCellSeeds.weight _ r *
          (ReciprocalWeightBudget.budget B (length F a b) (potential F a b) -
            B * potential F a b / length F a b / 10) :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hpoint r)
          (PublicCellSeeds.weight_nonneg _ r)
      _ = _ := by rw [← Finset.sum_mul, PublicCellSeeds.weight_sum, one_mul]

end MonoidProduct.Tropical.NeighborContinuationCases
