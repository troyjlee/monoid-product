import MonoidProduct.Tropical.PaidRootThreshold
import MonoidProduct.Tropical.ParametricTerminationBlocks
set_option linter.style.header false
namespace MonoidProduct.DyadicNode.ParametricRootThreshold
open Tropical Tropical.LocalQuery PaidBlockLocator PaidPhysicalPayload PaidRootThreshold
variable {L k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
  (H : WidthParametricPayload.SmallerOutput σ k)

set_option backward.isDefEq.respectTransparency false in
/-- Every genuine paid descriptor decodes to the capped matrix of its actual
source block. The final descriptor uses the retained true last hull. -/
theorem output_matrix {letter : σ → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (x : Fin (2 ^ L) → σ) (h : 0 < hullCount (Saturated letter x τ))
    (q : DyadicNode L) (hq : WindowHullSearch.Last (Saturated letter x τ) 0 (2 ^ L) q)
    {i : ℕ} (hi : i < hullCount (Saturated letter x τ)) :
    ParametricTerminationBlocks.matrix H (ParametricPaidHistoryFullBlocks.output H letter τ q
      (PaidPrimaryHistory.descriptor (Saturated letter x τ) h i) x) =
      some (CappedProduct.cap τ (block letter x (Saturated letter x τ) h i)) := by
  let S := Saturated letter x τ
  have ha : sourceCut S h i = PaidBlockValidation.cut (PaidValidationMass.predecessor S h i) :=
    (PaidValidationMass.predecessor_cut S h hi).symm
  by_cases hn : i < hullCount S - 1
  · have hb : sourceCut S h (i + 1) = (physicalHull S h i).hi := by
      simp [sourceCut, physicalBoundary, hn, source]
    have hz := ParametricTerminationBlocks.nonfinal_correct H hL τ q x h hn
    dsimp only at hz
    rw [CappedProduct.cappedLinProd_eq_cap (fun a => (hL a).toIsUtri)] at hz
    dsimp [S] at ha hb
    rw [hz]
    apply congrArg some
    apply congrArg (CappedProduct.cap τ)
    apply linProd_intervalWord_congr letter x ha.symm
    simp only [ha, hb]
    rfl
  · have he : i = hullCount S - 1 := by change i < hullCount S at hi; omega
    subst i
    have hb : sourceCut S h (hullCount S - 1 + 1) = 2 ^ L := by
      simp [sourceCut, physicalBoundary, source]
    have hz := ParametricTerminationBlocks.final_correct H hL τ x h q hq
    dsimp only at hz
    rw [CappedProduct.cappedLinProd_eq_cap (fun a => (hL a).toIsUtri)] at hz
    dsimp [S] at ha hb
    rw [hz]
    apply congrArg some
    apply congrArg (CappedProduct.cap τ)
    apply linProd_intervalWord_congr letter x ha.symm
    dsimp [S] at *
    rw [hb, ha]
    rfl

/-- The complete original path of actual paid descriptor outputs detects
exactly the whole-word strict threshold. Retaining the true last hull is the
only additional context hypothesis; block products and saturation are proved. -/
theorem whole_gt_iff_paid_path {letter : σ → TMat (k + 4)} (hL : ∀ a, IsPure (letter a))
    (τ : ℝ) (x : Fin (2 ^ L) → σ) (h : 0 < hullCount (Saturated letter x τ))
    (q : DyadicNode L) (hq : WindowHullSearch.Last (Saturated letter x τ) 0 (2 ^ L) q) :
    let out := fun i => ParametricPaidHistoryFullBlocks.output H letter τ q
      (PaidPrimaryHistory.descriptor (Saturated letter x τ) h i) x
    (τ : Trop) < linProd letter (2 ^ L) x 0 (Fin.last (k + 3)) ↔
      NeighborPotential.pathFlag 0 (hullCount (Saturated letter x τ))
        (fun i => ParametricTerminationBlocks.vertex H τ (out i))
        (fun i => ParametricTerminationBlocks.edge H τ (out i) (out (i + 1))) := by
  dsimp only
  let S := Saturated letter x τ
  let out := fun i => ParametricPaidHistoryFullBlocks.output H letter τ q
    (PaidPrimaryHistory.descriptor S h i) x
  let len := fun i => sourceCut S h (i + 1) - sourceCut S h i
  let word (i : ℕ) : Fin (len i) → σ :=
    intervalWord x (sourceCut S h i) (len i) (by
      have := sourceCut_step S h i
      have := sourceCut_le S h (i + 1)
      dsimp [len]
      omega)
  have hz (i : ℕ) (hi : i < hullCount S) :
      ParametricTerminationBlocks.matrix H (out i) =
        some (CappedProduct.cappedLinProd τ letter (len i) (word i)) := by
    rw [CappedProduct.cappedLinProd_eq_cap (fun a => (hL a).toIsUtri)]
    exact output_matrix H hL τ x h q hq hi
  have hv (i : ℕ) (hi : i < hullCount S) :
      ParametricTerminationBlocks.vertex H τ (out i) ↔ (τ : Trop) < block letter x S h i 0
    (Fin.last (k + 3)) :=
    ParametricTermination.vertex_correct (ParametricTerminationBlocks.matrix H) (fun a => (hL
    a).toIsUtri) (hz i hi)
  have he (i j : ℕ) (hi : i < hullCount S) (hj : j < hullCount S) :
      ParametricTerminationBlocks.edge H τ (out i) (out j) ↔ ∃ t : Fin (k + 4),
    0 < t ∧ t < Fin.last (k + 3) ∧
        (τ : Trop) < block letter x S h i 0 t + block letter x S h j t (Fin.last (k + 3)) :=
    ParametricTermination.edge_correct (ParametricTerminationBlocks.matrix H) (fun a => (hL
    a).toIsUtri) (hz i hi) (hz j hj)
  have hh := whole_gt_iff_neighbor hL τ x h
  change (τ : Trop) < linProd letter (2 ^ L) x 0 (Fin.last (k + 3)) ↔ _ at hh
  rw [hh]
  dsimp [S] at *
  constructor
  · rintro (⟨a, ha⟩ | ⟨a, b, t, hab, ht0, ht3, ht⟩)
    · exact Or.inl ⟨a, Nat.zero_le _, a.isLt, (hv a a.isLt).mpr ha⟩
    · have hb : (b : ℕ) = a.val + 1 := hab.symm
      have hnext : a.val + 1 < hullCount S := by dsimp [S]; omega
      exact Or.inr ⟨a, Nat.zero_le _, hnext,
        (he a (a + 1) a.isLt hnext).mpr ⟨t, ht0, ht3, by
          change (τ : Trop) < block letter x (Saturated letter x τ) h a 0 t +
            block letter x (Saturated letter x τ) h b t (Fin.last (k + 3)) at ht
          simpa only [hb] using ht⟩⟩
  · rintro (⟨i, _, hi, hv'⟩ | ⟨i, _, hi, he'⟩)
    · exact Or.inl ⟨⟨i, hi⟩, (hv i hi).mp hv'⟩
    · obtain ⟨t, ht0, ht3, ht⟩ := (he i (i + 1) (by omega) hi).mp he'
      exact Or.inr ⟨⟨i, by omega⟩, ⟨i + 1, hi⟩, t, rfl, ht0, ht3, ht⟩

/-- The paid vertex/neighbor OR on the full original physical host is exactly
the strict whole-word top threshold. Physical endpoints use the unchanged
intrinsic hull family and the original padded length. -/
theorem whole_gt_iff_paid_physicalPath {letter : σ → TMat (k + 4)}
    (hL : ∀ a, IsPure (letter a)) (τ : ℝ) (x : Fin (2 ^ L) → σ)
    (h : 0 < hullCount (Saturated letter x τ)) (q : DyadicNode L)
    (hq : WindowHullSearch.Last (Saturated letter x τ) 0 (2 ^ L) q) :
    let out := fun i => ParametricPaidHistoryFullBlocks.output H letter τ q
      (PaidPrimaryHistory.descriptor (Saturated letter x τ) h i) x
    (τ : Trop) < linProd letter (2 ^ L) x 0 (Fin.last (k + 3)) ↔
      NeighborLocalAlgorithm.physicalPath
        (physicalIntegralCuts h (not_saturated_leaf hL x τ)) (0, 2 ^ L)
        (fun i => ParametricTerminationBlocks.vertex H τ (out i))
        (fun i => ParametricTerminationBlocks.edge H τ (out i) (out (i + 1))) := by
  dsimp only
  have hp := whole_gt_iff_paid_path H hL τ x h q hq
  dsimp only at hp
  rw [hp]
  have hh := NeighborLocalAlgorithm.physicalPath_cuts
    (physicalIntegralCuts h (not_saturated_leaf hL x τ))
    (a := 0) (b := hullCount (Saturated letter x τ)) (by omega) (by omega)
    (fun i => ParametricTerminationBlocks.vertex H τ (ParametricPaidHistoryFullBlocks.output H
    letter τ q
      (PaidPrimaryHistory.descriptor (Saturated letter x τ) h i) x))
    (fun i => ParametricTerminationBlocks.edge H τ (ParametricPaidHistoryFullBlocks.output H
    letter τ q
      (PaidPrimaryHistory.descriptor (Saturated letter x τ) h i) x)
      (ParametricPaidHistoryFullBlocks.output H letter τ q
      (PaidPrimaryHistory.descriptor (Saturated letter x τ) h (i + 1)) x))
  simpa only [physicalIntegralCuts, naturalLogicalCut_zero, naturalLogicalCut_last] using hh.symm

end MonoidProduct.DyadicNode.ParametricRootThreshold
