import MonoidProduct.Tropical.ParametricTermination
import MonoidProduct.Tropical.ParametricPaidHistoryFullBlocks

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Actual arbitrary-width payload matrix readouts -/
namespace MonoidProduct.DyadicNode.ParametricTerminationBlocks
open Tropical Tropical.LocalQuery Tropical.CappedProduct PaidBlockLocator PaidPrimaryHistory
open WidthParametricPayload WidthParametricPayload.Validation ParametricPaidHistoryFullBlocks
variable {L k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (H : SmallerOutput σ k)

/-- Read only the accepted matrix stored in the actual rich payload branch. -/
def matrix : Output H L → Option (TMat (k + 4))
  | .inl none => none
  | .inl (some r) => r.2
  | .inr none => none
  | .inr (some r) => r.2

/-- Actual accepted full-top vertex test. -/
abbrev vertex (τ : ℝ) := ParametricTermination.vertex (matrix H (L := L)) τ

/-- Actual accepted original-neighbor cross test. -/
abbrev edge (τ : ℝ) := ParametricTermination.edge (matrix H (L := L)) τ

/-- Boolean primary terminal decision computed solely from retained payloads. -/
noncomputable def terminalBit {D : Type} (τ : ℝ)
    (r : Tropical.NeighborPrimaryHistory.DescriptorHistory D (Output H L)) : Bool := by
  classical
  exact decide (Tropical.NeighborPrimaryHistory.terminal (vertex H τ) (edge H τ) r)

/-- The concrete terminal bit agrees with the pivot and original incident edges. -/
theorem terminalBit_correct {D : Type} (τ : ℝ)
    (r : Tropical.NeighborPrimaryHistory.DescriptorHistory D (Output H L)) :
    terminalBit H τ r = true ↔
      Tropical.NeighborPrimaryHistory.terminal (vertex H τ) (edge H τ) r := by
  classical
  simp only [terminalBit, decide_eq_true_eq]

/-- Literal physical children use only the primary descriptor coordinates. -/
abbrev childHosts := @PaidTermination.childHosts

/-- Last-hull context proves the full final validation predicate intrinsically. -/
theorem final_valid_of_last {letter : σ → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin (2 ^ L) → σ) (h : 0 < hullCount (Saturated letter x τ))
    (q : DyadicNode L) (hq : WindowHullSearch.Last (Saturated letter x τ) 0 (2 ^ L) q) :
    ParametricDescriptorPayloadFinal.Valid letter τ
      (predecessor (Saturated letter x τ) h (hullCount (Saturated letter x τ) - 1)) q x := by
  have hd : PaidRightContext.discover letter τ x = some q :=
    (WindowHullSearch.lastViaCover_eq_some_iff _
      (saturationBit_product_eq_true letter x τ) (saturated_hereditary hL x τ)
      (not_saturated_leaf hL x τ) 0 (2 ^ L) q).mpr hq
  exact ParametricDescriptorPayloadFinal.intrinsic_valid hL τ x h q hd

set_option backward.isDefEq.respectTransparency false in
/-- A genuine nonfinal descriptor decodes to the capped original interval product. -/
theorem nonfinal_correct {letter : σ → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (q : DyadicNode L) (x : Fin (2 ^ L) → σ)
    (h : 0 < hullCount (Saturated letter x τ)) {i : ℕ}
    (hi : i < hullCount (Saturated letter x τ) - 1) :
    let p := predecessor (Saturated letter x τ) h i
    let u := physicalHull (Saturated letter x τ) h i
    let hv := intrinsic_valid hL τ x h (by omega : i < hullCount (Saturated letter x τ))
    matrix H (output H letter τ q (descriptor (Saturated letter x τ) h i) x) =
      some (cappedLinProd τ letter (u.hi - cut p)
        (intervalWord x (cut p) (u.hi - cut p)
          (by have hc : cut p ≤ u.lo := hv.1.2; have := u.lo_lt_hi;
              have := u.hi_le_length; omega))) := by
  dsimp only
  have hn : (descriptor (Saturated letter x τ) h i).2 ≠ .right := by
    simp [descriptor, physicalBoundary, hi]
  rw [output_nonfinal H letter τ q _ hn,
    ParametricDescriptorPayloadRich.Descriptor.output_descriptor H hL τ x h hi]
  change (ParametricDescriptorPayloadRich.output H letter τ _ _ x).2 = _
  rw [ParametricDescriptorPayloadRich.matrix_eq_validate]
  have hv := intrinsic_valid hL τ x h (by omega : i < hullCount (Saturated letter x τ))
  rw [validate_exact H hL τ _ _ x hv, cappedLinProd_eq_cap (fun s => (hL s).toIsUtri)]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The genuine final descriptor decodes to its full original suffix product. -/
theorem final_correct {letter : σ → TMat (k + 4)} (hL : ∀ s, IsPure (letter s))
    (τ : ℝ) (x : Fin (2 ^ L) → σ) (h : 0 < hullCount (Saturated letter x τ))
    (q : DyadicNode L) (hq : WindowHullSearch.Last (Saturated letter x τ) 0 (2 ^ L) q) :
    let p := predecessor (Saturated letter x τ) h (hullCount (Saturated letter x τ) - 1)
    let hv := final_valid_of_last hL τ x h q hq
    matrix H (output H letter τ q
      (descriptor (Saturated letter x τ) h (hullCount (Saturated letter x τ) - 1)) x) =
      some (cappedLinProd τ letter (2 ^ L - cut p)
        (intervalWord x (cut p) (2 ^ L - cut p)
          (by have hc : cut p ≤ q.lo := hv.1.1.2; have := q.lo_lt_hi;
              have := q.hi_le_length; omega))) := by
  dsimp only
  have hv := final_valid_of_last hL τ x h q hq
  have he : physicalBoundary (Saturated letter x τ) h
      (hullCount (Saturated letter x τ) - 1 + 1) = .right :=
    (physicalBoundary_eq_right_iff _ h (by omega)).mpr (by omega)
  simp only [descriptor]
  rw [he, output_final H letter τ q _ _
    (PaidAllDescriptorPayload.predecessorLabel_physical _ h (by omega)) hv.1.1]
  change matrix H (.inr (ParametricDescriptorPayloadFinal.validate H letter τ
    (predecessor (Saturated letter x τ) h (hullCount (Saturated letter x τ) - 1)) q x)) = _
  rw [ParametricDescriptorPayloadFinal.validate_exact H hL τ _ q x hv]
  change some (cap τ _) = _
  rw [cappedLinProd_eq_cap (fun s => (hL s).toIsUtri)]
  rfl

end MonoidProduct.DyadicNode.ParametricTerminationBlocks
