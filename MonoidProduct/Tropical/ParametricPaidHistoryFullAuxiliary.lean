import MonoidProduct.Tropical.ParametricPaidHistoryAuxiliary
import MonoidProduct.Tropical.PaidSmallAuxiliary

set_option linter.style.header false

/-! # Actual width-parametric gated auxiliary preparation
The gate and both child descriptors depend only on the retained primary
boundary labels, before the fresh auxiliary seed is sampled.
-/
namespace MonoidProduct.DyadicNode.ParametricPaidHistory
open PaidBlockLocator PaidAuxiliaryCalls PaidAuxiliaryHistory PaidDerivedAuxiliary
open PaidPrimaryHistory Tropical Tropical.ExactHistory Tropical.LocalQuery
open WidthParametricPayload
variable {L N lo m k : ℕ} {σ X : Type} [Fintype σ] [DecidableEq σ] [Fintype X]
variable (H : SmallerOutput σ k)

/-- Actual gated auxiliary factors on a paid descriptor fiber, with both child hosts
derived from the parent and its paid labels. Empty children have zero costs.
The root and parent host are prior retained history; no child factor is assumed. -/
theorem gated_auxiliary_supported {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ))
    (G : RetainedHost (fun x => Saturated letter (read x) τ) h lo m)
    (hN : m ≤ N) (i : X → ℕ)
    (hin : ∀ x, (G.host x).left ≤ i x ∧ i x < (G.host x).right)
    (c : ℕ) (d : Boundary L × Boundary L) (r : PublicCellSeeds.Seed N) :
    let leftChild := PaidSmallAuxiliary.left G hN i hin c d
    let rightChild := PaidSmallAuxiliary.right G hN i hin c d
    let test := fun x : Fiber (fun x => Saturated letter (read x) τ) h i d =>
      fun u => saturationBit τ (u.product letter (read x.val))
    HasSupportedProfile (fun x => read x.val)
      (fun x => ((NodeProgram.run (test x) (program leftChild q r)).1,
        (NodeProgram.run (test x) (program rightChild q r)).1))
      (fun x => callSupport (test x) (program leftChild q r) ∪
        callSupport (test x) (program rightChild q r))
      (fun x => profile leftChild H.coefficient r x +
        profile rightChild H.coefficient r x) := by
  classical
  exact auxiliary_pair_supported H hL
    (fun x : Fiber (fun x => Saturated letter (read x) τ) h i d => read x.val) τ q
    (fun x => hq x.val) (fun x => h x.val)
    (PaidSmallAuxiliary.left G hN i hin c d) (PaidSmallAuxiliary.right G hN i hin c d) r


end MonoidProduct.DyadicNode.ParametricPaidHistory
