import MonoidProduct.Tropical.SaturationFactors
import MonoidProduct.Tropical.DyadicLocalProduct
import MonoidProduct.Tropical.WidthThreeFull

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Unconditional four-state saturation factors

Two concrete full canonical three-state products determine the widest
four-state switching predicate. Retaining both canonical outputs until one
final Boolean mask avoids paying separate matrix-value projection masks.
The exact original-node address bridge supplies the claimed physical support
and square-root length. These are local saturation factors, not a full
four-state product algorithm or a higher-width induction theorem.
-/

namespace MonoidProduct.Tropical.LocalQuery

open QuantumQueryComplexity

variable {S I X : Type} [Fintype S] [DecidableEq S]
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

/-- The absolute clean coefficient for strict four-state saturation: twice
the sum of the two constructed canonical three-state product coefficients. -/
noncomputable def widthFourSaturationConstant : ℝ := 4 * WidthThree.fullDualConstant

/-- The concrete four-state saturation coefficient is nonnegative. -/
theorem widthFourSaturationConstant_nonneg : 0 ≤ widthFourSaturationConstant :=
  mul_nonneg (by norm_num) WidthThree.fullDualConstant_nonneg

/-- Unconditional strict saturation factors for pure four-state words on any
injectively selected original full-record addresses. Both vector families
vanish outside the selection. There are no optimizer or previous-width factor
premises, and exactly one final Boolean output mask is charged. -/
theorem supported_widthFourSaturation {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) {m : ℕ} {e : Fin m → I}
    (he : Function.Injective e) (read : X → I → S) (τ : ℝ) :
    HasSupportedDual read
      (fun x => saturationBit τ (linProd letter m (fun i => read x (e i))))
      (Set.range e) (widthFourSaturationConstant * Real.sqrt m) := by
  classical
  have hleft := WidthThree.supported_canonicalWidthThree
    (fun a => (hL a).leadingPrincipal) he read
  have hright := WidthThree.supported_canonicalWidthThree
    (fun a => (hL a).trailingPrincipal) he read
  have hbit := @HasSupportedDual.boolOutput I S X _ _ _ _ _ _ _
    (instDecidableEqProd) _ _ _ _ (hleft.pair hright)
    (fun x => saturationBit τ (linProd letter m (fun i => read x (e i)))) (by
      intro x y hxy
      have hl := congrArg Prod.fst (congrArg Prod.fst hxy)
      have hr := congrArg Prod.fst (congrArg Prod.snd hxy)
      change linProd (fun a => leadingPrincipal (letter a)) m (fun i => read x (e i)) =
        linProd (fun a => leadingPrincipal (letter a)) m (fun i => read y (e i)) at hl
      change linProd (fun a => trailingPrincipal (letter a)) m (fun i => read x (e i)) =
        linProd (fun a => trailingPrincipal (letter a)) m (fun i => read y (e i)) at hr
      simp only [saturationBit, widestSwitch_linProd (fun a => (hL a).toIsUtri), hl, hr])
  convert hbit using 1
  unfold widthFourSaturationConstant
  ring

/-- The unconditional four-state strict-saturation dual on a full word uses
the same full-record oracle and the same square-root coefficient. -/
theorem hasDual_widthFourSaturation {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (m : ℕ) (τ : ℝ) :
    HasDual (fun x => saturationBit τ (linProd letter m x))
      (widthFourSaturationConstant * Real.sqrt m) := by
  classical
  exact HasDual.of_hasDualOn_id
    (supported_widthFourSaturation hL (e := id) Function.injective_id id τ).hasDualOn

/-- Actual original-node saturation in dimension four now has constructed
clean factors supported exactly within the node's original records. The
node length is `2^height`; no unspecified word or previous-width premise
remains. This is the bit identified with `DyadicNode.Saturated`. -/
theorem supported_widthFour_nodeSaturation {L : ℕ} {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (u : DyadicNode L) :
    HasSupportedDual read (fun x => saturationBit τ (u.product letter (read x)))
      (u.positions : Set (Fin (2 ^ L)))
      (widthFourSaturationConstant * Real.sqrt (2 ^ u.height)) := by
  simpa only [u.range_localAddress, u.product_eq_linProd_localAddress,
    Nat.cast_pow, Nat.cast_ofNat] using
    supported_widthFourSaturation hL u.localAddress_injective read τ

/-- At any width, local previous-width full-word factors at the exact node
length suffice for supported original-node saturation. This discharges the
geometric/address part while leaving only the real width-induction premises. -/
theorem supported_nodeSaturation_of_linear {k L : ℕ} {letter : S → TMat (k + 4)}
    (hL : ∀ a, IsUtri (letter a)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (u : DyadicNode L) {C D : ℝ}
    (hleft : HasDual (linProd (fun a => leadingPrincipal (letter a)) (2 ^ u.height)) C)
    (hright : HasDual (linProd (fun a => trailingPrincipal (letter a)) (2 ^ u.height)) D) :
    HasSupportedDual read (fun x => saturationBit τ (u.product letter (read x)))
      (u.positions : Set (Fin (2 ^ L))) (2 * (C + D)) := by
  exact supported_nodeSaturation hL read τ u
    (supported_nodeProduct u read _ hleft) (supported_nodeProduct u read _ hright)

end MonoidProduct.Tropical.LocalQuery
