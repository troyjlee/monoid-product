import MonoidProduct.Tropical.PaidBlockLocatorRound
import MonoidProduct.Tropical.SaturationFactorsWidthFour

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Saturation-paid two-sided locator rounds

The bounds below pay for every node call of the actual clipped round, on the
unchanged original read map. General width uses supported previous-width
full-product factors, while four-state pure letters use the proved concrete
width-three base and have no product-factor premise. Obtaining the retained
cut, repeated-round stopping, and a block-mass budget are separate obligations.
-/

namespace MonoidProduct.DyadicNode.PaidBlockLocator

open Tropical.ExactHistory Tropical.LocalQuery

variable {L : ℕ} {σ X : Type} [Fintype σ] [DecidableEq σ] [Fintype X] [DecidableEq X]

/-- Two supported previous-width full-product factors pay each actual node
saturation call, giving `896 C sqrt(b-a)` for both boundary outputs together.
The cut is public or fixed by a retained exact history. -/
theorem saturation_round_profile {k : ℕ} {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsUtri (letter s)) (read : X → Fin (2 ^ L) → σ)
    (a c b cut : ℕ) (hac : a ≤ c) (hcb : c ≤ b) (τ C : ℝ) (hC : 0 ≤ C)
    (hleft : ∀ u : DyadicNode L, HasSupportedDual read
      (fun x => u.product (fun s => leadingPrincipal (letter s)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (C * Real.sqrt ((2 : ℝ) ^ u.height)))
    (hright : ∀ u : DyadicNode L, HasSupportedDual read
      (fun x => u.product (fun s => trailingPrincipal (letter s)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (C * Real.sqrt ((2 : ℝ) ^ u.height))) :
    HasProfile read
      (fun x => (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
        (round L a c b cut)).1)
      (fun _ => 896 * C * Real.sqrt ((b - a : ℕ) : ℝ)) := by
  have hnode (u : DyadicNode L) : HasProfile read
      (fun x => saturationBit τ (u.product letter (read x)))
      (fun _ => (4 * C) * Real.sqrt (u.positions.card : ℝ)) := by
    simpa only [card_positions, Nat.cast_pow, Nat.cast_ofNat] using
      (supported_nodeSaturation_sqrt hL read τ C u (hleft u) (hright u)).hasProfile
  have h := round_profile (fun x u => saturationBit τ (u.product letter (read x)))
    a c b cut hac hcb (4 * C) (by positivity)
    (NodeProgram.localProfiles_of_node _ _ _ hnode)
  exact h.mono fun _ => le_of_eq (by ring)

/-- Unconditional pure four-state bound for both outputs of the actual paid
round: `896 fullDualConstant sqrt(b-a)`. No prior-width or saturation factors
are assumed. This is local boundary access, not a full four-state product bound. -/
theorem widthFour_round_profile {letter : σ → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (a c b cut : ℕ) (hac : a ≤ c) (hcb : c ≤ b) (τ : ℝ) :
    HasProfile read
      (fun x => (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
        (round L a c b cut)).1)
      (fun _ => 896 * Tropical.WidthThree.fullDualConstant *
        Real.sqrt ((b - a : ℕ) : ℝ)) := by
  have hnode (u : DyadicNode L) : HasProfile read
      (fun x => saturationBit τ (u.product letter (read x)))
      (fun _ => widthFourSaturationConstant * Real.sqrt (u.positions.card : ℝ)) := by
    simpa only [card_positions, Nat.cast_pow, Nat.cast_ofNat] using
      (supported_widthFour_nodeSaturation hL read τ u).hasProfile
  have h := round_profile (fun x u => saturationBit τ (u.product letter (read x)))
    a c b cut hac hcb widthFourSaturationConstant widthFourSaturationConstant_nonneg
    (NodeProgram.localProfiles_of_node _ _ _ hnode)
  exact h.mono fun _ => le_of_eq (by unfold widthFourSaturationConstant; ring)

end MonoidProduct.DyadicNode.PaidBlockLocator
