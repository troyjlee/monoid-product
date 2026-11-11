import MonoidProduct.Tropical.SaturationFactorsWidthFour
import MonoidProduct.Tropical.NodeProgramSupportMidpoint

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Supported unconditional four-state midpoint access

Concrete canonical width-three factors pay all node queries. Composition
retains both vector families on the original addresses of the actual selected
trace with cost `448 * fullDualConstant * √W`. Clipping keeps the original
window budget and cap, and does not pay for discovering the clipping cut.
These are local-access bounds, not a full four-state product theorem.
-/

namespace MonoidProduct.DyadicNode.MidpointHullSearch

open Tropical.ExactHistory Tropical.LocalQuery

variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  {L : ℕ}

private theorem fourState_node_supportedProfile {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (u : DyadicNode L) :
    HasSupportedProfile read (fun x => saturationBit τ (u.product letter (read x)))
      (fun _ => (u.positions : Set (Fin (2 ^ L))))
      (fun _ => widthFourSaturationConstant * Real.sqrt (u.positions.card : ℝ)) := by
  simpa only [card_positions, Nat.cast_pow, Nat.cast_ofNat] using
    (supported_widthFour_nodeSaturation hL read τ u).supportedProfile

/-- The actual capped strict-saturation midpoint search for pure four-state
letters has a concrete clean profile `448 * fullDualConstant * √W`, with no
previous-width factors, saturation factors, or whole-program factors assumed.
Both vector families retain original-address support on the selected trace. -/
theorem widthFour_saturation_program_supported {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (read : X → Fin (2 ^ L) → S)
    (last : Bool) (a b : ℕ) (τ : ℝ) :
    HasSupportedProfile read
      (fun x => search last (fun u => saturationBit τ (u.product letter (read x)))
        a b (4 * (b - a)))
      (fun x => {i | ∃ u ∈ trace last
        (fun u => saturationBit τ (u.product letter (read x))) a b (4 * (b - a)),
        i ∈ u.positions})
      (fun _ => 448 * Tropical.WidthThree.fullDualConstant *
        Real.sqrt ((b - a : ℕ) : ℝ)) := by
  have h := program_four_width_supported
    (fun x u => saturationBit τ (u.product letter (read x))) last a b
    widthFourSaturationConstant widthFourSaturationConstant_nonneg
    (fun u _ => (u.positions : Set (Fin (2 ^ L))))
    (NodeProgram.localSupportedProfiles_of_node _ _ _ _ (fourState_node_supportedProfile hL read τ))
  exact h.mono (fun _ => le_of_eq (by unfold widthFourSaturationConstant; ring))
    (fun _ => Set.Subset.refl _)

/-- Public or retained clipping preserves the same concrete four-state
midpoint profile, selected-trace support and original `4W` cap. Discovering
the cut is not included. -/
theorem widthFour_clipped_saturation_program_supported {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (read : X → Fin (2 ^ L) → S)
    (last : Bool) (a b cut : ℕ) (τ : ℝ) :
    HasSupportedProfile read
      (fun x => search last (fun u => saturationBit τ (u.product letter (read x)))
        a (min b cut) (4 * (b - a)))
      (fun x => {i | ∃ u ∈ trace last
        (fun u => saturationBit τ (u.product letter (read x))) a (min b cut) (4 * (b - a)),
        i ∈ u.positions})
      (fun _ => 448 * Tropical.WidthThree.fullDualConstant *
        Real.sqrt ((b - a : ℕ) : ℝ)) := by
  have h := clipped_program_four_width_supported
    (fun x u => saturationBit τ (u.product letter (read x))) last a b cut
    widthFourSaturationConstant widthFourSaturationConstant_nonneg
    (fun u _ => (u.positions : Set (Fin (2 ^ L))))
    (NodeProgram.localSupportedProfiles_of_node _ _ _ _ (fourState_node_supportedProfile hL read τ))
  exact h.mono (fun _ => le_of_eq (by unfold widthFourSaturationConstant; ring))
    (fun _ => Set.Subset.refl _)

end MonoidProduct.DyadicNode.MidpointHullSearch
