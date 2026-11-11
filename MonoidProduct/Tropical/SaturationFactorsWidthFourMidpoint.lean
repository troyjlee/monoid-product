import MonoidProduct.Tropical.SaturationFactorsWidthFour
import MonoidProduct.Tropical.NodeProgramProfilesClipping

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Unconditional four-state midpoint saturation access

The concrete canonical width-three base pays every actual four-state node
saturation call. Exact-history composition therefore gives an unconditional
`448 * fullDualConstant * √W` profile for the capped midpoint search, also
with a public or already-retained clipping boundary. The composition retains
the original physical read map; it does not assert zero support for the whole
search. These are local-access bounds, not a full four-state product theorem.
-/

namespace MonoidProduct.DyadicNode.MidpointHullSearch

open Tropical.ExactHistory Tropical.LocalQuery

variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  {L : ℕ}

private theorem fourState_node_profile {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (u : DyadicNode L) :
    HasProfile read (fun x => saturationBit τ (u.product letter (read x)))
      (fun _ => widthFourSaturationConstant * Real.sqrt (u.positions.card : ℝ)) := by
  simpa only [card_positions, Nat.cast_pow, Nat.cast_ofNat] using
    (supported_widthFour_nodeSaturation hL read τ u).hasProfile

/-- The actual capped strict-saturation midpoint search for pure four-state
letters has a concrete clean profile `448 * fullDualConstant * √W`, with no
previous-width factors, saturation factors, or whole-program factors assumed. -/
theorem widthFour_saturation_program_profile {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (read : X → Fin (2 ^ L) → S)
    (last : Bool) (a b : ℕ) (τ : ℝ) :
    HasProfile read
      (fun x => search last (fun u => saturationBit τ (u.product letter (read x)))
        a b (4 * (b - a)))
      (fun _ => 448 * Tropical.WidthThree.fullDualConstant *
        Real.sqrt ((b - a : ℕ) : ℝ)) := by
  have h := program_four_width_profile
    (fun x u => saturationBit τ (u.product letter (read x))) last a b
    widthFourSaturationConstant widthFourSaturationConstant_nonneg
    (NodeProgram.localProfiles_of_node _ _ _ (fourState_node_profile hL read τ))
  exact h.mono fun _ => le_of_eq (by unfold widthFourSaturationConstant; ring)

/-- Public or retained clipping preserves the same concrete four-state
midpoint profile and original `4W` cap. Discovering the cut is not included,
and zero support of the composed search is not asserted. -/
theorem widthFour_clipped_saturation_program_profile {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) (read : X → Fin (2 ^ L) → S)
    (last : Bool) (a b cut : ℕ) (τ : ℝ) :
    HasProfile read
      (fun x => search last (fun u => saturationBit τ (u.product letter (read x)))
        a (min b cut) (4 * (b - a)))
      (fun _ => 448 * Tropical.WidthThree.fullDualConstant *
        Real.sqrt ((b - a : ℕ) : ℝ)) := by
  have h := clipped_program_four_width_profile
    (fun x u => saturationBit τ (u.product letter (read x))) last a b cut
    widthFourSaturationConstant widthFourSaturationConstant_nonneg
    (NodeProgram.localProfiles_of_node _ _ _ (fourState_node_profile hL read τ))
  exact h.mono fun _ => le_of_eq (by unfold widthFourSaturationConstant; ring)

end MonoidProduct.DyadicNode.MidpointHullSearch
