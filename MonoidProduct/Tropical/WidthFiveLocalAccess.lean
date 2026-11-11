import MonoidProduct.Tropical.WidthFourFullProduct
import MonoidProduct.Tropical.WidthFourCanonicalFull
import MonoidProduct.Tropical.NodeProgramSupportMidpoint

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Constructed pure five-state local access

Actual full four-state matrix factors determine every proper five-state entry
at twice the full four-state coefficient, and strict saturation at four times
that coefficient. The factors retain original-address support. This constructs
local primitives and capped midpoint access, not a full five-state product or
threshold solver, and assumes no width recurrence.
-/
namespace MonoidProduct.Tropical.LocalQuery
open QuantumQueryComplexity

variable {S I X : Type} [Fintype S] [DecidableEq S]
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

open Classical in
/-- Full four-state matrix outputs instantiate the retained-product interface
on any injective selection of physical full-record addresses. -/
theorem productFactor_fullWidthFour {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) {m : ℕ} {e : Fin m → I}
    (he : Function.Injective e) (read : X → I → S) :
    ProductFactor read (fun x => linProd letter m (fun j => read x (e j)))
      (fun x => linProd letter m (fun j => read x (e j)))
      (Set.range e) (WidthFourFullProduct.fullDualConstant * Real.sqrt m) :=
  ⟨WidthFourFullProduct.supported hL he read, fun _ _ h => h⟩

open Classical in
/-- The retained pair of actual full four-state principal products determines
all proper five-state entries at cost `2 C₄ √m`, with no projection mask. -/
theorem productFactor_pureFive_proper {letter : S → TMat 5}
    (hL : ∀ a, IsPure (letter a)) {m : ℕ} {e : Fin m → I}
    (he : Function.Injective e) (read : X → I → S) :
    ProductFactor read
      (fun x => properEntries (linProd letter m (fun j => read x (e j))))
      (fun x => (linProd (fun a => leadingPrincipal (letter a)) m (fun j => read x (e j)),
        linProd (fun a => trailingPrincipal (letter a)) m (fun j => read x (e j))))
      (Set.range e) (2 * WidthFourFullProduct.fullDualConstant * Real.sqrt m) := by
  have h := (productFactor_fullWidthFour
    (fun a => (hL a).leadingPrincipal) he read).pair_proper
    (fun a => (hL a).toIsUtri) (fun x j => read x (e j))
    (productFactor_fullWidthFour (fun a => (hL a).trailingPrincipal) he read)
  convert h using 1; ring

open Classical in
/-- The actual full canonical four-state output determines its matrix by an
exact projection, retaining all proper witnesses and the paid top raw weights.
The coefficient is the canonical coefficient, not the smaller value-only one. -/
theorem productFactor_canonicalWidthFour {letter : S → TMat 4}
    (hL : ∀ a, IsPure (letter a)) {m : ℕ} {e : Fin m → I}
    (he : Function.Injective e) (read : X → I → S) :
    ProductFactor read (fun x => linProd letter m (fun j => read x (e j)))
      (fun x => WidthFourCanonical.canonicalWidthFour letter (fun j => read x (e j)))
      (Set.range e) (WidthFourCanonical.canonicalDualConstant * Real.sqrt m) :=
  ⟨WidthFourCanonical.supported_canonicalWidthFour hL he read,
    fun _ _ h => congrArg Prod.fst h⟩

open Classical in
/-- Retaining both full canonical four-state principal outputs determines all
proper five-state entries at twice the canonical four-state coefficient. Each
component retains its actual matrix, canonical proper records, top value/code,
decoded local triple and raw weights. No further output projection is charged. -/
theorem productFactor_pureFive_canonicalProper {letter : S → TMat 5}
    (hL : ∀ a, IsPure (letter a)) {m : ℕ} {e : Fin m → I}
    (he : Function.Injective e) (read : X → I → S) :
    ProductFactor read
      (fun x => properEntries (linProd letter m (fun j => read x (e j))))
      (fun x => (WidthFourCanonical.canonicalWidthFour
          (fun a => leadingPrincipal (letter a)) (fun j => read x (e j)),
        WidthFourCanonical.canonicalWidthFour
          (fun a => trailingPrincipal (letter a)) (fun j => read x (e j))))
      (Set.range e) (2 * WidthFourCanonical.canonicalDualConstant * Real.sqrt m) := by
  have h := (productFactor_canonicalWidthFour
    (fun a => (hL a).leadingPrincipal) he read).pair_proper
    (fun a => (hL a).toIsUtri) (fun x j => read x (e j))
    (productFactor_canonicalWidthFour (fun a => (hL a).trailingPrincipal) he read)
  convert h using 1; ring

/-- Universal strict-saturation coefficient for pure five-state words. -/
noncomputable def widthFiveSaturationConstant : ℝ :=
  4 * WidthFourFullProduct.fullDualConstant

/-- The constructed five-state saturation coefficient is nonnegative. -/
theorem widthFiveSaturationConstant_nonneg : 0 ≤ widthFiveSaturationConstant :=
  mul_nonneg (by norm_num) WidthFourFullProduct.fullDualConstant_nonneg

/-- Pure five-state strict saturation has constructed clean factors at cost
`4 C₄ √m`, supported on the injectively selected original record positions. -/
theorem supported_widthFiveSaturation {letter : S → TMat 5}
    (hL : ∀ a, IsPure (letter a)) {m : ℕ} {e : Fin m → I}
    (he : Function.Injective e) (read : X → I → S) (τ : ℝ) :
    HasSupportedDual read
      (fun x => saturationBit τ (linProd letter m (fun j => read x (e j))))
      (Set.range e) (widthFiveSaturationConstant * Real.sqrt m) := by
  classical
  have h := (productFactor_fullWidthFour
    (fun a => (hL a).leadingPrincipal) he read).saturation
    (fun a => (hL a).toIsUtri) (fun x j => read x (e j))
    (productFactor_fullWidthFour (fun a => (hL a).trailingPrincipal) he read) τ
  convert h using 1
  unfold widthFiveSaturationConstant
  ring

/-- The five-state local strict-saturation dual applies at every full-word
length, including zero, without a previous-width factor premise. -/
theorem hasDual_widthFiveSaturation {letter : S → TMat 5}
    (hL : ∀ a, IsPure (letter a)) (m : ℕ) (τ : ℝ) :
    HasDual (fun x => saturationBit τ (linProd letter m x))
      (widthFiveSaturationConstant * Real.sqrt m) := by
  classical
  exact HasDual.of_hasDualOn_id
    (supported_widthFiveSaturation hL (e := id) Function.injective_id id τ).hasDualOn

/-- Actual five-state node saturation has clean factors on the original node
positions at cost `4 C₄ √(2^height)`; selecting the node itself is not charged. -/
theorem supported_widthFive_nodeSaturation {L : ℕ} {letter : S → TMat 5}
    (hL : ∀ a, IsPure (letter a)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (u : DyadicNode L) :
    HasSupportedDual read (fun x => saturationBit τ (u.product letter (read x)))
      (u.positions : Set (Fin (2 ^ L)))
      (widthFiveSaturationConstant * Real.sqrt (2 ^ u.height)) := by
  simpa only [u.range_localAddress, u.product_eq_linProd_localAddress,
    Nat.cast_pow, Nat.cast_ofNat] using
    supported_widthFiveSaturation hL u.localAddress_injective read τ

end MonoidProduct.Tropical.LocalQuery

namespace MonoidProduct.DyadicNode.MidpointHullSearch

open Tropical.ExactHistory Tropical.LocalQuery

variable {S X : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  {L : ℕ}

private theorem fiveState_node_supportedProfile {letter : S → TMat 5}
    (hL : ∀ a, IsPure (letter a)) (read : X → Fin (2 ^ L) → S)
    (τ : ℝ) (u : DyadicNode L) :
    HasSupportedProfile read (fun x => saturationBit τ (u.product letter (read x)))
      (fun _ => (u.positions : Set (Fin (2 ^ L))))
      (fun _ => widthFiveSaturationConstant * Real.sqrt (u.positions.card : ℝ)) := by
  simpa only [card_positions, Nat.cast_pow, Nat.cast_ofNat] using
    (supported_widthFive_nodeSaturation hL read τ u).supportedProfile

/-- The actual capped strict-saturation midpoint search for pure five-state
letters has a concrete clean profile `448 * fullDualConstant * √W`, with no
previous-width factors, saturation factors, or whole-program factors assumed.
Both vector families retain original-address support on the selected trace. -/
theorem widthFive_saturation_program_supported {letter : S → TMat 5}
    (hL : ∀ a, IsPure (letter a)) (read : X → Fin (2 ^ L) → S)
    (last : Bool) (a b : ℕ) (τ : ℝ) :
    HasSupportedProfile read
      (fun x => search last (fun u => saturationBit τ (u.product letter (read x)))
        a b (4 * (b - a)))
      (fun x => {i | ∃ u ∈ trace last
        (fun u => saturationBit τ (u.product letter (read x))) a b (4 * (b - a)),
        i ∈ u.positions})
      (fun _ => 448 * Tropical.WidthFourFullProduct.fullDualConstant *
        Real.sqrt ((b - a : ℕ) : ℝ)) := by
  have h := program_four_width_supported
    (fun x u => saturationBit τ (u.product letter (read x))) last a b
    widthFiveSaturationConstant widthFiveSaturationConstant_nonneg
    (fun u _ => (u.positions : Set (Fin (2 ^ L))))
    (NodeProgram.localSupportedProfiles_of_node _ _ _ _ (fiveState_node_supportedProfile hL read τ))
  exact h.mono (fun _ => le_of_eq (by unfold widthFiveSaturationConstant; ring))
    (fun _ => Set.Subset.refl _)

/-- Public or retained clipping preserves the same concrete five-state
midpoint profile, selected-trace support and original `4W` cap. Discovering
the cut is not included. -/
theorem widthFive_clipped_saturation_program_supported {letter : S → TMat 5}
    (hL : ∀ a, IsPure (letter a)) (read : X → Fin (2 ^ L) → S)
    (last : Bool) (a b cut : ℕ) (τ : ℝ) :
    HasSupportedProfile read
      (fun x => search last (fun u => saturationBit τ (u.product letter (read x)))
        a (min b cut) (4 * (b - a)))
      (fun x => {i | ∃ u ∈ trace last
        (fun u => saturationBit τ (u.product letter (read x))) a (min b cut) (4 * (b - a)),
        i ∈ u.positions})
      (fun _ => 448 * Tropical.WidthFourFullProduct.fullDualConstant *
        Real.sqrt ((b - a : ℕ) : ℝ)) := by
  have h := clipped_program_four_width_supported
    (fun x u => saturationBit τ (u.product letter (read x))) last a b cut
    widthFiveSaturationConstant widthFiveSaturationConstant_nonneg
    (fun u _ => (u.positions : Set (Fin (2 ^ L))))
    (NodeProgram.localSupportedProfiles_of_node _ _ _ _ (fiveState_node_supportedProfile hL read τ))
  exact h.mono (fun _ => le_of_eq (by unfold widthFiveSaturationConstant; ring))
    (fun _ => Set.Subset.refl _)

end MonoidProduct.DyadicNode.MidpointHullSearch
