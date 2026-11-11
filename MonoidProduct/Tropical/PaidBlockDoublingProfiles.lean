import MonoidProduct.Tropical.PaidBlockDoublingMass
import MonoidProduct.Tropical.PaidBlockLocatorProfiles

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Saturation-paid adaptive doubling profiles
These bounds use the actual adaptive program and its inputwise stopping radius.
-/
namespace MonoidProduct.DyadicNode.PaidBlockLocator

open Tropical.ExactHistory Tropical.LocalQuery

variable {L : ℕ} {σ X : Type} [Fintype σ] [DecidableEq σ] [Fintype X] [DecidableEq X]

/-- Supported previous-width full products pay every repeated original-node
call of adaptive doubling, giving `7168 C sqrt(2^T)` at an inputwise successful radius. -/
theorem saturation_doubling_profile_of_success {k : ℕ} {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsUtri (letter s)) (read : X → Fin (2 ^ L) → σ)
    (c cut : ℕ) (T : X → ℕ) (τ C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ x, T x ≤ L)
    (hs : ∀ x, complete (NodeProgram.run
      (fun u => saturationBit τ (u.product letter (read x)))
      (doublingRound L c cut (T x))).1 = true)
    (hleft : ∀ u : DyadicNode L, HasSupportedDual read
      (fun x => u.product (fun s => leadingPrincipal (letter s)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (C * Real.sqrt ((2 : ℝ) ^ u.height)))
    (hright : ∀ u : DyadicNode L, HasSupportedDual read
      (fun x => u.product (fun s => trailingPrincipal (letter s)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (C * Real.sqrt ((2 : ℝ) ^ u.height))) :
    HasProfile read
      (fun x => (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
        (doubling L c cut)).1)
      (fun x => 7168 * C * Real.sqrt ((2 : ℝ) ^ T x)) := by
  have hnode (u : DyadicNode L) : HasProfile read
      (fun x => saturationBit τ (u.product letter (read x)))
      (fun _ => (4 * C) * Real.sqrt (u.positions.card : ℝ)) := by
    simpa only [card_positions, Nat.cast_pow, Nat.cast_ofNat] using
      (supported_nodeSaturation_sqrt hL read τ C u (hleft u) (hright u)).hasProfile
  have h := doubling_profile_of_success
    (fun x u => saturationBit τ (u.product letter (read x))) c cut T hT hs
    (4 * C) (by positivity) (NodeProgram.localProfiles_of_node _ _ _ hnode)
  exact h.mono fun _ => le_of_eq (by ring)

/-- The concrete pure four-state base pays the complete adaptive boundary
execution without any previous-width factor premise. -/
theorem widthFour_doubling_profile_of_success {letter : σ → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (c cut : ℕ) (T : X → ℕ) (τ : ℝ) (hT : ∀ x, T x ≤ L)
    (hs : ∀ x, complete (NodeProgram.run
      (fun u => saturationBit τ (u.product letter (read x)))
      (doublingRound L c cut (T x))).1 = true) :
    HasProfile read
      (fun x => (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
        (doubling L c cut)).1)
      (fun x => 7168 * Tropical.WidthThree.fullDualConstant *
        Real.sqrt ((2 : ℝ) ^ T x)) := by
  have hnode (u : DyadicNode L) : HasProfile read
      (fun x => saturationBit τ (u.product letter (read x)))
      (fun _ => widthFourSaturationConstant * Real.sqrt (u.positions.card : ℝ)) := by
    simpa only [card_positions, Nat.cast_pow, Nat.cast_ofNat] using
      (supported_widthFour_nodeSaturation hL read τ u).hasProfile
  have h := doubling_profile_of_success
    (fun x u => saturationBit τ (u.product letter (read x))) c cut T hT hs
    widthFourSaturationConstant widthFourSaturationConstant_nonneg
    (NodeProgram.localProfiles_of_node _ _ _ hnode)
  exact h.mono fun _ => le_of_eq (by unfold widthFourSaturationConstant; ring)

/-- Pure four-state adaptive boundary discovery has the proved inputwise
`14336 fullDualConstant sqrt(D)` profile. All marking, radius, and geometric
premises are discharged from actual pure products and containing-block geometry.
The previously paid last hull remains an explicit retained context. -/
theorem widthFour_doubling_profile_mass {letter : σ → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (c : ℕ) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ))
    (hp : ∀ x, (c + 1 : ℝ) ∈
      (physicalFamily (Saturated letter (read x) τ) (h x)).logicalBlock (i x)) :
    HasProfile read
      (fun x => (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
        (doubling L c q.lo)).1)
      (fun x => 14336 * Tropical.WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))) := by
  have hnode (u : DyadicNode L) : HasProfile read
      (fun x => saturationBit τ (u.product letter (read x)))
      (fun _ => widthFourSaturationConstant * Real.sqrt (u.positions.card : ℝ)) := by
    simpa only [card_positions, Nat.cast_pow, Nat.cast_ofNat] using
      (supported_widthFour_nodeSaturation hL read τ u).hasProfile
  have hf := doubling_profile_mass
    (fun x u => saturationBit τ (u.product letter (read x)))
    (fun x => Saturated letter (read x) τ)
    (fun x => saturationBit_product_eq_true letter (read x) τ)
    (fun x => saturated_hereditary hL (read x) τ)
    (fun x => not_saturated_leaf hL (read x) τ)
    q hq h c i hi hp widthFourSaturationConstant widthFourSaturationConstant_nonneg
    (NodeProgram.localProfiles_of_node _ _ _ hnode)
  exact hf.mono fun _ => le_of_eq (by unfold widthFourSaturationConstant; ring)

end MonoidProduct.DyadicNode.PaidBlockLocator
