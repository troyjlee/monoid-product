import MonoidProduct.Tropical.PaidBlockLocatorRound
import MonoidProduct.Tropical.NodeProgramSupport
import MonoidProduct.Tropical.SaturationFactorsWidthFour

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Supported saturation-paid two-sided locator rounds

The bounds below pay for every node call of the actual clipped round, on the
unchanged original read map, retaining both vector families only on original
addresses in the actual selected trace. General width uses supported previous-width
full-product factors, while four-state pure letters use the proved concrete
width-three base and have no product-factor premise. Obtaining the retained
cut, repeated-round stopping, and a block-mass budget are separate obligations.
-/

namespace MonoidProduct.DyadicNode.PaidBlockLocator

open Tropical.ExactHistory Tropical.LocalQuery

variable {L : ℕ} {σ X : Type} [Fintype σ] [DecidableEq σ] [Fintype X] [DecidableEq X]

/-- The two-sided locator round preserves the input-selected trace-support
union with clean cost `224 C√W`. No support on unselected branches is added. -/
theorem round_supported {I : Type} [Fintype I] [DecidableEq I]
    {read : X → I → σ} (test : X → DyadicNode L → Bool) (a c b cut : ℕ)
    (hac : a ≤ c) (hcb : c ≤ b) (C : ℝ) (hC : 0 ≤ C)
    (support : DyadicNode L → X → Set I)
    (hnode : NodeProgram.LocalSupportedProfiles read (round L a c b cut) test
      (fun u _ => C * Real.sqrt (u.positions.card : ℝ)) support) :
    HasSupportedProfile read (fun x => (NodeProgram.run (test x) (round L a c b cut)).1)
      (fun x => {i | ∃ u ∈ (NodeProgram.run (test x) (round L a c b cut)).2,
        i ∈ support u x})
      (fun _ => 224 * C * Real.sqrt ((b - a : ℕ) : ℝ)) := by
  have h := NodeProgram.supported_run_trace (round L a c b cut) test
    (fun u _ => C * Real.sqrt (u.positions.card : ℝ)) support hnode
  apply h.mono ?_ (fun _ => Set.Subset.refl _)
  intro x
  have hb := mul_le_mul_of_nonneg_left (round_sqrt_bound (test x) a c b cut hac hcb) hC
  rw [List.sum_map_mul_left]
  nlinarith

/-- Two supported previous-width full-product factors pay each actual node
saturation call, giving `896 C sqrt(b-a)` for both boundary outputs together.
The cut is public or fixed by a retained exact history. -/
theorem saturation_round_supported {k : ℕ} {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsUtri (letter s)) (read : X → Fin (2 ^ L) → σ)
    (a c b cut : ℕ) (hac : a ≤ c) (hcb : c ≤ b) (τ C : ℝ) (hC : 0 ≤ C)
    (hleft : ∀ u : DyadicNode L, HasSupportedDual read
      (fun x => u.product (fun s => leadingPrincipal (letter s)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (C * Real.sqrt ((2 : ℝ) ^ u.height)))
    (hright : ∀ u : DyadicNode L, HasSupportedDual read
      (fun x => u.product (fun s => trailingPrincipal (letter s)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (C * Real.sqrt ((2 : ℝ) ^ u.height))) :
    HasSupportedProfile read
      (fun x => (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
        (round L a c b cut)).1)
      (fun x => {i | ∃ u ∈ (NodeProgram.run
        (fun u => saturationBit τ (u.product letter (read x))) (round L a c b cut)).2,
        i ∈ u.positions})
      (fun _ => 896 * C * Real.sqrt ((b - a : ℕ) : ℝ)) := by
  have hnode (u : DyadicNode L) : HasSupportedProfile read
      (fun x => saturationBit τ (u.product letter (read x)))
      (fun _ => (u.positions : Set (Fin (2 ^ L))))
      (fun _ => (4 * C) * Real.sqrt (u.positions.card : ℝ)) := by
    simpa only [card_positions, Nat.cast_pow, Nat.cast_ofNat] using
      (supported_nodeSaturation_sqrt hL read τ C u (hleft u) (hright u)).supportedProfile
  have h := round_supported (fun x u => saturationBit τ (u.product letter (read x)))
    a c b cut hac hcb (4 * C) (by positivity)
    (fun u _ => (u.positions : Set (Fin (2 ^ L))))
    (NodeProgram.localSupportedProfiles_of_node _ _ _ _ hnode)
  exact h.mono (fun _ => le_of_eq (by ring)) (fun _ => Set.Subset.refl _)

/-- Unconditional pure four-state bound for both outputs of the actual paid
round: `896 fullDualConstant sqrt(b-a)`. No prior-width or saturation factors
are assumed. This is local boundary access, not a full four-state product bound. -/
theorem widthFour_round_supported {letter : σ → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (a c b cut : ℕ) (hac : a ≤ c) (hcb : c ≤ b) (τ : ℝ) :
    HasSupportedProfile read
      (fun x => (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
        (round L a c b cut)).1)
      (fun x => {i | ∃ u ∈ (NodeProgram.run
        (fun u => saturationBit τ (u.product letter (read x))) (round L a c b cut)).2,
        i ∈ u.positions})
      (fun _ => 896 * Tropical.WidthThree.fullDualConstant *
        Real.sqrt ((b - a : ℕ) : ℝ)) := by
  have hnode (u : DyadicNode L) : HasSupportedProfile read
      (fun x => saturationBit τ (u.product letter (read x)))
      (fun _ => (u.positions : Set (Fin (2 ^ L))))
      (fun _ => widthFourSaturationConstant * Real.sqrt (u.positions.card : ℝ)) := by
    simpa only [card_positions, Nat.cast_pow, Nat.cast_ofNat] using
      (supported_widthFour_nodeSaturation hL read τ u).supportedProfile
  have h := round_supported (fun x u => saturationBit τ (u.product letter (read x)))
    a c b cut hac hcb widthFourSaturationConstant widthFourSaturationConstant_nonneg
    (fun u _ => (u.positions : Set (Fin (2 ^ L))))
    (NodeProgram.localSupportedProfiles_of_node _ _ _ _ hnode)
  exact h.mono (fun _ => le_of_eq (by unfold widthFourSaturationConstant; ring))
    (fun _ => Set.Subset.refl _)

end MonoidProduct.DyadicNode.PaidBlockLocator
