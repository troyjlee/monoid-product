import MonoidProduct.Tropical.NodeProgramProfilesMidpoint
import MonoidProduct.Tropical.DyadicMidpointClipping

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Paid profiles with a retained clipping boundary

A public or already retained boundary clips the unknown midpoint search.
The original cap and original window budget are retained even when clipping
empties the window. Obtaining or validating that boundary is not free and is
not performed here. The cost statements compose actual node factors; the
separate clipping semantics identifies when the excluded hull is the known last.
-/

namespace MonoidProduct.DyadicNode.MidpointHullSearch

open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory
open MonoidProduct.Tropical.LocalQuery

variable {L : ℕ} {I S X : Type} [Fintype I] [DecidableEq I] [DecidableEq S]
  [Fintype X] [DecidableEq X]

/-- Exact clipping retains a `112C√W` composed profile, with the original cap
`4W` and full trace multiplicity. The cut is public or fixed by a retained
history, not discovered without cost. Composed zero support is not asserted. -/
theorem clipped_program_four_width_profile {read : X → I → S}
    (test : X → DyadicNode L → Bool) (last : Bool) (a b cut : ℕ)
    (C : ℝ) (hC : 0 ≤ C)
    (hnode : NodeProgram.LocalProfiles read
      (program last L a (min b cut) (4 * (b - a))) test
      (fun u _ => C * Real.sqrt (u.positions.card : ℝ))) :
    HasProfile read (fun x => search last (test x) a (min b cut) (4 * (b - a)))
      (fun _ => 112 * C * Real.sqrt ((b - a : ℕ) : ℝ)) := by
  have h := NodeProgram.profile_run_bound
    (program last L a (min b cut) (4 * (b - a))) test
    (fun u _ => C * Real.sqrt (u.positions.card : ℝ)) hnode
    (fun _ => C * (56 * Real.sqrt ((b - a : ℕ) : ℝ))) (fun x => by
      rw [List.sum_map_mul_left]
      exact mul_le_mul_of_nonneg_left
        (clipped_program_four_width_sqrt_bound last (test x) a b cut) hC)
  have hr := h.ofKer (g := fun x => search last (test x) a (min b cut) (4 * (b - a)))
    (fun x y => by simp only [run_program])
  exact hr.mono fun _ => le_of_eq (by ring)

/-- A retained clipping boundary and two actual supported previous-width full
products per node give the strict-saturation midpoint profile `448C√W`.
No saturation or search factor is assumed. Previous-width full products remain
explicit, and canonical hull semantics separately requires pure letters. -/
theorem clipped_saturation_program_four_width_profile [Fintype S] {k : ℕ}
    {letter : S → TMat (k + 4)} (hL : ∀ a, IsUtri (letter a))
    (read : X → Fin (2 ^ L) → S) (last : Bool) (a b cut : ℕ)
    (τ C : ℝ) (hC : 0 ≤ C)
    (hleft : ∀ u : DyadicNode L, HasSupportedDual read
      (fun x => u.product (fun s => leadingPrincipal (letter s)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (C * Real.sqrt ((2 : ℝ) ^ u.height)))
    (hright : ∀ u : DyadicNode L, HasSupportedDual read
      (fun x => u.product (fun s => trailingPrincipal (letter s)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (C * Real.sqrt ((2 : ℝ) ^ u.height))) :
    HasProfile read
      (fun x => search last (fun u => saturationBit τ (u.product letter (read x)))
        a (min b cut) (4 * (b - a)))
      (fun _ => 448 * C * Real.sqrt ((b - a : ℕ) : ℝ)) := by
  have hnode (u : DyadicNode L) : HasProfile read
      (fun x => saturationBit τ (u.product letter (read x)))
      (fun _ => (4 * C) * Real.sqrt (u.positions.card : ℝ)) := by
    simpa only [card_positions, Nat.cast_pow, Nat.cast_ofNat] using
      (supported_nodeSaturation_sqrt hL read τ C u (hleft u) (hright u)).hasProfile
  have h := clipped_program_four_width_profile
    (fun x u => saturationBit τ (u.product letter (read x))) last a b cut
    (4 * C) (by positivity)
    (NodeProgram.localProfiles_of_node _ _ _ hnode)
  exact h.mono fun _ => le_of_eq (by ring)

end MonoidProduct.DyadicNode.MidpointHullSearch
