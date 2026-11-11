import MonoidProduct.Tropical.NodeProgramProfiles
import MonoidProduct.Tropical.DyadicMidpointPrograms
import MonoidProduct.Tropical.SaturationFactors

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Paid clean profiles for capped midpoint-hull programs

This joins the explicit midpoint program, the exact-history composition
bridge, and the concrete two-principal-product saturation factors. The
previous-width full-product factors remain explicit premises. All composed
profiles use the original physical read map; zero support for the composed
program is not asserted here. Node factors separately retain their support.
-/

namespace MonoidProduct.DyadicNode.MidpointHullSearch

open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory
open MonoidProduct.Tropical.LocalQuery

variable {L : ℕ} {I S X : Type} [Fintype I] [DecidableEq I] [DecidableEq S]
  [Fintype X] [DecidableEq X]

/-- Capped midpoint access costs `112 C √W` from individual `C√|u|`
node profiles. Whole-window and both crossing phases form a single retained
transcript, and its only final output mask contributes a factor two. -/
theorem program_four_width_profile {read : X → I → S}
    (test : X → DyadicNode L → Bool) (last : Bool) (a b : ℕ)
    (C : ℝ) (hC : 0 ≤ C)
    (hnode : NodeProgram.LocalProfiles read (program last L a b (4 * (b - a))) test
      (fun u _ => C * Real.sqrt (u.positions.card : ℝ))) :
    HasProfile read (fun x => search last (test x) a b (4 * (b - a)))
      (fun _ => 112 * C * Real.sqrt ((b - a : ℕ) : ℝ)) := by
  have h := NodeProgram.profile_run_bound (program last L a b (4 * (b - a))) test
    (fun u _ => C * Real.sqrt (u.positions.card : ℝ)) hnode
    (fun _ => C * (56 * Real.sqrt ((b - a : ℕ) : ℝ))) (fun x => by
      rw [List.sum_map_mul_left]
      exact mul_le_mul_of_nonneg_left (program_four_width_sqrt_bound last (test x) a b) hC)
  have hr := h.ofKer (g := fun x => search last (test x) a b (4 * (b - a)))
    (fun x y => by simp only [run_program])
  exact hr.mono fun _ => le_of_eq (by ring)

/-- Actual strict-saturation midpoint access from two previous-width full
node-product factors of load `C√|u|` each. The resulting `448 C√W` clean
profile assumes neither a saturation oracle factor nor a whole-search factor.
The previous-width factors must include their top entries; no width induction
or zero support for the composed search is claimed. -/
theorem saturation_program_four_width_profile [Fintype S] {k : ℕ}
    {letter : S → TMat (k + 4)} (hL : ∀ a, IsUtri (letter a))
    (read : X → Fin (2 ^ L) → S) (last : Bool) (a b : ℕ)
    (τ C : ℝ) (hC : 0 ≤ C)
    (hleft : ∀ u : DyadicNode L, HasSupportedDual read
      (fun x => u.product (fun s => leadingPrincipal (letter s)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (C * Real.sqrt ((2 : ℝ) ^ u.height)))
    (hright : ∀ u : DyadicNode L, HasSupportedDual read
      (fun x => u.product (fun s => trailingPrincipal (letter s)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (C * Real.sqrt ((2 : ℝ) ^ u.height))) :
    HasProfile read
      (fun x => search last (fun u => saturationBit τ (u.product letter (read x)))
        a b (4 * (b - a)))
      (fun _ => 448 * C * Real.sqrt ((b - a : ℕ) : ℝ)) := by
  have hnode (u : DyadicNode L) : HasProfile read
      (fun x => saturationBit τ (u.product letter (read x)))
      (fun _ => (4 * C) * Real.sqrt (u.positions.card : ℝ)) := by
    simpa only [card_positions, Nat.cast_pow, Nat.cast_ofNat] using
      (supported_nodeSaturation_sqrt hL read τ C u (hleft u) (hright u)).hasProfile
  have h := program_four_width_profile
    (fun x u => saturationBit τ (u.product letter (read x))) last a b
    (4 * C) (by positivity)
    (NodeProgram.localProfiles_of_node _ _ _ hnode)
  exact h.mono fun _ => le_of_eq (by ring)

end MonoidProduct.DyadicNode.MidpointHullSearch
