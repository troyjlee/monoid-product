import MonoidProduct.Tropical.NodeProgramSupport
import MonoidProduct.Tropical.NodeProgramProfilesMidpoint
import MonoidProduct.Tropical.DyadicMidpointClipping

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! Supported midpoint saturation access. The final factors retain the union
of original addresses of queried nodes on the input's actual execution trace. -/
namespace MonoidProduct.DyadicNode.MidpointHullSearch
open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory
open MonoidProduct.Tropical.LocalQuery
variable {L : ℕ} {I S X : Type} [Fintype I] [DecidableEq I] [DecidableEq S]
  [Fintype X] [DecidableEq X]

/-- Midpoint access preserves input-dependent node support with cost
`112 C √W`. Only the actual trace's node supports enter the final union. -/
theorem program_four_width_supported {read : X → I → S}
    (test : X → DyadicNode L → Bool) (last : Bool) (a b : ℕ)
    (C : ℝ) (hC : 0 ≤ C) (support : DyadicNode L → X → Set I)
    (hnode : NodeProgram.LocalSupportedProfiles read (program last L a b (4 * (b - a))) test
      (fun u _ => C * Real.sqrt (u.positions.card : ℝ)) support) :
    HasSupportedProfile read (fun x => search last (test x) a b (4 * (b - a)))
      (fun x => {i | ∃ u ∈ trace last (test x) a b (4 * (b - a)), i ∈ support u x})
      (fun _ => 112 * C * Real.sqrt ((b - a : ℕ) : ℝ)) := by
  have h := NodeProgram.supported_run_trace (program last L a b (4 * (b - a))) test
    (fun u _ => C * Real.sqrt (u.positions.card : ℝ)) support hnode
  have hr := h.ofKer (g := fun x => search last (test x) a b (4 * (b - a)))
    (fun x y => by simp only [run_program])
  apply hr.mono
  · intro x
    have hb := mul_le_mul_of_nonneg_left
      (program_four_width_sqrt_bound last (test x) a b) hC
    rw [List.sum_map_mul_left]
    nlinarith
  · intro x
    simp only [run_program]
    exact Set.Subset.refl _

/-- Public or retained clipping preserves input-dependent node support with cost
`112 C √W`. Only the actual trace's node supports enter the final union. -/
theorem clipped_program_four_width_supported {read : X → I → S}
    (test : X → DyadicNode L → Bool) (last : Bool) (a b cut : ℕ)
    (C : ℝ) (hC : 0 ≤ C) (support : DyadicNode L → X → Set I)
    (hnode : NodeProgram.LocalSupportedProfiles read
      (program last L a (min b cut) (4 * (b - a))) test
      (fun u _ => C * Real.sqrt (u.positions.card : ℝ)) support) :
    HasSupportedProfile read (fun x => search last (test x) a (min b cut) (4 * (b - a)))
      (fun x => {i | ∃ u ∈ trace last (test x) a (min b cut) (4 * (b - a)), i ∈ support u x})
      (fun _ => 112 * C * Real.sqrt ((b - a : ℕ) : ℝ)) := by
  have h := NodeProgram.supported_run_trace (program last L a (min b cut) (4 * (b - a))) test
    (fun u _ => C * Real.sqrt (u.positions.card : ℝ)) support hnode
  have hr := h.ofKer (g := fun x => search last (test x) a (min b cut) (4 * (b - a)))
    (fun x y => by simp only [run_program])
  apply hr.mono
  · intro x
    have hb := mul_le_mul_of_nonneg_left
      (clipped_program_four_width_sqrt_bound last (test x) a b cut) hC
    rw [List.sum_map_mul_left]
    nlinarith
  · intro x
    simp only [run_program]
    exact Set.Subset.refl _

/-- Actual strict-saturation midpoint search has supported clean factors of
cost `448 C√W`, constructed from the two supported previous-width principal
product factors at each node. Both resulting families vanish outside original
addresses in the actual selected trace. The width induction remains a premise. -/
theorem saturation_program_four_width_supported [Fintype S] {k : ℕ}
    {letter : S → TMat (k + 4)} (hL : ∀ a, IsUtri (letter a))
    (read : X → Fin (2 ^ L) → S) (last : Bool) (a b : ℕ)
    (τ C : ℝ) (hC : 0 ≤ C)
    (hleft : ∀ u : DyadicNode L, HasSupportedDual read
      (fun x => u.product (fun s => leadingPrincipal (letter s)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (C * Real.sqrt ((2 : ℝ) ^ u.height)))
    (hright : ∀ u : DyadicNode L, HasSupportedDual read
      (fun x => u.product (fun s => trailingPrincipal (letter s)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (C * Real.sqrt ((2 : ℝ) ^ u.height))) :
    HasSupportedProfile read
      (fun x => search last (fun u => saturationBit τ (u.product letter (read x)))
        a b (4 * (b - a)))
      (fun x => {i | ∃ u ∈ trace last
        (fun u => saturationBit τ (u.product letter (read x))) a b (4 * (b - a)),
        i ∈ u.positions})
      (fun _ => 448 * C * Real.sqrt ((b - a : ℕ) : ℝ)) := by
  have hnode (u : DyadicNode L) : HasSupportedProfile read
      (fun x => saturationBit τ (u.product letter (read x)))
      (fun _ => (u.positions : Set (Fin (2 ^ L))))
      (fun _ => (4 * C) * Real.sqrt (u.positions.card : ℝ)) := by
    simpa only [card_positions, Nat.cast_pow, Nat.cast_ofNat] using
      (supported_nodeSaturation_sqrt hL read τ C u (hleft u) (hright u)).supportedProfile
  have h := program_four_width_supported
    (fun x u => saturationBit τ (u.product letter (read x))) last a b
    (4 * C) (by positivity) (fun u _ => (u.positions : Set (Fin (2 ^ L))))
    (NodeProgram.localSupportedProfiles_of_node _ _ _ _ hnode)
  exact h.mono (fun _ => le_of_eq (by ring)) (fun _ => Set.Subset.refl _)
end MonoidProduct.DyadicNode.MidpointHullSearch
