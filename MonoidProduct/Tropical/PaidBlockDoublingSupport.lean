import MonoidProduct.Tropical.PaidBlockDoublingProfiles
import MonoidProduct.Tropical.NodeProgramSupport

set_option linter.style.header false
set_option linter.unusedDecidableInType false

/-! # Selected-trace supported adaptive mass profiles
No support from an unvisited branch or unattempted radius is added.
-/
namespace MonoidProduct.DyadicNode.PaidBlockLocator
open QuantumQueryComplexity MonoidProduct.Tropical.ExactHistory Tropical.LocalQuery
open MidpointHullSearch WindowHullSearch
variable {L : ℕ}

/-- Inputwise exact-history clean profile for the actual adaptive locator:
`3584 C sqrt(D(x))`. The retained last hull is fixed by prior history; the
marking family and containing block may vary with the input. -/
theorem doubling_supported_mass {I σ X : Type} [Fintype I] [DecidableEq I] [DecidableEq σ]
    [Fintype X] [DecidableEq X] {read : X → I → σ}
    (test : X → DyadicNode L → Bool) (S : X → DyadicNode L → Prop)
    (hexact : ∀ x u, test x u = true ↔ S x u)
    (hmono : ∀ x, Hereditary (S x)) (hleaf : ∀ x u, u.height = 0 → ¬ S x u)
    (q : DyadicNode L) (hq : ∀ x, Last (S x) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (S x)) (c : ℕ) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (S x))
    (hp : ∀ x, (c + 1 : ℝ) ∈ (physicalFamily (S x) (h x)).logicalBlock (i x))
    (C : ℝ) (hC : 0 ≤ C)
    (support : DyadicNode L → X → Set I)
    (hnode : NodeProgram.LocalSupportedProfiles read (doubling L c q.lo) test
      (fun u _ => C * Real.sqrt (u.positions.card : ℝ)) support) :
    HasSupportedProfile read (fun x => (NodeProgram.run (test x) (doubling L c q.lo)).1)
      (fun x => {j | ∃ u ∈ (NodeProgram.run (test x) (doubling L c q.lo)).2,
        j ∈ support u x})
      (fun x => 3584 * C * Real.sqrt ((physicalFamily (S x) (h x)).mass (i x))) := by
  classical
  have hf := NodeProgram.supported_run_trace (doubling L c q.lo) test
    (fun u _ => C * Real.sqrt (u.positions.card : ℝ)) support hnode
  apply hf.mono ?_ (fun _ => Set.Subset.refl _)
  intro x
  have hb := mul_le_mul_of_nonneg_left
    (doubling_sqrt_mass_bound (test x) (hexact x) (hmono x) (hleaf x)
      (hq x) (h x) (hi x) (hp x)) hC
  rw [List.sum_map_mul_left]
  nlinarith

variable {σ X : Type} [Fintype σ] [DecidableEq σ] [Fintype X] [DecidableEq X]

/-- Pure four-state adaptive boundary discovery has the proved inputwise
`14336 fullDualConstant sqrt(D)` profile. All marking, radius, and geometric
premises are discharged from actual pure products and containing-block geometry.
The previously paid last hull remains an explicit retained context. -/
theorem widthFour_doubling_supported_mass {letter : σ → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ : ℝ) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (c : ℕ) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ))
    (hp : ∀ x, (c + 1 : ℝ) ∈
      (physicalFamily (Saturated letter (read x) τ) (h x)).logicalBlock (i x)) :
    HasSupportedProfile read
      (fun x => (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
        (doubling L c q.lo)).1)
      (fun x => {j | ∃ u ∈ (NodeProgram.run
        (fun u => saturationBit τ (u.product letter (read x))) (doubling L c q.lo)).2,
        j ∈ u.positions})
      (fun x => 14336 * Tropical.WidthThree.fullDualConstant *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))) := by
  have hnode (u : DyadicNode L) : HasSupportedProfile read
      (fun x => saturationBit τ (u.product letter (read x)))
      (fun _ => (u.positions : Set (Fin (2 ^ L))))
      (fun _ => widthFourSaturationConstant * Real.sqrt (u.positions.card : ℝ)) := by
    simpa only [card_positions, Nat.cast_pow, Nat.cast_ofNat] using
      (supported_widthFour_nodeSaturation hL read τ u).supportedProfile
  have hf := doubling_supported_mass
    (fun x u => saturationBit τ (u.product letter (read x)))
    (fun x => Saturated letter (read x) τ)
    (fun x => saturationBit_product_eq_true letter (read x) τ)
    (fun x => saturated_hereditary hL (read x) τ)
    (fun x => not_saturated_leaf hL (read x) τ)
    q hq h c i hi hp widthFourSaturationConstant widthFourSaturationConstant_nonneg
    (fun u _ => (u.positions : Set (Fin (2 ^ L))))
    (NodeProgram.localSupportedProfiles_of_node _ _ _ _ hnode)
  exact hf.mono (fun _ => le_of_eq (by unfold widthFourSaturationConstant; ring))
    (fun _ => Set.Subset.refl _)

/-- Supported previous-width full-product factors pay the actual adaptive
locator at inputwise cost `14336 C sqrt(D)`, with both vector families supported
only on original positions visited by the complete accumulated trace. -/
theorem saturation_doubling_supported_mass {k : ℕ} {letter : σ → TMat (k + 4)}
    (hL : ∀ s, IsPure (letter s)) (read : X → Fin (2 ^ L) → σ)
    (τ C : ℝ) (hC : 0 ≤ C) (q : DyadicNode L)
    (hq : ∀ x, WindowHullSearch.Last (Saturated letter (read x) τ) 0 (2 ^ L) q)
    (h : ∀ x, 0 < hullCount (Saturated letter (read x) τ)) (c : ℕ) (i : X → ℕ)
    (hi : ∀ x, i x < hullCount (Saturated letter (read x) τ))
    (hp : ∀ x, (c + 1 : ℝ) ∈
      (physicalFamily (Saturated letter (read x) τ) (h x)).logicalBlock (i x))
    (hleft : ∀ u : DyadicNode L, HasSupportedDual read
      (fun x => u.product (fun s => leadingPrincipal (letter s)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (C * Real.sqrt ((2 : ℝ) ^ u.height)))
    (hright : ∀ u : DyadicNode L, HasSupportedDual read
      (fun x => u.product (fun s => trailingPrincipal (letter s)) (read x))
      (u.positions : Set (Fin (2 ^ L))) (C * Real.sqrt ((2 : ℝ) ^ u.height))) :
    HasSupportedProfile read
      (fun x => (NodeProgram.run (fun u => saturationBit τ (u.product letter (read x)))
        (doubling L c q.lo)).1)
      (fun x => {j | ∃ u ∈ (NodeProgram.run
        (fun u => saturationBit τ (u.product letter (read x))) (doubling L c q.lo)).2,
        j ∈ u.positions})
      (fun x => 14336 * C *
        Real.sqrt ((physicalFamily (Saturated letter (read x) τ) (h x)).mass (i x))) := by
  have hnode (u : DyadicNode L) : HasSupportedProfile read
      (fun x => saturationBit τ (u.product letter (read x)))
      (fun _ => (u.positions : Set (Fin (2 ^ L))))
      (fun _ => (4 * C) * Real.sqrt (u.positions.card : ℝ)) := by
    simpa only [card_positions, Nat.cast_pow, Nat.cast_ofNat] using
      (supported_nodeSaturation_sqrt (fun s => (hL s).toIsUtri) read τ C u
        (hleft u) (hright u)).supportedProfile
  have hf := doubling_supported_mass
    (fun x u => saturationBit τ (u.product letter (read x)))
    (fun x => Saturated letter (read x) τ)
    (fun x => saturationBit_product_eq_true letter (read x) τ)
    (fun x => saturated_hereditary hL (read x) τ)
    (fun x => not_saturated_leaf hL (read x) τ)
    q hq h c i hi hp (4 * C) (by positivity)
    (fun u _ => (u.positions : Set (Fin (2 ^ L))))
    (NodeProgram.localSupportedProfiles_of_node _ _ _ _ hnode)
  exact hf.mono (fun _ => le_of_eq (by ring))
    (fun _ => Set.Subset.refl _)

end MonoidProduct.DyadicNode.PaidBlockLocator
