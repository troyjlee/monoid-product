import MonoidProduct.Tropical.PaidPhysicalPayload

set_option linter.style.header false

/-! Regressions for physical source decoding and retained canonical records. -/
namespace MonoidProduct.DyadicNode.PaidPhysicalPayloadChecks
open PaidPhysicalPayload PaidBlockLocator Tropical.LocalQuery

private def shifted : DyadicNode 3 := ⟨1, 2, by decide, by decide⟩

-- A physical source is the right endpoint, not the logical midpoint.
example : source (.hull shifted) = 6 := by decide
example : (Boundary.hull shifted).coordinate / 2 = 5 := by decide
example : source (Boundary.left : Boundary 3) = 0 := rfl
example : source (Boundary.right : Boundary 3) = 8 := by decide

example {σ : Type} [Fintype σ] [DecidableEq σ]
    (letter : σ → TMat 4) (τ : ℝ) (x : Fin 8 → σ) :
    (payload letter τ 4 shifted (by decide) x).1.2 =
      PaidCanonical.hull letter τ shifted (by decide) x := rfl

example : Real.sqrt 8 ≤ 2 * Real.sqrt 4 :=
  sqrt_le_two_sqrt (by norm_num) (by norm_num)

#print axioms source_physicalBoundary
#print axioms source_le_hull
#print axioms source_gap_hullFree
#print axioms source_gap_length_le
#print axioms sqrt_le_two_sqrt
#print axioms supported_payload
#print axioms payload_exact
#print axioms supported_intrinsic_payload
#print axioms intrinsic_payload_exact

end MonoidProduct.DyadicNode.PaidPhysicalPayloadChecks
