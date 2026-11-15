import MonoidProduct.Tropical.Block.RootAuinger

set_option linter.style.header false

/-!
# Regressions for the reset-cascade form of Auinger's theorem

The one-bit cascade has exactly three elements, and a Jones monoid divides a cascade (the
converse direction of `ResetCascadeJones`).
-/

namespace MonoidProduct.BlockTriangular.RootAuingerChecks

open MonoidProduct.Jones MonoidProduct.KrohnRhodes

/-- The two constant maps of one bit are cascade maps. -/
private theorem const_mem_resetCascade_one (b : Bool) :
    (fun _ _ => b : Function.End (Fin 1 → Bool)) ∈ resetCascade 1 :=
  fun _ => ⟨fun _ => some b, fun _ _ _ => rfl, fun _ => rfl⟩

/-- The one-bit cascade is `{id, const true, const false}`. -/
theorem card_resetCascade_one : Nat.card (resetCascade 1) = 3 := by
  let e : Fin 3 → resetCascade 1 :=
    ![1, ⟨_, const_mem_resetCascade_one true⟩, ⟨_, const_mem_resetCascade_one false⟩]
  let code : resetCascade 1 → Bool × Bool := fun f =>
    (f.1 (fun _ => false) 0, f.1 (fun _ => true) 0)
  have he : Function.Bijective e := by
    refine ⟨fun i j hij => ?_, fun ⟨f, hf⟩ => ?_⟩
    · have h := congrArg code hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
    · rcases resetCascade_one_cases hf with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [← Nat.card_eq_of_bijective e he, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `J_4` divides a cascade of resets. -/
theorem jones_four_divides_cascade : ∃ n : ℕ, Divides (Diagram 4) (resetCascade n) :=
  krohnRhodes_aperiodic _

end MonoidProduct.BlockTriangular.RootAuingerChecks
