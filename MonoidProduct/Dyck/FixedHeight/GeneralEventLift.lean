import MonoidProduct.Dyck.FixedHeight.GeneralEventSemantics

set_option linter.style.header false
set_option linter.unusedSectionVars false

namespace MonoidProduct.FixedHeight

/-- Lift a surviving normal form by leaving its three coordinates unchanged. -/
def generalLift {q : ℕ} : DyckNF q → DyckNF (q + 1)
  | .zero => .zero
  | .live t => .live ⟨t.a, t.b, t.e, by have := t.budget; omega, t.lower, t.upper⟩

/-- Peeling loses no information away from its zero fibre. -/
theorem generalLift_peel {q : ℕ} (p : DyckNF (q + 1))
    (h : peel p ≠ DyckNF.zero) : generalLift (peel p) = p := by
  cases p with
  | zero => exact False.elim (h rfl)
  | live t =>
    have ht : t.a + t.b ≤ q := by
      by_contra hn
      exact h (peel_live_of_lt (by omega))
    rw [peel_live_of_le ht]
    rfl

/-- Every original physical letter commutes with peeling, including height zero. -/
theorem general_peel_lazyLetter (q : ℕ) (a : LazyLetter) :
    peel (lazyLetter (q + 1) a) = lazyLetter q a := by
  cases a with
  | none => exact peel_one
  | some b =>
    cases q with
    | zero => cases b <;> decide
    | succ q =>
      cases b <;> simp only [lazyLetter, dyckLetter, show 1 ≤ q + 1 by omega,
        show 1 ≤ q + 1 + 1 by omega, dite_true] <;>
        rw [peel_live_of_le (by simp [upT, downT])] <;> rfl

/-- Peeling a physical interval is its exact product at the lower height. -/
theorem general_peel_physicalProduct (q : ℕ) (x : ℕ → LazyLetter) (J : M2.Window) :
    peel (physicalProduct (q + 1) x J) = physicalProduct q x J := by
  change peelHom q _ = _
  rw [physicalProduct, map_list_prod, List.map_map]
  simp only [Function.comp_def, peelHom, MonoidHom.coe_mk, OneHom.coe_mk,
    general_peel_lazyLetter, physicalProduct]

/-- The lower-height product uniquely reconstructs an event-free physical piece. -/
theorem physicalProduct_succ_of_no_event (q : ℕ) (x : ℕ → LazyLetter) (J : M2.Window)
    (h : ¬ ∃ e, IsEvent x q e ∧ e.Within J) :
    physicalProduct (q + 1) x J = generalLift (physicalProduct q x J) := by
  have hn := (physicalProduct_q_ne_zero_iff_no_event q x J).mpr h
  rw [← general_peel_physicalProduct q x J] at hn ⊢
  exact (generalLift_peel _ hn).symm

/-- The forced input state of a signed level-q hull in height q+1. -/
def generalHullInput (q : ℕ) (b : Bool) : Fin (q + 2) := if b then ⟨q+1, by omega⟩ else 0

/-- The forced output state of a signed level-q hull in height q+1. -/
def generalHullOutput (q : ℕ) (b : Bool) : Fin (q + 2) := if b then 0 else ⟨q+1, by omega⟩

end MonoidProduct.FixedHeight
