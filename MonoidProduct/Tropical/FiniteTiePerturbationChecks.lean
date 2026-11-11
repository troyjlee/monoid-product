import MonoidProduct.Tropical.FiniteTiePerturbation

set_option linter.style.header false

/-! Axiom guards and boundary regressions for public finite perturbations. -/

/-- info: 'MonoidProduct.Tropical.FiniteTiePerturbation.exists_gap_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.FiniteTiePerturbation.exists_gap_scale

/-- info: 'MonoidProduct.Tropical.FiniteTiePerturbation.score_lt_of_value_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.FiniteTiePerturbation.score_lt_of_value_lt

/-- info: 'MonoidProduct.Tropical.FiniteTiePerturbation.score_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.FiniteTiePerturbation.score_lt_iff

/-- info: 'MonoidProduct.Tropical.FiniteTiePerturbation.score_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.FiniteTiePerturbation.score_eq_iff

/-- info: 'MonoidProduct.Tropical.FiniteTiePerturbation.radixTripleCode_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.FiniteTiePerturbation.radixTripleCode_lt

/-- info: 'MonoidProduct.Tropical.FiniteTiePerturbation.radixTripleCode_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.FiniteTiePerturbation.radixTripleCode_lt_iff

/-- info: 'MonoidProduct.Tropical.FiniteTiePerturbation.radixTripleCode_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.FiniteTiePerturbation.radixTripleCode_injective

open MonoidProduct.Tropical.FiniteTiePerturbation

example : ∃ δ > (0 : ℝ), ∀ a b : Fin 0, (a.val : ℝ) < b.val →
    δ * 0 < (b.val : ℝ) - a.val := by simpa using exists_gap_scale (fun a : Fin 0 => (a.val : ℝ)) 0

example (v : ℝ) (M : ℕ) : ∃ δ > (0 : ℝ), ∀ a _b : Unit,
    (fun _ : Unit => v) a < v → δ * M < v - v :=
  exists_gap_scale (fun _ : Unit => v) M

example : ∃ δ > (0 : ℝ), ∀ a b : Fin 3,
    -(a.val : ℝ) < -(b.val : ℝ) → δ * 10 < -(b.val : ℝ) - -(a.val : ℝ) :=
  exists_gap_scale (fun a : Fin 3 => -(a.val : ℝ)) 10

example : radixTripleCode 3 0 1 2 < radixTripleCode 3 1 0 0 := by decide

/-- info: 'MonoidProduct.Tropical.FiniteTiePerturbation.sup_le_of_pairwise_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.FiniteTiePerturbation.sup_le_of_pairwise_order

/-- info: 'MonoidProduct.Tropical.FiniteTiePerturbation.sup_eq_iff_of_pairwise_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MonoidProduct.Tropical.FiniteTiePerturbation.sup_eq_iff_of_pairwise_order
