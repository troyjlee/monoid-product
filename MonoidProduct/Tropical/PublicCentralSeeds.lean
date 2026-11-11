import MonoidProduct.Tropical.PublicCellSeeds

set_option linter.style.header false

/-! # Central-quarter pivots under one common public seed

The retained host length selects a coordinate of a public seed table. The
output is a literal central lattice cell, with exactly the proved central law.
-/
namespace MonoidProduct.Tropical.PublicCellSeeds
open MonoidProduct.ColoredInversion
open scoped BigOperators

/-- The finite type of actual central-quarter lattice cells. -/
abbrev CentralCell (m : ℕ) := {p : Fin m // p ∈ centralPivots m}

/-- The central-cell outcome type never exceeds the ambient cell count. -/
theorem centralCell_card_le (m : ℕ) : Fintype.card (CentralCell m) ≤ m := by
  simpa only [Fintype.card_coe, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_le_card (Finset.subset_univ (centralPivots m)))

/-- A nontrivial host has at least one admissible central lattice cell. -/
theorem centralCell_nonempty {m : ℕ} (hm : 16 < m) : Nonempty (CentralCell m) := by
  obtain ⟨p, hp⟩ := centralPivots_nonempty hm
  exact ⟨⟨p, hp⟩⟩

/-- A public seed chooses a literal central cell at the retained host length. -/
noncomputable def central {N : ℕ} (r : Seed N) (m : ℕ)
    (hm : 16 < m) (hmN : m ≤ N) : Fin m := by
  let := centralCell_nonempty hm
  exact (draw r (CentralCell m) ((centralCell_card_le m).trans hmN)).val

/-- Every seed, not merely almost every seed, chooses a central cell. -/
theorem central_spec {N m : ℕ} (r : Seed N) (hm : 16 < m) (hmN : m ≤ N) :
    CentralPivot m (central r m hm hmN) := by
  let := centralCell_nonempty hm
  exact (mem_centralPivots _).mp
    (draw r (CentralCell m) ((centralCell_card_le m).trans hmN)).property

/-- The common public seed realizes exactly the finite central-pivot law,
including the lattice rounding already present in that law. -/
theorem central_mean {N m : ℕ} (hm : 16 < m) (hmN : m ≤ N) (f : Fin m → ℝ) :
    (∑ r : Seed N, weight (Seed N) r * f (central r m hm hmN)) =
      ∑ p, centralPivotWeight m p * f p := by
  let := centralCell_nonempty hm
  have h := draw_mean (N := N) (CentralCell m)
    ((centralCell_card_le m).trans hmN) (fun p => f p.val)
  change (∑ r : Seed N, weight (Seed N) r *
    f (draw r (CentralCell m) ((centralCell_card_le m).trans hmN)).val) = _
  rw [h, centralPivotWeight_sum]
  simp only [Fintype.card_coe, Finset.sum_coe_sort]

/-- Any central-pivot expected-load bound transfers to the same public law
used by all recursive host lengths. No sample-specific bound is introduced. -/
theorem central_load_le {N m : ℕ} (hm : 16 < m) (hmN : m ≤ N)
    (load : Fin m → ℝ) {C : ℝ}
    (h : (∑ p, centralPivotWeight m p * load p) ≤ C) :
    (∑ r : Seed N, weight (Seed N) r * load (central r m hm hmN)) ≤ C := by
  rw [central_mean]
  exact h

end MonoidProduct.Tropical.PublicCellSeeds
