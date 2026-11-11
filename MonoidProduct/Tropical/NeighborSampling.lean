import MonoidProduct.Tropical.NeighborPotential
import MonoidProduct.Stock.ColoredPrimaryAverage

set_option linter.style.header false

/-!
# Actual lattice sampling for hidden-neighbor OR

A finite map from logical lattice cells to blocks induces its distribution by
counting genuine cells, not by granting a random hidden block. These identities
supply the auxiliary moments and central-quarter load averaging in
`constant.tex`, Lemma `ut-hidden-or`. Discovering the block containing the sampled
cell remains a paid operation; the map here describes its correct output.
-/

namespace MonoidProduct.Tropical.NeighborSampling

open scoped BigOperators
open NeighborPotential
open MonoidProduct.ColoredInversion

variable {N b : ℕ}

/-- The mass of a block is its actual number of assigned logical lattice cells. -/
def cellMass (block : Fin N → Fin b) (i : Fin b) : ℝ :=
  (Finset.univ.filter fun p => block p = i).card

/-- Fiber cardinalities are nonnegative, including any empty fibers. -/
theorem cellMass_nonneg (block : Fin N → Fin b) (i : Fin b) :
    0 ≤ cellMass block i := by unfold cellMass; positivity

/-- Every block contains at most all the host's lattice cells. -/
theorem cellMass_le (block : Fin N → Fin b) (i : Fin b) :
    cellMass block i ≤ N := by
  unfold cellMass
  exact_mod_cast (show (Finset.univ.filter fun p => block p = i).card ≤ N from
    (Finset.card_filter_le _ _).trans (by simp))

/-- Summing a block-dependent quantity over cells counts each block with its
actual mass. This does not enumerate blocks as an algorithmic operation. -/
theorem sum_by_block (block : Fin N → Fin b) (f : Fin b → ℝ) :
    (∑ p, f (block p)) = ∑ i, cellMass block i * f i := by
  classical
  calc
    _ = ∑ p, ∑ i, if block p = i then f i else 0 := by simp
    _ = ∑ i, ∑ p, if block p = i then f i else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      simp [cellMass]

/-- The actual cell masses partition the full host length. -/
theorem sum_cellMass (block : Fin N → Fin b) :
    (∑ i, cellMass block i) = N := by
  simpa using (sum_by_block block (fun _ => 1)).symm

/-- The potential of actual cell fibers lies between zero and the host root bound. -/
theorem cell_potential_bounds (block : Fin N → Fin b) :
    0 ≤ (∑ i, massPotential (cellMass block i)) ∧
      (∑ i, massPotential (cellMass block i)) ≤ (N : ℝ) * Real.sqrt N := by
  constructor
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (cellMass_nonneg block i) (Real.sqrt_nonneg _)
  · calc
      _ ≤ ∑ i, cellMass block i * Real.sqrt N :=
        Finset.sum_le_sum fun i _ => erased_potential_le
          (cellMass_nonneg block i) (cellMass_le block i)
      _ = _ := by rw [← Finset.sum_mul, sum_cellMass]

/-- The uniform distribution is on genuine logical cells, before any block is located. -/
noncomputable def uniformWeight (N : ℕ) (_ : Fin N) : ℝ := 1 / N

/-- Uniform cell weights are nonnegative. -/
theorem uniformWeight_nonneg (p : Fin N) : 0 ≤ uniformWeight N p := by
  unfold uniformWeight; positivity

/-- A nonempty logical host supplies a normalized finite cell law. -/
theorem uniformWeight_total (hN : 0 < N) : (∑ p : Fin N, uniformWeight N p) = 1 := by
  simp [uniformWeight, ne_of_gt (Nat.cast_pos.mpr hN : (0 : ℝ) < N)]

/-- Weighted cell expectations are exactly arithmetic means. -/
theorem uniformWeight_sum (f : Fin N → ℝ) :
    (∑ p, uniformWeight N p * f p) = (∑ p, f p) / N := by
  simp only [uniformWeight, one_div, ← Finset.mul_sum]
  ring

/-- Uniform cell sampling induces normalized block-mass weights. -/
theorem cellMass_weights_sum (block : Fin N → Fin b) (hN : 0 < N) :
    (∑ i, cellMass block i / N) = 1 :=
  mass_weights_sum_one _ (Nat.cast_pos.mpr hN) (sum_cellMass block)

/-- The square-root block load summed over actual cells equals the potential. -/
theorem sum_root_load (block : Fin N → Fin b) :
    (∑ p, Real.sqrt (cellMass block (block p))) =
      ∑ i, massPotential (cellMass block i) := by
  simpa [massPotential] using sum_by_block block (fun i => Real.sqrt (cellMass block i))

/-- An auxiliary sample on a genuine uniform logical cell is between zero and one. -/
theorem auxiliary_range (block : Fin N → Fin b) (hN : 0 < N) (p : Fin N) :
    0 ≤ Real.sqrt (cellMass block (block p) / N) ∧
      Real.sqrt (cellMass block (block p) / N) ≤ 1 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have h := (div_le_one (Nat.cast_pos.mpr hN : (0 : ℝ) < N)).mpr
    (cellMass_le block (block p))
  simpa using Real.sqrt_le_sqrt h

/-- The first auxiliary moment is the block potential divided by `N^(3/2)`;
its law is obtained from actual uniformly sampled cells. -/
theorem auxiliary_mean (block : Fin N → Fin b) (hN : 0 < N) :
    (∑ p, Real.sqrt (cellMass block (block p) / N)) / N =
      (∑ i, massPotential (cellMass block i)) / (N * Real.sqrt N) := by
  rw [sum_by_block block (fun i => Real.sqrt (cellMass block i / N)), Finset.sum_div]
  have he := auxiliary_first_moment (cellMass block) (cellMass_nonneg block)
    (Nat.cast_pos.mpr hN)
  convert he using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The second auxiliary moment is bounded by the first for the same cell law. -/
theorem auxiliary_second_moment (block : Fin N → Fin b) (hN : 0 < N) :
    (∑ p, Real.sqrt (cellMass block (block p) / N) ^ 2) / N ≤
      (∑ p, Real.sqrt (cellMass block (block p) / N)) / N := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro p _
  obtain ⟨h0, h1⟩ := auxiliary_range block hN p
  nlinarith

/-- Uniform auxiliary location costs the potential per host length, when
locating the selected block costs at most `C` times its own square-root mass. -/
theorem auxiliary_load_le (block : Fin N → Fin b)
    (load : Fin N → ℝ) {C : ℝ}
    (hload : ∀ p, load p ≤ C * Real.sqrt (cellMass block (block p))) :
    (∑ p, load p) / N ≤ C * (∑ i, massPotential (cellMass block i)) / N := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ p, C * Real.sqrt (cellMass block (block p)) :=
      Finset.sum_le_sum fun p _ => hload p
    _ = _ := by rw [← Finset.mul_sum, sum_root_load]

/-- For a nonnegative block load, actual central-quarter sampling costs at most
`8/N` times its mass-weighted sum. The factor eight handles lattice rounding. -/
theorem central_load_le (block : Fin N → Fin b) (hN : 16 < N)
    (load : Fin b → ℝ) (hload : ∀ i, 0 ≤ load i) :
    (∑ p, centralPivotWeight N p * load (block p)) ≤
      8 * (∑ i, cellMass block i * load i) / N := by
  rw [centralPivotWeight_sum]
  have hc : (0 : ℝ) < (centralPivots N).card := by
    exact_mod_cast Finset.card_pos.mpr (centralPivots_nonempty hN)
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hcard : (N : ℝ) ≤ 8 * (centralPivots N).card := by
    exact_mod_cast centralPivots_card hN
  have hsum : (∑ p ∈ centralPivots N, load (block p)) ≤
      ∑ i, cellMass block i * load i := by
    rw [← sum_by_block]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun p _ _ => hload (block p))
  have hnonneg : 0 ≤ ∑ i, cellMass block i * load i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (cellMass_nonneg block i) (hload i)
  apply (div_le_div_iff₀ hc hn).mpr
  nlinarith [mul_le_mul_of_nonneg_right hsum hn.le,
    mul_le_mul_of_nonneg_left hcard hnonneg]

/-- The three-direction neighbor-load bound yields a concrete central-pivot
average `24 C P/N`. The weighted load premise includes paid payloads and validation. -/
theorem central_neighbor_load_le (block : Fin N → Fin b) (hN : 16 < N)
    (load : Fin b → ℝ) (hload : ∀ i, 0 ≤ load i) {C : ℝ}
    (hweighted : (∑ i, cellMass block i * load i) ≤
      3 * C * ∑ i, massPotential (cellMass block i)) :
    (∑ p, centralPivotWeight N p * load (block p)) ≤
      24 * C * (∑ i, massPotential (cellMass block i)) / N := by
  apply (central_load_le block hN load hload).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith

/-- A central logical cell in a whole erased block leaves children of size at
most three quarters of the host. No stock compatibility predicate is needed. -/
theorem central_block_contraction {p : Fin N} {l r : ℕ}
    (hp : CentralPivot N p) (hl : l ≤ p.val) (hr : p.val < r) (hrN : r ≤ N) :
    4 * l ≤ 3 * N ∧ 4 * (N - r) ≤ 3 * N := by
  unfold CentralPivot at hp
  omega

/-- Erasing at most one eighth of the host around a central cell leaves both
whole-block children of length at least one quarter of the host. -/
theorem central_small_block_lower {p : Fin N} {l r : ℕ}
    (hp : CentralPivot N p) (hl : l ≤ p.val) (hr : p.val < r) (hrN : r ≤ N)
    (hd : 8 * (r - l) ≤ N) : N ≤ 4 * l ∧ N ≤ 4 * (N - r) := by
  unfold CentralPivot at hp
  omega

end MonoidProduct.Tropical.NeighborSampling
