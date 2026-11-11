import MonoidProduct.Tropical.NeighborSampling
import Mathlib.Logic.Equiv.Prod

set_option linter.style.header false

/-!
# One public seed for every bounded host length

A seed contains one uniform cell for each possible positive host length. Its
law is independent of the input. Reading the coordinate selected by a retained
host length has exactly the uniform cell law at that length. Two children may
reuse this seed: their samples need not be independent. After revealing a
primary history, auxiliary sampling uses a fresh product-seed component; these
marginals do not authorize reuse of a previously conditioned realization.
-/
namespace MonoidProduct.Tropical.PublicCellSeeds
open scoped BigOperators

/-- Uniform probability on a finite seed space. -/
noncomputable def weight (R : Type) [Fintype R] (_ : R) : ℝ := 1 / Fintype.card R

/-- Uniform seed probabilities are nonnegative. -/
theorem weight_nonneg (R : Type) [Fintype R] (r : R) : 0 ≤ weight R r := by
  unfold weight
  positivity

/-- A nonempty finite seed space has total probability one. -/
theorem weight_sum (R : Type) [Fintype R] [Nonempty R] : ∑ r, weight R r = 1 := by
  simp only [weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- Uniform expectation is the literal average of all seed outcomes. -/
theorem weighted_sum_eq {R : Type} [Fintype R] (f : R → ℝ) :
    (∑ r, weight R r * f r) = (∑ r, f r) / Fintype.card R := by
  simp only [weight, ← Finset.mul_sum]
  ring

/-- A coordinate of a uniform finite dependent-product seed is uniform.
This identity also applies when the chosen coordinate depends on a fixed input. -/
theorem coordinate_mean {J : Type} [Fintype J] [DecidableEq J]
    (A : J → Type) [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    (j : J) (f : A j → ℝ) :
    (∑ r : ∀ i, A i, weight (∀ i, A i) r * f (r j)) =
      (∑ a, f a) / Fintype.card (A j) := by
  classical
  let B := ∀ i : {i // i ≠ j}, A i.val
  let e : (∀ i, A i) ≃ A j × B := Equiv.piSplitAt j A
  have hs : (∑ r : ∀ i, A i, f (r j)) =
      (Fintype.card B : ℝ) * ∑ a, f a := by
    calc
      _ = ∑ z : A j × B, f z.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by simp [Fintype.sum_prod_type, ← Finset.sum_mul, mul_comm]
  have hc : Fintype.card (∀ i, A i) = Fintype.card (A j) * Fintype.card B := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  rw [weighted_sum_eq, hs, hc, Nat.cast_mul]
  have hb : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- A bounded public seed stores a cell for every possible positive length.
There is a unique empty table when the public upper bound is zero. -/
abbrev Seed (N : ℕ) := ∀ m : Fin N, Fin (m.val + 1)

/-- The seed table is nonempty for every public upper bound. -/
instance seedNonempty (N : ℕ) : Nonempty (Seed N) :=
  ⟨fun _ => ⟨0, Nat.succ_pos _⟩⟩

/-- Select a uniform cell using only a retained positive host length. -/
def cell {N : ℕ} (r : Seed N) (m : ℕ) (hm : 0 < m) (hmN : m ≤ N) : Fin m :=
  let i : Fin N := ⟨m - 1, by omega⟩
  Fin.cast (by dsimp [i]; omega : i.val + 1 = m) (r i)

/-- The same public seed law gives the exact uniform average for every actual
positive host length bounded by the public ambient length. -/
theorem cell_mean {N m : ℕ} (hm : 0 < m) (hmN : m ≤ N) (f : Fin m → ℝ) :
    (∑ r : Seed N, weight (Seed N) r * f (cell r m hm hmN)) =
      (∑ p, f p) / m := by
  let i : Fin N := ⟨m - 1, by omega⟩
  have hi : i.val + 1 = m := by dsimp [i]; omega
  have h := coordinate_mean (fun j : Fin N => Fin (j.val + 1)) i
    (fun p => f (Fin.cast hi p))
  change (∑ r : Seed N, weight (Seed N) r * f (Fin.cast hi (r i))) = _
  rw [h]
  simp only [Fintype.card_fin]
  have hs : (∑ p : Fin (i.val + 1), f (Fin.cast hi p)) = ∑ p, f p :=
    Fintype.sum_equiv (finCongr hi) _ _ (fun _ => rfl)
  rw [hs, hi]

/-- Exact cell marginals remain valid after the length is selected by the
input. This is a pointwise identity under one input-independent seed law. -/
theorem inputwise_cell_mean {N : ℕ} {X : Type} (m : X → ℕ)
    (hm : ∀ x, 0 < m x) (hmN : ∀ x, m x ≤ N) (f : ∀ x, Fin (m x) → ℝ)
    (x : X) :
    (∑ r : Seed N, weight (Seed N) r * f x (cell r (m x) (hm x) (hmN x))) =
      (∑ p, f x p) / m x := cell_mean (hm x) (hmN x) (f x)

/-- Any nonempty finite outcome type of bounded size can use the same public
seed table, by its fixed finite enumeration. -/
noncomputable def draw {N : ℕ} (r : Seed N) (A : Type) [Fintype A] [Nonempty A]
    (hA : Fintype.card A ≤ N) : A :=
  (Fintype.equivFin A).symm (cell r (Fintype.card A) Fintype.card_pos hA)

/-- Uniformity is preserved by the fixed finite enumeration of the outcomes. -/
theorem draw_mean {N : ℕ} (A : Type) [Fintype A] [Nonempty A]
    (hA : Fintype.card A ≤ N) (f : A → ℝ) :
    (∑ r : Seed N, weight (Seed N) r * f (draw r A hA)) =
      (∑ a, f a) / Fintype.card A := by
  unfold draw
  rw [cell_mean Fintype.card_pos hA (fun p => f ((Fintype.equivFin A).symm p))]
  congr 1
  exact Fintype.sum_equiv (Fintype.equivFin A).symm _ _ (fun _ => rfl)

end MonoidProduct.Tropical.PublicCellSeeds
