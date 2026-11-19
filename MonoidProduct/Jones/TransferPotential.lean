/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import Mathlib.Analysis.PSeries

/-!
# The integrable count potential of the transfer

`square-root-products-and-optimization.tex`, proof of `jt:transfer`, the scalar budget
`jt:integrable-potential`:

> set `K(m) = A + B ∑_{j=1}^m H(j)/(j+1)`.  This is increasing and bounded by
> `jt:summability`. … For a central pivot and all sufficiently large `m`,
> `K(m) - K(⌊ρm⌋) ≥ B H(m) ∑_{j=⌊ρm⌋+1}^m 1/(j+1) ≥ c_ρ B h(m)`.

* `nonneg_of_antitone_summable`: a nonincreasing `H` with `∑ H(j)/(j+1)` summable is nonnegative
  (otherwise the harmonic series would converge).
* `potential A B H m = A + B ∑_{j<m} H(j+1)/(j+2)`: `potential_mono`, `potential_nonneg`, and
  `potential_le_top`, the uniform bound `A + B ∑' j, H(j+1)/(j+2)`.
* **`potential_saving`**: for `m' ≤ m`, `K(m) - K(m') ≥ B H(m) (m - m')/(m + 1)`.  This is the
  saving of a central pivot (`m - m' ≥ ε m`) and of any pivot at a bounded count
  (`m - m' ≥ 1`).
-/

namespace MonoidProduct.Jones.Transfer

open scoped BigOperators

variable {H : ℕ → ℝ}

/-- **A nonincreasing profile with summable `H(j)/(j+1)` is nonnegative.** -/
theorem nonneg_of_antitone_summable (hH : Antitone H)
    (hs : Summable fun j : ℕ => H j / ((j : ℝ) + 1)) (j : ℕ) : 0 ≤ H j := by
  by_contra hneg
  push Not at hneg
  have hs' : Summable fun k : ℕ => -(H (k + j) / (((k + j : ℕ) : ℝ) + 1)) :=
    ((summable_nat_add_iff j).mpr hs).neg
  have hharm : Summable fun k : ℕ => 1 / ((k : ℝ) + (j + 1)) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (hs'.div_const (-H j))
    have hk : H (k + j) ≤ H j := hH (Nat.le_add_left j k)
    have hpos : (0 : ℝ) < (k : ℝ) + (j + 1) := by positivity
    have hc : (((k + j : ℕ) : ℝ) + 1) = (k : ℝ) + (j + 1) := by push_cast; ring
    rw [hc, neg_div_neg_eq]
    have h1 : 1 ≤ H (k + j) / H j := by
      rw [le_div_iff_of_neg hneg]
      linarith
    calc 1 / ((k : ℝ) + (j + 1)) ≤ (H (k + j) / H j) / ((k : ℝ) + (j + 1)) :=
          div_le_div_of_nonneg_right h1 hpos.le
      _ = H (k + j) / ((k : ℝ) + (j + 1)) / H j := by ring
  have h1 : Summable fun k : ℕ => 1 / ((k + (j + 1) : ℕ) : ℝ) := by
    refine hharm.congr fun k => ?_
    push_cast
    ring_nf
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (j + 1)).mp h1)

/-- The potential `K(m) = A + B ∑_{j=1}^m H(j)/(j+1)`. -/
noncomputable def potential (A B : ℝ) (H : ℕ → ℝ) (m : ℕ) : ℝ :=
  A + B * ∑ j ∈ Finset.range m, H (j + 1) / ((j : ℝ) + 2)

variable {A B : ℝ}

theorem potential_zero : potential A B H 0 = A := by simp [potential]

/-- The potential is nondecreasing. -/
theorem potential_mono (hB : 0 ≤ B) (hH : ∀ j, 0 ≤ H j) : Monotone (potential A B H) := by
  intro m m' hmm
  unfold potential
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmm)
    (f := fun j : ℕ => H (j + 1) / ((j : ℝ) + 2)) fun j _ _ => by
      have := hH (j + 1)
      positivity
  nlinarith

theorem potential_nonneg (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : ∀ j, 0 ≤ H j) (m : ℕ) :
    0 ≤ potential A B H m := by
  have := potential_mono (A := A) hB hH (Nat.zero_le m)
  rw [potential_zero] at this
  linarith

/-- The potential is bounded uniformly in the count. -/
theorem potential_le_top (hB : 0 ≤ B) (hH : ∀ j, 0 ≤ H j)
    (hs : Summable fun j : ℕ => H j / ((j : ℝ) + 1)) (m : ℕ) :
    potential A B H m ≤ A + B * ∑' j : ℕ, H (j + 1) / ((j : ℝ) + 2) := by
  have hs' : Summable fun j : ℕ => H (j + 1) / ((j : ℝ) + 2) := by
    refine ((summable_nat_add_iff 1).mpr hs).congr fun j => ?_
    push_cast
    ring_nf
  unfold potential
  have := hs'.sum_le_tsum (Finset.range m) fun j _ => by
    have := hH (j + 1)
    positivity
  nlinarith

/-- **The count saving**: for `m' ≤ m`, `K(m) - K(m') ≥ B H(m) (m - m')/(m + 1)`. -/
theorem potential_saving (hB : 0 ≤ B) (hH : Antitone H) (hH0 : ∀ j, 0 ≤ H j) {m m' : ℕ}
    (h : m' ≤ m) :
    B * H m * (((m : ℝ) - m') / ((m : ℝ) + 1)) ≤ potential A B H m - potential A B H m' := by
  unfold potential
  rw [← Finset.sum_range_add_sum_Ico _ h]
  have hterm : ∀ j ∈ Finset.Ico m' m, H m / ((m : ℝ) + 1) ≤ H (j + 1) / ((j : ℝ) + 2) := by
    intro j hj
    have hjm : j < m := (Finset.mem_Ico.mp hj).2
    have hjm' : (j : ℝ) + 2 ≤ (m : ℝ) + 1 := by
      have : (j : ℝ) + 1 ≤ m := by exact_mod_cast hjm
      linarith
    exact div_le_div₀ (hH0 _) (hH (Nat.succ_le_of_lt hjm)) (by positivity) hjm'
  have hsum := Finset.card_nsmul_le_sum _ _ _ hterm
  rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h] at hsum
  have hB' := mul_le_mul_of_nonneg_left hsum hB
  have hid : B * H m * (((m : ℝ) - m') / ((m : ℝ) + 1)) =
      B * (((m : ℝ) - m') * (H m / ((m : ℝ) + 1))) := by ring
  rw [hid]
  linarith

end MonoidProduct.Jones.Transfer
