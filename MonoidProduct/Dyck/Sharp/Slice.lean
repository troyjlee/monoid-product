import MonoidProduct.Dyck.Sharp.Core
import MonoidProduct.Dyck.Sharp.SpreadBase
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Uniform slices for the first level of the Dyck recursion

Each slice of half-balance `u` has `4W + u` openings and `4W - u` closings.
Double-counting the edges between two adjacent slices bounds their normalized
energy without evaluating any binomial coefficient.
-/

namespace MonoidProduct.DyckSharp
open Finset

noncomputable section

variable {W n : ℕ} {u : ℤ}

private lemma total_sum (x : Word n) :
    totalBalance x = ∑ i : Fin n, parenStep (x i) := by
  unfold totalBalance prefixBalance
  rw [← Fin.sum_univ_eq_sum_range]
  simp

private lemma total_flip (x : Word n) (i : Fin n) :
    totalBalance (flip i x) = totalBalance x - 2 * parenStep (x i) := by
  suffices totalBalance x - totalBalance (flip i x) = 2 * parenStep (x i) by omega
  rw [total_sum, total_sum, ← sum_sub_distrib, sum_eq_single i]
  · rw [flip_same]
    cases x i <;> norm_num
  · exact fun _ _ h => by rw [flip_ne h, sub_self]
  · simp

private def flat (u : ℤ) : Vec n := fun x => if totalBalance x = 2 * u then 1 else 0

private def count (n : ℕ) (u : ℤ) : ℝ := ∑ x : Word n, flat u x

private lemma count_pos (hu : u ∈ window W) : 0 < count (8 * W) u := by
  simp only [window, mem_Icc] at hu
  let a := (4 * W + u).toNat
  let b := (4 * W - u).toNat
  have hab : a + b = 8 * W := by unfold a b; omega
  let x := wcast hab (wordAppend (fun _ : Fin a => false) (dRun b))
  have hx : totalBalance x = 2 * u := by
    have ha : totalBalance (fun _ : Fin a => false) = a := by simp [total_sum]
    simp only [x, totalBalance_wcast, totalBalance_wordAppend, ha, totalBalance_dRun]
    unfold a b
    omega
  exact sum_pos' (fun y _ => by unfold flat; split <;> norm_num)
    ⟨x, mem_univ _, by simp [flat, hx]⟩

private lemma degree (x : Word n) (hx : totalBalance x = 2 * u) (b : Bool) :
    2 * (∑ i, flat (u - parenStep b) (flip i x)) =
      (n : ℝ) + parenStep b * (totalBalance x : ℝ) := by
  calc
    _ = ∑ i, (1 + (parenStep b : ℝ) * parenStep (x i)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      unfold flat
      rw [total_flip, hx]
      cases b <;> cases x i <;> norm_num <;> omega
    _ = _ := by rw [sum_add_distrib, ← mul_sum, total_sum]; simp

private lemma count_le_energy (hu : u ∈ window W) (b : Bool) :
    2 * W * count (8 * W) u ≤
      energy (flat (n := 8 * W) u) (flat (u - parenStep b)) := by
  rw [count, mul_sum, energy, sum_comm]
  apply sum_le_sum
  intro x _
  rw [← mul_sum]
  by_cases hx : totalBalance x = 2 * u
  · rw [show flat u x = 1 by simp [flat, hx], one_mul, mul_one]
    have h := degree x hx b
    rw [hx] at h
    simp only [window, mem_Icc] at hu
    have hl : -(2 * W : ℝ) ≤ u := by exact_mod_cast hu.1
    have hr : (u : ℝ) ≤ 2 * W := by exact_mod_cast hu.2
    cases b <;> simp at h ⊢ <;> linarith
  · rw [show flat u x = 0 by simp [flat, hx], zero_mul, mul_zero]

private lemma swap_energy (a b : Vec n) : energy a b = energy b a := by
  apply sum_congr rfl
  intro i _
  let e : Equiv.Perm (Word n) := ⟨flip i, flip i, flip_flip i, flip_flip i⟩
  exact Fintype.sum_equiv e _ _ fun x => by simp [e, mul_comm]

private def uniform (u : ℤ) : Vec n := fun x => flat u x / Real.sqrt (count n u)

private lemma uniform_norm (hu : u ∈ window W) :
    normSq (uniform (n := 8 * W) u) = 1 := by
  have h (x : Word (8 * W)) : flat u x ^ 2 = flat u x := by
    unfold flat
    split <;> norm_num
  have hp := count_pos hu
  simp only [normSq, uniform, div_pow, h, Real.sq_sqrt hp.le]
  simp only [div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ hp.ne'

private lemma uniform_energy (hu : u ∈ window W) (hu' : u - 1 ∈ window W) :
    2 * (W : ℝ) ≤ energy (uniform (n := 8 * W) u) (uniform (u - 1)) := by
  have h := count_le_energy hu false
  have h' := count_le_energy hu' true
  rw [parenStep_true, sub_neg_eq_add, sub_add_cancel, swap_energy] at h'
  have hp := count_pos hu
  have hp' := count_pos hu'
  unfold energy uniform
  simp only [div_mul_div_comm]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases le_total (count (8 * W) u) (count (8 * W) (u - 1)) with he | he
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h'
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _)).trans
      (Real.mul_self_sqrt hp'.le).le
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _)).trans
      (Real.mul_self_sqrt hp.le).le

/-- For every allowed half-balance the normalized uniform vector on its
slice is nonnegative and has unit norm. Adjacent vectors have one-sign
energy at least `2W`. -/
theorem slice_base (W : ℕ) (_hW : 1 ≤ W) :
    ∃ a : ℤ → Vec (8 * W), (∀ u ∈ window W, 0 ≤ a u) ∧
      (∀ u ∈ window W, normSq (a u) = 1) ∧
      (∀ u ∈ window W, ∀ x, a u x ≠ 0 → totalBalance x = 2 * u) ∧
      (∀ u ∈ window W, u - 1 ∈ window W → 2 * (W : ℝ) ≤ energy (a u) (a (u - 1))) := by
  refine ⟨uniform, ?_, fun _ => uniform_norm, ?_, fun _ => uniform_energy⟩
  · intro u _ x
    exact div_nonneg (by unfold flat; split <;> norm_num) (Real.sqrt_nonneg _)
  · intro u _ x hx
    by_contra h
    simp [uniform, flat, h] at hx

end
end MonoidProduct.DyckSharp
