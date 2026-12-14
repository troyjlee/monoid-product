import MonoidProduct.Dyck.Sharp.SpreadBase
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

/-!
# Overlaps for the two possible changes of a child balance

Use a tent with two central points of equal weight. The unnormalized row
at parent half-balance `u` reads `1,…,W,W,…,1` around `⌊u/2⌋ + 1/2`.
For either choice of changed child, successive rows align or differ by one
step. Pairing points of equal height shows that the overlap loses at most
`W` from a squared norm of order `W³`.
-/

namespace MonoidProduct.DyckSharp
open Finset

noncomputable section

variable {W : ℕ} {u : ℤ}

private def raw (W : ℕ) (u v : ℤ) : ℝ :=
  ((max 0 (min (W + v - u / 2) (W + 1 - v + u / 2)) : ℤ) : ℝ)

private def left (W : ℕ) (u : ℤ) (i : ℕ) : ℤ := u / 2 - W + i + 1
private def right (W : ℕ) (u : ℤ) (i : ℕ) : ℤ := u / 2 + W - i

private lemma raw_left {i : ℕ} (hi : i < W) :
    raw W u (left W u i) = (i : ℝ) + 1 := by
  unfold raw left
  norm_cast
  omega

private lemma raw_right {i : ℕ} (hi : i < W) :
    raw W u (right W u i) = (i : ℝ) + 1 := by
  unfold raw right
  norm_cast
  omega

private lemma raw_support (hu : u ∈ window W) {v : ℤ} (hv : raw W u v ≠ 0) :
    v ∈ window W ∧ u - v ∈ window W := by
  simp only [window, mem_Icc] at hu ⊢
  unfold raw at hv
  norm_cast at hv
  omega

private lemma raw_sum (hu : u ∈ window W) (g : ℤ → ℝ) :
    ∑ v ∈ window W, raw W u v * g v =
      ∑ i ∈ range W, ((i : ℝ) + 1) * (g (left W u i) + g (right W u i)) := by
  let L := (range W).image (left W u)
  let R := (range W).image (right W u)
  have hd : Disjoint L R := by
    refine disjoint_left.mpr ?_
    intro v hv hv'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    obtain ⟨j, hj, he⟩ := mem_image.mp hv'
    simp only [left, right, mem_range] at hi hj he
    omega
  have hs : L ∪ R ⊆ window W := by
    intro v hv
    simp only [L, R, mem_union, mem_image, mem_range, left, right] at hv
    simp only [window, mem_Icc] at hu ⊢
    rcases hv with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> omega
  have hz (v : ℤ) (_ : v ∈ window W) (hv : v ∉ L ∪ R) : raw W u v * g v = 0 := by
    suffices raw W u v = 0 by rw [this, zero_mul]
    by_contra h
    unfold raw at h
    norm_cast at h
    apply hv
    simp only [L, R, mem_union, mem_image, mem_range, left, right]
    by_cases h' : v ≤ u / 2
    · exact Or.inl ⟨(v - u / 2 + W - 1).toNat, by omega, by omega⟩
    · exact Or.inr ⟨(u / 2 + W - v).toNat, by omega, by omega⟩
  have hL : Set.InjOn (left W u) (range W : Set ℕ) := by
    intro i _ j _ he
    unfold left at he
    omega
  have hR : Set.InjOn (right W u) (range W : Set ℕ) := by
    intro i _ j _ he
    unfold right at he
    omega
  rw [← sum_subset hs hz, sum_union hd, sum_image hL, sum_image hR, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [raw_left (mem_range.mp hi), raw_right (mem_range.mp hi), mul_add]

private def mass (W : ℕ) : ℝ := ∑ i ∈ range W, 2 * ((i : ℝ) + 1) ^ 2

private lemma mass_eq (W : ℕ) : mass W = W * ((W : ℝ) + 1) * (2 * W + 1) / 3 := by
  induction W with
  | zero => simp [mass]
  | succ W ih =>
    unfold mass at ih ⊢
    rw [sum_range_succ, ih]
    push_cast
    ring

private lemma mass_pos (hW : 1 ≤ W) : 0 < mass W := by
  rw [mass_eq]
  positivity

private lemma raw_mass (hu : u ∈ window W) :
    ∑ v ∈ window W, raw W u v * raw W u v = mass W := by
  rw [raw_sum hu]
  apply sum_congr rfl
  intro i hi
  rw [raw_left (mem_range.mp hi), raw_right (mem_range.mp hi)]
  ring

private lemma pair_shift {i : ℕ} (hi : i < W) {k : ℤ} (hk : 0 ≤ k) (hk' : k ≤ 1) :
    2 * ((i : ℝ) + 1) ^ 2 - (if i = W - 1 then (W : ℝ) else 0) ≤
      ((i : ℝ) + 1) * (raw W (u - 1) (left W u i - k) +
        raw W (u - 1) (right W u i - k)) := by
  have h : 2 * ((i : ℝ) + 1) - (if i = W - 1 then (1 : ℝ) else 0) ≤
      raw W (u - 1) (left W u i - k) + raw W (u - 1) (right W u i - k) := by
    unfold raw left right
    rw [sub_le_iff_le_add]
    split <;> norm_cast <;> omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (i : ℝ) + 1))
  split
  · rw [show (W : ℝ) = (i : ℝ) + 1 by exact_mod_cast (by omega : W = i + 1)]
    exact le_of_eq (by ring)
  · exact le_of_eq (by ring)

private lemma raw_shift (hW : 1 ≤ W) (hu : u ∈ window W) {k : ℤ} (hk : 0 ≤ k) (hk' : k ≤ 1) :
    mass W - W ≤ ∑ v ∈ window W, raw W u v * raw W (u - 1) (v - k) := by
  have hc : ∑ i ∈ range W, (if i = W - 1 then (W : ℝ) else 0) = W := by
    simp [show W - 1 < W by omega]
  rw [raw_sum hu, ← hc, mass, ← sum_sub_distrib]
  exact sum_le_sum fun _ hi => pair_shift (mem_range.mp hi) hk hk'

private lemma loss (hW : 1 ≤ W) : Real.exp (-2 / (W : ℝ) ^ 2) ≤ (mass W - W) / mass W := by
  have hw : 1 ≤ (W : ℝ) := by exact_mod_cast hW
  have h : (W : ℝ) ^ 3 ≤ 2 * (mass W - W) := by
    rw [mass_eq]
    nlinarith [pow_le_pow_right₀ hw (by decide : 1 ≤ 2),
      pow_nonneg (Nat.cast_nonneg W : (0:ℝ) ≤ W) 3]
  have hs : 0 ≤ mass W - W := by linarith [pow_nonneg (Nat.cast_nonneg W : (0:ℝ) ≤ W) 3]
  rw [neg_div, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (mass_pos hW),
    one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hs)
  rw [mul_add, mul_one, ← mul_div_assoc]
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  linarith

/-- Normalized weights for splitting a parent half-balance `u` into
`v` and `u - v`. Each possible placement of a changed sign has overlap
at least `exp(-2/W²)` with the adjacent row. -/
theorem spread (W : ℕ) (hW : 1 ≤ W) :
    ∃ F : ℤ → ℤ → ℝ, (∀ u v, 0 ≤ F u v) ∧
      (∀ u v, F u v ≠ 0 → v ∈ window W ∧ u - v ∈ window W) ∧
      (∀ u ∈ window W, ∑ v ∈ window W, F u v ^ 2 = 1) ∧
      (∀ u ∈ window W, u - 1 ∈ window W →
        Real.exp (-2 / (W : ℝ) ^ 2) ≤ ∑ v ∈ window W, F u v * F (u - 1) v) ∧
      (∀ u ∈ window W, u - 1 ∈ window W →
        Real.exp (-2 / (W : ℝ) ^ 2) ≤ ∑ v ∈ window W, F u v * F (u - 1) (v - 1)) := by
  let F (u v : ℤ) := if u ∈ window W then raw W u v / Real.sqrt (mass W) else 0
  have hm := mass_pos hW
  have pair {u w : ℤ} (hu : u ∈ window W) (hw : w ∈ window W) (g : ℤ → ℤ) :
      ∑ v ∈ window W, F u v * F w (g v) =
        (∑ v ∈ window W, raw W u v * raw W w (g v)) / mass W := by
    simp only [F, hu, hw, ↓reduceIte, div_mul_div_comm, Real.mul_self_sqrt hm.le]
    simp only [div_eq_mul_inv, sum_mul]
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    unfold F
    split
    · exact div_nonneg (Int.cast_nonneg (le_max_left _ _)) (Real.sqrt_nonneg _)
    · exact le_rfl
  · intro u v hv
    by_cases hu : u ∈ window W
    · exact raw_support hu (fun h => hv (by simp [F, hu, h]))
    · simp [F, hu] at hv
  · intro u hu
    simp_rw [sq]
    exact (pair hu hu id).trans (by simp [raw_mass hu, hm.ne'])
  · intro u hu hw
    refine (loss hW).trans ?_
    rw [pair hu hw (fun x => x)]
    exact div_le_div_of_nonneg_right (by
      simpa using raw_shift hW hu (k := 0) le_rfl zero_le_one) hm.le
  · intro u hu hw
    refine (loss hW).trans ?_
    rw [pair hu hw (fun x => x - 1)]
    exact div_le_div_of_nonneg_right (raw_shift hW hu zero_le_one le_rfl) hm.le

end
end MonoidProduct.DyckSharp
