import MonoidProduct.Tropical.LongProduct.ExponentTransfer
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.openClassical false

/-!
# Choosing a graph scale from two independent budgets

For large D = log₂(n/k), allocate X bits of width to a single copy.
The largest feasible index gives a quantitative lower bound on the
gain, even when the length is only slightly above the width.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open Real
open scoped Classical

variable {K N X B : ℝ} {j j₀ : ℕ}

/-- Number of additional levels skipped on the cheaper side. -/
def skip (j : ℕ) := (2 : ℝ) ^ j

/-- The width and time constraints on a field index. -/
def feasible (X D : ℝ) (j : ℕ) : Prop :=
  100 * j * skip j ≤ X ∧ 8 * X * skip j ^ 2 ≤ D

/-- Skip length is at least one. -/
lemma skip_ge_one (j : ℕ) : 1 ≤ skip j := one_le_pow₀ (by norm_num)

private lemma feasible_le (h : feasible X (N - K) j) : (j : ℝ) ≤ X := by
  have ht := mul_le_mul_of_nonneg_left (skip_ge_one j) (Nat.cast_nonneg (α := ℝ) j)
  nlinarith [h.1, Nat.cast_nonneg (α := ℝ) j]

private lemma maximal_index (h : feasible X (N - K) j₀) :
    ∃ j, j₀ ≤ j ∧ feasible X (N - K) j ∧ ¬ feasible X (N - K) (j+1) := by
  let p := feasible X (N - K)
  have hb : ∀ i, p i → i ≤ ⌈X⌉₊ := fun i hi => by
    exact_mod_cast (feasible_le hi).trans (Nat.le_ceil X)
  let j := Nat.findGreatest p ⌈X⌉₊
  refine ⟨j,Nat.le_findGreatest (hb j₀ h) h,Nat.findGreatest_spec (hb j₀ h) h,?_⟩
  intro hf
  exact Nat.findGreatest_is_greatest (show j < j + 1 by omega) (hb _ hf) hf

private lemma by_width (hj : 6 ≤ j) (hf : feasible K (N - K) j)
    (hu : K ≤ 100 * ((j : ℝ) + 1) * (skip j * 2)) :
    K ^ 2 / lg K ≤ 400 * (K * skip j) := by
  have hj' : (6 : ℝ) ≤ j := by exact_mod_cast hj
  have hs := skip_ge_one j
  have hK : skip j ≤ K := by nlinarith [hf.1]
  have hp : 0 < K := by linarith
  have hl : (j : ℝ) ≤ lg K := by
    have he := lg_mono (by linarith : 0 < skip j) hK
    rw [skip, lg, logb_pow, show logb 2 2 = 1 from lg_two, mul_one] at he
    exact he
  rw [div_le_iff₀ (by linarith : 0 < lg K), sq]
  calc
    _ ≤ K * (400 * skip j * lg K) := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      nlinarith [mul_le_mul_of_nonneg_left (show (j : ℝ) + 1 ≤ 2 * lg K by linarith)
        (show 0 ≤ skip j by linarith)]
    _ = _ := by ring

private lemma by_length (hK : 0 ≤ K) (ht : N - K ≤ 8 * K * (skip j * 2) ^ 2) :
    √(K * N) ≤ 400 * (K * skip j) := by
  have hs := skip_ge_one j
  have he : N ≤ 33 * K * skip j ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hs (n := 2)) hK]
  have hp : 0 < skip j := by linarith
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left he hK, sq_nonneg (K * skip j)]

/-- Maximality gives a uniform constant across the near, intermediate
and saturated length ranges. -/
theorem choose_field (hj : 6 ≤ j₀) (hb : 400 ≤ B) (hb' : 8 * skip j₀ ^ 2 ≤ B)
    (hx : X = min K ((N - K) / B)) (hx' : 100 * j₀ * skip j₀ ≤ X) :
    ∃ j, j₀ ≤ j ∧ feasible X (N - K) j ∧
      min (N - K) (min (√(K * N)) (K ^ 2 / lg K)) ≤ B * (X * skip j) := by
  have hp : 0 < B := by linarith
  have hX : 0 ≤ X := by
    refine le_trans ?_ hx'
    unfold skip
    positivity
  have hl : X * B ≤ N - K := (le_div_iff₀ hp).mp (hx.le.trans (min_le_right _ _))
  have hf : feasible X (N - K) j₀ := ⟨hx', by nlinarith [mul_le_mul_of_nonneg_left hb' hX]⟩
  obtain ⟨j,hj',hf',hn⟩ := maximal_index hf
  refine ⟨j,hj',hf',?_⟩
  by_cases he : K ≤ (N - K) / B
  · rw [min_eq_left he] at hx
    subst X
    have hle : 400 * (K * skip j) ≤ B * (K * skip j) :=
      mul_le_mul_of_nonneg_right hb (mul_nonneg hX (zero_le_one.trans (skip_ge_one j)))
    apply le_trans _ hle
    apply le_trans (min_le_right _ _)
    unfold feasible at hn
    rw [show skip (j+1) = skip j * 2 by unfold skip; rw [pow_succ], Nat.cast_add,
      Nat.cast_one] at hn
    by_cases h : 100 * ((j : ℝ) + 1) * (skip j * 2) ≤ K
    · exact (min_le_left _ _).trans (by_length hX (le_of_not_ge fun hu => hn ⟨h, hu⟩))
    · exact (min_le_right _ _).trans (by_width (hj.trans hj') hf' (le_of_not_ge h))
  · rw [min_eq_right (le_of_not_ge he)] at hx
    have hD := (eq_div_iff hp.ne').mp hx
    apply le_trans (min_le_left _ _)
    nlinarith [mul_le_mul_of_nonneg_left (skip_ge_one j) (mul_nonneg hp.le hX)]

end MonoidProduct.Tropical.LongProduct
