import MonoidProduct.Tropical.LongProduct.FieldChoice
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.openClassical false

/-!
# Rounding the recursion depth and bounding its two costs
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open Real
open scoped Classical

variable {d j h : ℕ} {X D : ℝ}

/-- Maximum number of vertices on one side at index j. -/
def side (j : ℕ) : ℝ := (2 : ℝ) ^ (24 * j * skip j : ℝ)

/-- Gain requested from the adversary at index j. -/
def bonus (j : ℕ) : ℝ := (2 : ℝ) ^ ((j : ℝ) / 2)

/-- Multiplicative width overhead per additional level. -/
def growth (j : ℕ) : ℝ := (2 : ℝ) ^ ((j : ℝ) / skip j)

/-- The chosen growth factor satisfies the unequal-depth dimension recurrence. -/
theorem growth_condition (hj : 6 ≤ j) :
    1 ≤ growth j ∧ 1 ≤ growth j ^ (2 ^ j) * (growth j - 1) := by
  have hp : 0 < skip j := by unfold skip; positivity
  have hj' : (6 : ℝ) ≤ j := by exact_mod_cast hj
  have hg : growth j ^ (2 ^ j) = skip j := by
    rw [growth, ← rpow_mul_natCast (by norm_num)]
    push_cast
    rw [show (2 : ℝ) ^ j = skip j from rfl, div_mul_cancel₀ _ hp.ne',
      rpow_natCast]
    rfl
  have hl : 1 / 2 ≤ log 2 := by
    have := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  refine ⟨one_le_rpow (by norm_num) (by positivity), ?_⟩
  rw [hg, growth, rpow_def_of_pos (by norm_num)]
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (log 2 * (j / skip j))) hp.le
  have hcancel : skip j * (log 2 * (j / skip j)) = log 2 * j := by field_simp
  nlinarith

private lemma resources (hj : 6 ≤ j) (hf : feasible X D j)
    (ht : (h : ℝ) = ⌊X * skip j / (4 * j)⌋₊) :
    3 + 24 * j * skip j + (j / skip j) * (h + skip j) ≤ X ∧
    4 + (1 + 24 * j * skip j) * h ≤ D ∧
    2 + X + X * skip j / 16 ≤ j / 2 * (h : ℝ) := by
  have hj' : (6 : ℝ) ≤ j := by exact_mod_cast hj
  have hs : 64 ≤ skip j := by
    exact le_trans (by norm_num : (64 : ℝ) ≤ 2 ^ 6)
      (pow_le_pow_right₀ (by norm_num) hj)
  have hp : 0 < skip j := by linarith
  have hj0 : 0 < (j : ℝ) := by linarith
  have ht' : (100 : ℝ) * j ≤ X := by nlinarith [hf.1]
  have hx : 0 < X := by linarith
  have hu : 4 * j * (h : ℝ) ≤ X * skip j := by
    rw [mul_comm, ht]
    exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hl : X * skip j ≤ (h + 1 : ℝ) * (4 * j) := by
    rw [ht]
    exact ((div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)).le
  constructor
  · have hh : j / skip j * (h + skip j) ≤ X / 4 + j := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]
      linarith
    linarith [hf.1]
  constructor
  · apply le_trans _ hf.2
    have hl' : 4 ≤ X * skip j ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ skip j ^ 2 by nlinarith) hx.le]
    have hv : 1 + 24 * j * skip j ≤ 25 * j * skip j := by nlinarith
    have hv' := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) h)
    nlinarith [mul_le_mul_of_nonneg_right hu hp.le]
  · nlinarith

/-- An integer depth fits the width and length budgets. After paying for
the reduction in the number of independent copies it still gains a factor
of at least 2^(X L / 16), where L is the skip length. -/
theorem choose_depth (hj : 6 ≤ j) (hf : feasible X D j) (hd : (d : ℝ) ≤ side j) :
    ∃ h : ℕ, (2 * (d : ℝ) + 4) * growth j ^ (h + 2 ^ j) + 1 + 1 ≤ (2 : ℝ) ^ X ∧
      11 * (2 * (d : ℝ)) ^ h ≤ (2 : ℝ) ^ D ∧
      4 * (2 : ℝ) ^ X * 2 ^ (X * skip j / 16) ≤ bonus j ^ h := by
  let h := ⌊X * skip j / (4 * j)⌋₊
  have hres := resources (h := h) hj hf rfl
  have hp : 1 ≤ side j := one_le_rpow (by norm_num) (by unfold skip; positivity)
  have hh := one_le_pow₀ (growth_condition hj).1 (n := h + 2 ^ j)
  have hlog : (2 : ℝ) ^ (3 + 24 * j * skip j + (j / skip j) * (h + skip j)) =
      8 * side j * growth j ^ (h + 2 ^ j) := by
    rw [rpow_add (by norm_num), rpow_add (by norm_num), growth, ← rpow_mul_natCast (by norm_num)]
    push_cast
    norm_num [side, skip]
  refine ⟨h,?_,?_,?_⟩
  · refine le_trans ?_ (rpow_le_rpow_of_exponent_le (by norm_num) hres.1)
    rw [hlog]
    nlinarith [mul_le_mul_of_nonneg_right (show 2 * d + 6 ≤ 8 * side j by linarith)
      (zero_le_one.trans hh)]
  · refine le_trans ?_ (rpow_le_rpow_of_exponent_le (by norm_num) hres.2.1)
    rw [rpow_add (by norm_num), rpow_mul_natCast (by norm_num),
      rpow_add (by norm_num), rpow_one]
    unfold side at hd
    gcongr
    norm_num
  · unfold bonus
    rw [← rpow_mul_natCast (by norm_num)]
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le (by norm_num) hres.2.2)
    rw [rpow_add (by norm_num), rpow_add (by norm_num)]
    norm_num

end MonoidProduct.Tropical.LongProduct
