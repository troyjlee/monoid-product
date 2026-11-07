import MonoidProduct.Dyck.FixedHeight.HeightCoefficientSummation

set_option linter.style.header false

/-! # Quantitative dyadic geometric gaps -/
namespace MonoidProduct.FixedHeight

/-- For a small positive dyadic decay exponent, the geometric gap is at
least one quarter of the exponent. No unspecified continuity constant is used. -/
theorem dyadic_geometric_gap_lower {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    a / 4 ≤ 1 - (2 : ℝ) ^ (-a) := by
  let r : ℝ := (2 : ℝ) ^ (-a)
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hrhalf : 1 / 2 ≤ r := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show -(1 : ℝ) ≤ -a by linarith)
    simpa only [Real.rpow_neg_one, inv_eq_one_div] using hh
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh ⊢
    exact hh
  have hlr : Real.log r = -a * Real.log 2 := by
    dsimp [r]
    rw [Real.log_rpow (by norm_num)]
  have hh := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hr) hr.le
  have hinv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  rw [hlr] at hh
  have hprod := mul_le_mul_of_nonneg_left hl2 (mul_nonneg ha.le hr.le)
  have hhalf := mul_le_mul_of_nonneg_left hrhalf ha.le
  change a / 4 ≤ 1 - r
  nlinarith

/-- The inverse geometric gap is at most `4/a` for `0<a≤1`. -/
theorem dyadic_geometric_gap_inv_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    1 / (1 - (2 : ℝ) ^ (-a)) ≤ 4 / a := by
  have hh := dyadic_geometric_gap_lower ha ha1
  have hgap : 0 < 1 - (2 : ℝ) ^ (-a) := by linarith
  apply (div_le_div_iff₀ hgap ha).2
  linarith

/-- A degree-`p` dyadic polynomial-geometric schedule has a fully explicit
finite sum bound. Splitting its decay into `p+1` parts avoids an unspecified
integral or factorial constant. -/
theorem dyadic_polynomial_geometric_sum_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (p N : ℕ) :
    (∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ p * ((2 : ℝ) ^ (-α)) ^ j) ≤
      (4 * ((p : ℝ) + 1) / α) ^ (2 * p + 1) := by
  let a : ℝ := α / ((p : ℝ) + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    apply (div_le_one (by positivity)).2
    have := Nat.cast_nonneg (α := ℝ) p
    linarith
  let r : ℝ := (2 : ℝ) ^ (-a)
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have he : r ^ (p + 1) = (2 : ℝ) ^ (-α) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    dsimp [a]
    field_simp
  have hterm (j : ℕ) : (r ^ j) ^ (p + 1) = ((2 : ℝ) ^ (-α)) ^ j := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, he]
  have h := polynomial_geometric_sum_le hr hr1 p N
  simp_rw [hterm] at h
  apply h.trans
  apply pow_le_pow_left₀ (by positivity)
  have hh := dyadic_geometric_gap_inv_le ha ha1
  change 1 / (1 - r) ≤ _ at hh
  convert hh using 1
  dsimp [a]
  field_simp

end MonoidProduct.FixedHeight
