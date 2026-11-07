import MonoidProduct.Dyck.FixedHeight.HeightCoefficientRecurrence

set_option linter.style.header false

/-! # Linear recurrence envelopes for nested physical finder calls -/
namespace MonoidProduct.FixedHeight
open scoped BigOperators

/-- A recurrence with one fixed forcing coefficient plus 32 times all earlier
coefficients has the exact geometric majorant `A*33^q`. In particular, nesting
does not square or exponentiate the old query coefficient. -/
theorem sum_recurrence_linear_envelope (K : ℕ → ℝ) (A : ℝ) (h : ℕ)
    (hstep : ∀ q ≤ h, K q ≤ A + 32 * ∑ r ∈ Finset.range q, K r) :
    ∀ q ≤ h, K q ≤ A * (33 : ℝ) ^ q := by
  have hs : ∀ n ≤ h + 1,
      (∑ r ∈ Finset.range n, K r) ≤ A * ((33 : ℝ) ^ n - 1) / 32 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hi := ih (by omega)
      have hk := hstep n (by omega)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith
  intro q hq
  have hh := hs q (by omega)
  have hk := hstep q hq
  nlinarith

/-- The concrete finder work recurrence is linear in a common prior-level
coefficient. The public density and event horizon remain explicit; the nested
sum contributes `33^q`, not a product of preceding coefficients. -/
theorem finder_work_recurrence_linear_envelope (K : ℕ → ℝ) (A : ℝ)
    (hA : 0 ≤ A) (D h : ℕ)
    (hstep : ∀ q ≤ h, K q ≤ 32 * (((2 * D + q : ℕ) : ℝ) * A +
      (∑ r ∈ Finset.range q, K r) + A)) :
    ∀ q ≤ h, K q ≤ (32 * ((2 * D + h + 1 : ℕ) : ℝ) * A) * (33 : ℝ) ^ q := by
  apply sum_recurrence_linear_envelope
  intro q hq
  apply (hstep q hq).trans
  have hqh : (q : ℝ) ≤ h := by exact_mod_cast hq
  push_cast
  have hm := mul_le_mul_of_nonneg_right hqh hA
  nlinarith

end MonoidProduct.FixedHeight
