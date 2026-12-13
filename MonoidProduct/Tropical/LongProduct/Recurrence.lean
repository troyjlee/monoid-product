import MonoidProduct.Tropical.LongProduct.Potential
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Solving the simultaneous scalar and row recurrence

The input here is the one-step cost estimate (5) of the note. Neither an
asymptotic notation nor a real-valued relaxation of the child widths is
needed in the induction.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open Real

/-- Width recurrence after dividing out the square root of time and,
for the row task, the square root of width. B accounts for fixed powers
of the log width and for direct reading on small time intervals. -/
structure WidthRecurrence (C : ℕ → ℝ) (B J : ℝ) : Prop where
  /-- A singleton block is public. -/
  one : C 1 = 0
  /-- Width two is a maximum-finding problem. -/
  two : C 2 ≤ (2 : ℝ) ^ B
  /-- The same-width term is the cost of the shorter residual intervals. -/
  step : ∀ w a : ℕ, 3 ≤ w → 1 ≤ a → w ≤ 4 * a → 2 * a ≤ w →
    C w ≤ (2 : ℝ) ^ (B * (1 + logWidth w)) +
      (2 + logWidth w) ^ B *
        (√(w : ℝ) * (2 : ℝ) ^ J * C a + √(w : ℝ) * (2 : ℝ) ^ (J / 2) * C (w - a)) +
      C w / 4

variable {C : ℕ → ℝ} {B t J : ℝ}

/-- Exact scalar estimate for every integer width, using the shifted
logarithm. All constants are uniform in the entropy parameter. -/
theorem WidthRecurrence.solve (h : WidthRecurrence C B J) (hB : 0 ≤ B)
    (hJ : 0 ≤ J) (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2) (w : ℕ) (hw : 2 ≤ w) :
    C w ≤ (2 : ℝ) ^ exponent B t J (logWidth w) := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    have hx := logWidth_nonneg hw
    have hp := exponent_start hB ht ht' hJ hx
    by_cases hw2 : w = 2
    · subst w
      exact h.two.trans (rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
    have hw3 : 3 ≤ w := by omega
    obtain ⟨u, hu, hu', h₁, h₂⟩ := balanced_split ht ht' hJ (logWidth_pos hw3)
    obtain ⟨a, ha, hwa, haw, hl, hr⟩ := round_split hw3 hu hu'
    let F := (2 : ℝ) ^ exponent B t J (logWidth w)
    have hF : 0 < F := by unfold F; positivity
    have hstart : (2 : ℝ) ^ (B * (1 + logWidth w)) ≤ F / 8 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8), show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num,
        ← rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hchild (v : ℕ) (hv : 1 ≤ v) (hvw : v < w) (σ y : ℝ)
        (hσ : 1 / 4 ≤ σ) (hσ' : σ ≤ 3 / 4)
        (hs : (v : ℝ) - 1 ≤ σ * ((w : ℝ) - 1))
        (hy : logWidth w / 2 + y ≤ slope t J (logWidth w) * (-lg σ)) :
        (2 + logWidth w) ^ B * (√(w : ℝ) * (2 : ℝ) ^ y * C v) ≤ F / 8 := by
      by_cases hv1 : v = 1
      · rw [hv1, h.one, mul_zero, mul_zero]
        positivity
      have hv2 : 2 ≤ v := by omega
      refine le_trans ?_ (child_cost hw3 hv2 hB ht ht' hJ hσ hσ' hs hy)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (ih v hvw hv2) (by positivity)) (by positivity)
    have ha' := hchild a ha (by omega) u J hu.le (by linarith) hl h₁
    have hb' := hchild (w - a) (by omega) (by omega) (1 - u) (J / 2)
      (by linarith) (by linarith) hr h₂
    have he := h.step w a hw3 ha hwa haw
    rw [mul_add ((2 + logWidth w) ^ B)] at he
    change C w ≤ F
    linarith

/-- Entropy-interpolated bound in terms of K = log₂ k. -/
theorem WidthRecurrence.bound (h : WidthRecurrence C B J) (hB : 0 ≤ B)
    (hJ : 0 ≤ J) (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2) {k : ℕ} (hk : 2 ≤ k) :
    C k ≤ (2 : ℝ) ^ exponent B t J (lg k) :=
  (h.solve hB hJ ht ht' k hk).trans (rpow_le_rpow_of_exponent_le (by norm_num)
    (exponent_mono hB ht ht' hJ (logWidth_nonneg hk) (logWidth_le hk)))

/-- The leading quadratic coefficient is one quarter for the symmetric
entropy parameter. The mixed coefficient is three quarters. -/
theorem WidthRecurrence.quarter (h : WidthRecurrence C B J) (hB : 0 ≤ B)
    (hJ : 0 ≤ J) {k : ℕ} (hk : 2 ≤ k) :
    C k ≤ (2 : ℝ) ^ (B + 8 + ((lg k) ^ 2 / 4 + 3 / 4 * lg k * J) +
      4 * (B + 12) * lg k * lg (2 + lg k)) := by
  simpa only [exponent, mainTerm_half] using
    h.bound hB hJ (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2) le_rfl hk

end MonoidProduct.Tropical.LongProduct
