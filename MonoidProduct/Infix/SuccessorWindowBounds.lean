import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Geometric cost and reward bounds for successor windows

A window at scale `j` has square-root size `√(2ʲ)`. Before reaching the first
nonempty window its costs form a geometric sum. Afterwards the checked minimum
finder's failure probability contracts by `1/6561` at each fresh trial.
-/
namespace MonoidProduct.Infix.SuccessorWindowBounds

/-- The square-root scale of the `j`th dyadic window. -/
noncomputable def scale (j : ℕ) : ℝ := Real.sqrt ((2 : ℝ) ^ j)

/-- Dyadic window square-root scales are positive. -/
theorem scale_pos (j : ℕ) : 0 < scale j := Real.sqrt_pos.2 (by positivity)

/-- Consecutive square-root window scales have ratio exactly `√2`. -/
theorem scale_succ (j : ℕ) : scale (j + 1) = Real.sqrt 2 * scale j := by
  simp only [scale, pow_succ, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ j)]
  ring

/-- A convenient rational lower bound on the growth ratio. -/
theorem scale_growth (j : ℕ) : 4 * scale j ≤ 3 * scale (j + 1) := by
  have h : (4 : ℝ) ≤ 3 * Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hp := mul_le_mul_of_nonneg_right h (le_of_lt (scale_pos j))
  rw [scale_succ]
  nlinarith

/-- A convenient upper bound on the growth ratio. -/
theorem scale_doubling (j : ℕ) : scale (j + 1) ≤ 2 * scale j := by
  have h : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rw [scale_succ]
  exact mul_le_mul_of_nonneg_right h (le_of_lt (scale_pos j))

/-- Expected stopped sum of a per-window charge and failure probability. -/
noncomputable def stopped (a b : ℕ → ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 0
  | d + 1 => a j + b j * stopped a b (j + 1) d

/-- Nonnegative charges and probabilities give a nonnegative stopped sum. -/
theorem stopped_nonneg (a b : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (j d : ℕ) : 0 ≤ stopped a b j d := by
  induction d generalizing j with
  | zero => exact le_rfl
  | succ d ih => exact add_nonneg (ha j) (mul_nonneg (hb j) (ih _))

/-- The uncontracted prefix has a geometric rather than logarithmic cost. -/
theorem stopped_prefix (a b : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ j, 0 ≤ a j) (hac : ∀ j, a j ≤ C * scale j)
    (hb : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1) (j d : ℕ) :
    stopped a b j d + 3 * C * scale j ≤ 3 * C * scale (j + d) := by
  induction d generalizing j with
  | zero => simp [stopped]
  | succ d ih =>
    have hi := ih (j + 1)
    have hp := mul_le_mul_of_nonneg_right (hb1 j) (stopped_nonneg a b ha hb (j + 1) d)
    have hg := mul_le_mul_of_nonneg_left (scale_growth j) hC
    have hc := hac j
    rw [stopped]
    rw [show j + 1 + d = j + (d + 1) by omega] at hi
    nlinarith

/-- Once every remaining window succeeds with probability at least `1−1/6561`,
its entire expected tail costs at most twice the first window's root scale. -/
theorem stopped_tail (a b : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ j, 0 ≤ a j) (hac : ∀ j, a j ≤ C * scale j)
    (hb : ∀ j, 0 ≤ b j) (j d : ℕ)
    (hsmall : ∀ t, j ≤ t → b t ≤ 1 / 6561) :
    stopped a b j d ≤ 2 * C * scale j := by
  induction d generalizing j with
  | zero =>
    simp only [stopped]
    exact mul_nonneg (mul_nonneg (by norm_num) hC) (le_of_lt (scale_pos j))
  | succ d ih =>
    have hi := ih (j + 1) (fun t ht => hsmall t (by omega))
    have hp := mul_le_mul (hsmall j le_rfl) hi
      (stopped_nonneg a b ha hb (j + 1) d) (by norm_num : (0 : ℝ) ≤ 1 / 6561)
    have hg := mul_le_mul_of_nonneg_left (scale_doubling j) hC
    have hc := hac j
    rw [stopped]
    nlinarith [mul_nonneg hC (le_of_lt (scale_pos j))]

/-- Splitting a stopped sum does not increase its suffix weight above one. -/
theorem stopped_split_le (a b : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hb : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1) (j u d : ℕ) :
    stopped a b j (u + d) ≤ stopped a b j u + stopped a b (j + u) d := by
  induction u generalizing j with
  | zero => simp [stopped]
  | succ u ih =>
    have hi := mul_le_mul_of_nonneg_left (ih (j + 1)) (hb j)
    have hp := mul_le_mul_of_nonneg_right (hb1 j)
      (stopped_nonneg a b ha hb (j + 1 + u) d)
    simp only [show u + 1 + d = (u + d) + 1 by omega, stopped]
    rw [show j + 1 + u = j + (u + 1) by omega] at hi hp
    nlinarith

/-- The total expected charge is controlled by the first useful window scale. -/
theorem stopped_at_useful_scale (a b : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ j, 0 ≤ a j) (hac : ∀ j, a j ≤ C * scale j)
    (hb : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1) (j d : ℕ)
    (hsmall : ∀ t, j ≤ t → b t ≤ 1 / 6561) :
    stopped a b 0 (j + d) ≤ 5 * C * scale j := by
  have hpre := stopped_prefix a b C hC ha hac hb hb1 0 j
  have htail := stopped_tail a b C hC ha hac hb j d hsmall
  have hsplit := stopped_split_le a b ha hb hb1 0 j d
  simp only [zero_add] at hpre hsplit
  have hz : 0 ≤ 3 * C * scale 0 := by have := scale_pos 0; positivity
  linarith

end MonoidProduct.Infix.SuccessorWindowBounds
