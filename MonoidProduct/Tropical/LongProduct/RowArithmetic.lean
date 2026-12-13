import MonoidProduct.Tropical.LongProduct.Lists
import MonoidProduct.Tropical.LongProduct.WidthStep
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Cost estimates for simultaneous numerical crossing scores
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open Real

variable {h H d : ℕ} {C R : ℝ}

/-- Overhead of crossing one state cut, independent of its width. -/
def rowFactor (H : ℕ) : ℝ :=
  54 * rounds H * ((2 * ((rounds H : ℝ) * H + 1)) ^ 2 * (8 * (1 + 2 * H)) +
    3 * ((H * (rounds H : ℝ) + rounds H * 3) + rounds H))

/-- Allowing two recursive calls to the larger half. -/
def rowOverhead (H : ℕ) := 3 * (2 + rowFactor H)

/-- Batched optimization has nonnegative cost. -/
lemma rowFactor_nonneg (H : ℕ) : 0 ≤ rowFactor H := by unfold rowFactor; positivity

/-- The polynomial overhead of one width step is at least one. -/
lemma rowOverhead_ge_one (H : ℕ) : 1 ≤ rowOverhead H := by
  unfold rowOverhead
  linarith [rowFactor_nonneg H]

/-- The chosen halving count covers all time slots and terminal columns. -/
lemma row_rounds (hh : h ≤ H) (hd : d ≤ 2 ^ H) :
    16 * (Fintype.card (Slot h) + rounds H * d) ≤ 2 ^ rounds H := by
  have hr : rounds H ≤ 8 * 2 ^ H := by
    clear hh hd
    unfold rounds
    induction H with
    | zero => norm_num
    | succ H ih => rw [pow_succ]; omega
  rw [card_slot]
  have hl : 2 ^ h ≤ 2 ^ H * 2 ^ H := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 16 * (2 ^ H * 2 ^ H + 8 * 2 ^ H * 2 ^ H) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add hl (Nat.mul_le_mul hr hd))
    _ ≤ 2 ^ (H + H + 8) := by rw [pow_add _ _ 8, pow_add]; nlinarith
    _ = _ := by unfold rounds; rw [two_mul]

/-- A complete tree has at least one time slot. -/
lemma duration_one (h : ℕ) : 1 ≤ duration h :=
  one_le_sqrt.mpr (one_le_pow₀ (by norm_num))

/-- Per-mask cost from group testing. R bounds the square root of
the number of output columns, C the scalar cost in either half. -/
def probeCost (h d : ℕ) (R C : ℝ) :=
  8 * √(d : ℝ) * (duration h * (1 + h * (2 * (R * C))))

private lemma list_bound (hh : h ≤ H) (hr : 1 ≤ R) (hc : 1 ≤ C)
    (hd : √(d : ℝ) ≤ R) :
    listCost h (d * rounds H) (R * C) C ≤
      duration h * √(d : ℝ) * (R * C) *
        (3 * ((H * (rounds H : ℝ) + rounds H * 3) + rounds H)) := by
  have ht := duration_pos h
  have hr0 : 0 ≤ R := by linarith
  have hc0 : 0 ≤ C := by linarith
  have hs : √(rounds H : ℝ) ≤ rounds H := by
    have hh' : 1 ≤ (rounds H : ℝ) := by exact_mod_cast (show 1 ≤ rounds H by unfold rounds; omega)
    exact sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hm : (d : ℝ) ≤ √(d : ℝ) * R := by
    simpa [mul_self_sqrt (Nat.cast_nonneg (α := ℝ) d)] using
      mul_le_mul_of_nonneg_left hd (sqrt_nonneg (d : ℝ))
  have he : (h : ℝ) ≤ H := by exact_mod_cast hh
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul he hs (sqrt_nonneg _) (Nat.cast_nonneg _))
    (show 0 ≤ duration h * √(d : ℝ) * R * C by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul hm
    (one_le_mul_of_one_le_of_one_le (duration_one h) hc) zero_le_one (by positivity))
    (Nat.cast_nonneg (α := ℝ) (rounds H))
  have h₃ := mul_le_mul_of_nonneg_right hm
    (show 0 ≤ (rounds H : ℝ) * duration h * C by positivity)
  unfold listCost prefixCost
  push_cast
  rw [sqrt_mul (by positivity)]
  linarith

/-- The cost after lifting a single batch to the complete vector. -/
theorem row_arithmetic (hh : h ≤ H) (hr : 1 ≤ R) (hc : 1 ≤ C)
    (hd : √(d : ℝ) ≤ R) :
    54 * rounds H * (maskCost H (rounds H) (probeCost h d R C) +
      listCost h (d * rounds H) (R * C) C) ≤
      duration h * √(d : ℝ) * (R * C) * rowFactor H := by
  have ht := duration_pos h
  have he : (h : ℝ) ≤ H := by exact_mod_cast hh
  have hrc := one_le_mul_of_one_le_of_one_le hr hc
  have ha : 1 + (h : ℝ) * (2 * (R * C)) ≤ (R * C) * (1 + 2 * H) := by
    linarith [mul_le_mul_of_nonneg_right he (zero_le_one.trans hrc)]
  have hm := mul_le_mul_of_nonneg_left ha
    (show 0 ≤ 8 * √(d : ℝ) * duration h by positivity)
  have hs := mul_le_mul_of_nonneg_left hm
    (sq_nonneg (2 * ((rounds H : ℝ) * H + 1)))
  have hl := list_bound hh hr hc hd
  have htot := mul_le_mul_of_nonneg_left (add_le_add hs hl)
    (show 0 ≤ 54 * (rounds H : ℝ) by positivity)
  unfold probeCost maskCost rowFactor
  linarith only [htot]

end MonoidProduct.Tropical.LongProduct
