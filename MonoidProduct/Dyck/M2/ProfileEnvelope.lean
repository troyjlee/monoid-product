import MonoidProduct.Dyck.M2.ProfileRoot

set_option linter.style.header false

/-! # Direct envelope closure for the concrete stratified implementation

The implementation may prove the simpler eighth-power budget directly,
instead of first proving the sharper logarithmic quarter-power expression.
The same bounded potential and constants still close the exact dual induction.
-/
namespace MonoidProduct.M2

/-- A good-child envelope gain directly pays an eighth-power preparation budget. -/
theorem rootProfile_close_envelope (A B C g : ℝ) (M m j : ℕ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hg : 0 ≤ g) (hM : 4 ≤ M)
    (hpay : 1089 * C ≤ g * B * rootEnvelopeGain M)
    (hj : j < m) (hlarge : M ≤ m → 4 * j ≤ 3 * m) :
    C * rootEnvelope m + ((1 - g) * rootProfile A B m + g * rootProfile A B j) ≤
      rootProfile A B m := by
  have hpay' : C ≤ g * B * rootEnvelopeGain M := by linarith
  have hp := mul_le_mul_of_nonneg_right hpay' (rootEnvelope_pos m).le
  have hs := mul_le_mul_of_nonneg_left (rootProfile_gap A B hB M m j hM hj hlarge) hg
  nlinarith

/-- Terminal labels pay the direct envelope budget uniformly at all counts. -/
theorem rootProfile_terminal_envelope (A B C : ℝ) (m : ℕ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hA : B + 1089 * C ≤ A) : C * rootEnvelope m ≤ rootProfile A B m := by
  have h := mul_le_mul_of_nonneg_left (rootEnvelope_le_one m) hC
  have hb := (rootProfile_bounds A B hB m).1
  nlinarith

/-- The actual physical-length recurrence closes with the direct power envelope. -/
theorem rootProfile_close_length_envelope (A B C g W : ℝ) (L M m j : ℕ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hg : 0 ≤ g) (hM : 4 ≤ M)
    (hpay : 1089 * C ≤ g * B * rootEnvelopeGain M)
    (hj : j < m) (hlarge : M ≤ m → 4 * j ≤ 3 * m)
    (hW : W ≤ C * Real.sqrt (L : ℝ) * rootEnvelope m +
      Real.sqrt (L : ℝ) * ((1 - g) * rootProfile A B m + g * rootProfile A B j)) :
    W ≤ Real.sqrt (L : ℝ) * rootProfile A B m := by
  have h := mul_le_mul_of_nonneg_left
    (rootProfile_close_envelope A B C g M m j hB hC hg hM hpay hj hlarge)
    (Real.sqrt_nonneg (L : ℝ))
  calc
    W ≤ _ := hW
    _ = Real.sqrt (L : ℝ) * (C * rootEnvelope m +
        ((1 - g) * rootProfile A B m + g * rootProfile A B j)) := by ring
    _ ≤ _ := h

end MonoidProduct.M2
