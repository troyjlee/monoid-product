import MonoidProduct.Dyck.Sharp.Bounds
import MonoidProduct.Quantum.Envelope

set_option linter.style.header false

/-!
# The transition to linear cost

A fixed positive multiple of the three-halves power of the binary
logarithm suffices for linear query complexity. The multiplicative
constant in the lower bound may depend on this multiple.
-/

namespace MonoidProduct.DyckSharp

open QuantumQueryComplexity

variable {h n N : ℕ} {A ε : ℝ}

private theorem cap {X O : Type} [Fintype X] [DecidableEq X]
    [DecidableEq O] [Nonempty O] (f : (Fin n → X) → O) :
    (qQuery f (1 / 3) : ℝ) ≤ n := by
  have hc := qQueryOn_le_card (id_det f) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [Fintype.card_fin] at hc
  exact_mod_cast hc

/-- Near-linear lower bound for the language above an explicit logarithmic height. -/
theorem language_near_linear (he : Even n) (hh : 1 ≤ h) (hn : 2 ≤ n) (hε : 0 < ε)
    (ht : Real.sqrt (60000 / ε) * Real.logb 2 n ≤ h) :
    7 / 704512 * (n : ℝ) ^ (1 - ε) ≤ (qQuery (dyck h n) (1 / 3) : ℝ) :=
  near_linear_bound (by norm_num) (by norm_num) hε hh hn
    (by simpa only [show (2 : ℝ) * 30000 = 60000 by norm_num] using ht)
    (language_smooth he hh hn)

/-- Near-linear lower bound for the full product above an explicit logarithmic height. -/
theorem product_near_linear (hh : 1 ≤ h) (hn : 2 ≤ n) (hε : 0 < ε)
    (ht : Real.sqrt (480000 / ε) * Real.logb 2 n ≤ h) :
    7 / 704512 * (n : ℝ) ^ (1 - ε) ≤
      (qQuery (orderedProd : (Fin n → DyckNF h) → DyckNF h) (1 / 3) : ℝ) :=
  near_linear_bound (by norm_num) (by norm_num) hε hh hn
    (by simpa only [show (2 : ℝ) * 240000 = 480000 by norm_num] using ht)
    (product_smooth_simple hh hn)

/-- Linear cost for bounded-height Dyck recognition. Odd lengths are excluded
because recognition there is constant. -/
theorem language_linear (he : Even n) (hh : 1 ≤ h) (hn : 2 ≤ n) (hA : 0 < A)
    (ht : A * Real.logb 2 n ^ (3 / 2 : ℝ) ≤ h) :
    7 / 704512 * Real.exp (-30000 / A ^ 2) * (n : ℝ) ≤
      (qQuery (dyck h n) (1 / 3) : ℝ) ∧
    (qQuery (dyck h n) (1 / 3) : ℝ) ≤ n :=
  ⟨linear_bound (by norm_num) (by norm_num) hA hh hn ht (language_smooth he hh hn), cap _⟩

/-- Linear cost for the product of arbitrary Dyck monoid elements at either parity. -/
theorem product_linear (hh : 1 ≤ h) (hn : 2 ≤ n) (hA : 0 < A)
    (ht : A * Real.logb 2 n ^ (3 / 2 : ℝ) ≤ h) :
    7 / 704512 * Real.exp (-240000 / A ^ 2) * (n : ℝ) ≤
      (qQuery (orderedProd : (Fin n → DyckNF h) → DyckNF h) (1 / 3) : ℝ) ∧
    (qQuery (orderedProd : (Fin n → DyckNF h) → DyckNF h) (1 / 3) : ℝ) ≤ n :=
  ⟨linear_bound (by norm_num) (by norm_num) hA hh hn ht (product_smooth_simple hh hn), cap _⟩

/-- A Dyck monoid fits in a size budget proportional to log₂(n)^(9/2)
and forces linear worst-case complexity for aperiodic products. -/
theorem envelope_linear (hn : 2 ≤ n)
    (hN : 64 * Real.logb 2 n ^ (9 / 2 : ℝ) ≤ (N : ℝ)) :
    7 / 704512 * Real.exp (-240000) * (n : ℝ) ≤ aperiodicEnvelope N n ∧
    aperiodicEnvelope N n ≤ n := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 ≤ Real.logb 2 n :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by linarith : (0 : ℝ) < n)).mpr
      (by rw [Real.rpow_one]; exact h2)
  let x := Real.logb 2 n ^ (3 / 2 : ℝ)
  have hx : 1 ≤ x := Real.one_le_rpow hl (by norm_num)
  have hx0 : 0 ≤ x := by linarith
  let h := ⌈x⌉₊
  have hle : x ≤ h := Nat.le_ceil x
  have hh : 1 ≤ h := by exact_mod_cast hx.trans hle
  have hsize : Fintype.card (DyckNF h) ≤ N := by
    refine (card_dyckNF_le_cube h).trans ?_
    have he : (h : ℝ) + 2 ≤ 4 * x := by
      have hc : (h : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
      linarith
    have hc : ((h : ℝ) + 2) ^ 3 ≤ (N : ℝ) := by
      refine (pow_le_pow_left₀ (by positivity) he 3).trans ?_
      rw [mul_pow, show (4 : ℝ) ^ 3 = 64 by norm_num]
      unfold x
      rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ Real.logb 2 n),
        show (3 / 2 : ℝ) * ((3 : ℕ) : ℝ) = 9 / 2 by norm_num]
      exact hN
    exact_mod_cast hc
  have hq := (product_linear hh hn (by norm_num : (0 : ℝ) < 1)
    (by rw [one_mul]; exact hle)).1
  rw [one_pow, div_one] at hq
  exact ⟨hq.trans (le_aperiodicEnvelope hsize),
    aperiodicEnvelope_le_length (Fintype.card_pos.trans_le hsize) _⟩

end MonoidProduct.DyckSharp
