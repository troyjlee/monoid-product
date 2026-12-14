import MonoidProduct.Dyck.Sharp.Asymptotics
import MonoidProduct.Dyck.Sharp.Compose
import MonoidProduct.Dyck.Sharp.Padding
import MonoidProduct.Dyck.Sharp.Pattern
import MonoidProduct.Dyck.Sharp.Smooth
import MonoidProduct.Dyck.Sharp.Transfer

set_option linter.style.header false

/-!
# Dyck lower bounds in the query model

The common input is a weighted pair of sign-word families. We can transfer
it directly to the language or group the signs in pairs for the full
product. In the second case the language height is 2h+1, giving twice the
height exponent and allowing arbitrary product lengths.
-/

namespace MonoidProduct.DyckSharp

open QuantumQueryComplexity

variable {h n : ℕ} {q : ℝ}

private def Pays (h n : ℕ) (q : ℝ) : Prop :=
  ∀ E, Witness h n E → 7 / 2752 * E ≤ q

private theorem language_pays : Pays h n (qQuery (dyck h n) (1 / 3) : ℝ) := by
  rintro E ⟨a, b, ha, hb, hna, hnb, hpa, hpb, he⟩
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 7 / 2752)).trans
    (transfer_language ha hb hna hnb hpa hpb)

private theorem product_pays : Pays (2 * h + 1) (2 * n)
    (qQuery (orderedProd : (Fin n → DyckNF h) → DyckNF h) (1 / 3) : ℝ) := by
  rintro E ⟨a, b, ha, hb, hna, hnb, hpa, hpb, he⟩
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 7 / 2752)).trans
    (transfer_product ha hb hna hnb hpa hpb)

private theorem exponential (hp : Pays h n q) (he : Even n) (hh : 1 ≤ h) (hn : 2 ≤ n) :
    7 / 176128 * min ((2 : ℝ) ^ ((h : ℝ) / 4)) ((n : ℝ) ^ Real.logb 187 4) *
      Real.sqrt n ≤ q := by
  rw [show (7 : ℝ) / 176128 = 7 / 11008 / 16 by norm_num]
  apply sharp_bound (by norm_num) hh hn
  intro l hl hk
  refine le_trans ?_ (hp _ (sharp_witness he hl hk (iterate_branch pattern l)))
  exact le_of_eq (by ring)

private theorem width (hp : Pays h n q) (he : Even n) (hh : 1 ≤ h) (hn : 2 ≤ n) :
    7 / 704512 * (n : ℝ) * Real.exp (-30000 * Real.logb 2 n ^ 3 / (h : ℝ) ^ 2) ≤ q := by
  rw [show (7 : ℝ) / 704512 = 7 / 11008 / 64 by norm_num,
    show (30000 : ℝ) = 10000 * (2 + 1) by norm_num]
  apply smooth_bound (by norm_num) (by norm_num) hh hn
  · have h0 := sharp_witness (l := 0) he (by simpa) (by simpa) (iterate_branch pattern 0)
    refine le_trans ?_ (hp _ h0)
    exact le_of_eq (by ring)
  · intro W l hw hlen hcap
    refine le_trans ?_ (hp _ (smooth_witness he hw hlen hcap (smooth W l hw)))
    exact le_of_eq (by ring)

/-- The language needs an exponential overhead in height until the
length-dependent factor takes over. The input length is even. -/
theorem language_exp (he : Even n) (hh : 1 ≤ h) (hn : 2 ≤ n) :
    7 / 176128 * min ((2 : ℝ) ^ ((h : ℝ) / 4)) ((n : ℝ) ^ Real.logb 187 4) *
      Real.sqrt n ≤ (qQuery (dyck h n) (1 / 3) : ℝ) :=
  exponential language_pays he hh hn

/-- The full Dyck product has height exponent h/2 for all word lengths,
with the second term controlling the short-length regime. -/
theorem product_exp (h : ℕ) (hn : 1 ≤ n) :
    7 / 176128 * min ((2 : ℝ) ^ ((h : ℝ) / 2)) ((n : ℝ) ^ Real.logb 187 4) *
      Real.sqrt n ≤
    (qQuery (orderedProd : (Fin n → DyckNF h) → DyckNF h) (1 / 3) : ℝ) :=
  paired_sharp_bound (by norm_num)
    (exponential product_pays (even_two_mul n) (by omega) (by omega))

/-- The width-dependent lower bound for bounded-height Dyck recognition. -/
theorem language_smooth (he : Even n) (hh : 1 ≤ h) (hn : 2 ≤ n) :
    7 / 704512 * (n : ℝ) * Real.exp (-30000 * Real.logb 2 n ^ 3 / (h : ℝ) ^ 2) ≤
    (qQuery (dyck h n) (1 / 3) : ℝ) :=
  width language_pays he hh hn

/-- The width-dependent lower bound for the full Dyck product, including
height zero and lengths of either parity. -/
theorem product_smooth (h : ℕ) (hn : 1 ≤ n) :
    7 / 704512 * (n : ℝ) *
      Real.exp (-30000 * Real.logb 2 (2 * n : ℕ) ^ 3 / ((h : ℝ) + 1) ^ 2) ≤
    (qQuery (orderedProd : (Fin n → DyckNF h) → DyckNF h) (1 / 3) : ℝ) :=
  paired_smooth_bound (by norm_num) (by norm_num)
    (width product_pays (even_two_mul n) (by omega) (by omega))

/-- At positive height the product bound can also use log₂ n and h. -/
theorem product_smooth_simple (hh : 1 ≤ h) (hn : 2 ≤ n) :
    7 / 704512 * (n : ℝ) * Real.exp (-240000 * Real.logb 2 n ^ 3 / (h : ℝ) ^ 2) ≤
    (qQuery (orderedProd : (Fin n → DyckNF h) → DyckNF h) (1 / 3) : ℝ) := by
  rw [show (240000 : ℝ) = 8 * 30000 by norm_num]
  exact paired_smooth_simple (by norm_num) (by norm_num) hh hn
    (width product_pays (even_two_mul n) (by omega) (by omega))

end MonoidProduct.DyckSharp
