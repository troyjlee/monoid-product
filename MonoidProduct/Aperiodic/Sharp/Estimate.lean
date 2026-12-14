import MonoidProduct.Aperiodic.Sharp.Algebra
import MonoidProduct.Aperiodic.Sharp.FibreDegree
import MonoidProduct.Aperiodic.Sharp.Separate

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Cost of removing an ideal with no large regular class

Apply separation twice. First recover the image modulo the stable kernel
from the small matrix projections. This step uses the entire monoid as the
ideal. Then recover the original word from that image and the Rees quotient.
Only the first step pays a polynomial in the size of the entire monoid.
-/

namespace MonoidProduct.Sharp
open BlockTriangular QuantumQueryComplexity

private theorem degree_cost_ge_one {d : ℕ} (hd : 1 ≤ d) : 1 ≤ 4 * (d : ℝ) ^ 3 :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by exact_mod_cast hd))

private theorem pay_stable {m N : ℕ} {A : ℝ}
    (hm : 1 ≤ m) (hn : m ≤ N) (ha : 1 ≤ A) :
    1000 * (4 * ((m ^ 2 : ℕ) : ℝ) ^ 3) * (2 * (N:ℝ) * A + 1) ≤
      (2 * (N:ℝ)) ^ 16 * A := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hm.trans hn
  have hA : 0 ≤ A := by linarith
  have hprod : 1 ≤ (N:ℝ) * A := one_le_mul_of_one_le_of_one_le hN ha
  push_cast
  calc
    _ ≤ 1000 * (4 * ((N:ℝ) ^ 2) ^ 3) * (3 * (N:ℝ) * A) := by
      have h : 2 * (N:ℝ) * A + 1 ≤ 3 * (N:ℝ) * A := by linarith
      gcongr
    _ = 12000 * (N:ℝ) ^ 7 * A := by ring
    _ ≤ 2 ^ 16 * (N:ℝ) ^ 16 * A := by
      gcongr <;> norm_num
    _ = _ := by rw [mul_pow]

private theorem pay_tail (m : ℕ) :
    1000 * (4 * ((m + 2 : ℕ) : ℝ) ^ 3) ≤ (2 * (1 + (m:ℝ))) ^ 16 := by
  push_cast
  have hm : 1 ≤ 1 + (m:ℝ) := by simp
  calc
    _ ≤ 1000 * (4 * (2 * (1 + (m:ℝ))) ^ 3) := by gcongr; linarith
    _ = 32000 * (1 + (m:ℝ)) ^ 3 := by ring
    _ ≤ 2 ^ 16 * (1 + (m:ℝ)) ^ 16 := by
      gcongr <;> norm_num
    _ = _ := by rw [mul_pow]

/-- Recovery of the stable image costs a polynomial times the small-matrix bound. -/
theorem stable_image {N t : ℕ} {A : ℝ} {M : Type} [Monoid M] [Fintype M]
    [DecidableEq M] [IsAperiodicMonoid M] (hm : MatBound N t A) (ha : 1 ≤ A)
    (hn : Fintype.card M ≤ N) :
    DiagonalRootFamily (Image (stableKer t M)) ((2 * (N:ℝ)) ^ 16 * A) := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast Fintype.card_pos.trans_le hn
  have hA : 1 ≤ 2 * (N:ℝ) * A :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hN) ha
  refine DiagonalRootFamily.mono (separate Finset.univ_nonempty
    (fun _ {_} _ _ => Finset.mem_univ _) hA le_rfl
    (degree_cost_ge_one (one_le_pow₀ Fintype.card_pos)) (small_image hm ha hn)
    ?_ (stable_degree t M).cost) (pay_stable Fintype.card_pos hn ha)
  intro J hJ
  exact (J.one_notMem (hJ.symm ▸ Finset.mem_univ 1)).elim

/-- The local ideal estimate, with a single polynomial exponent for both steps. -/
theorem ideal_estimate : IdealEstimate 16 := by
  intro N t A B _ hA hB hm M _ _ _ _ hn hne hQ
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast Fintype.card_pos.trans_le hn
  have hp : 1 ≤ (2 * (N:ℝ)) ^ 16 * A :=
    one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) hN)) hA
  refine DiagonalRootFamily.mono (separate hne free_mul hp hB
    (degree_cost_ge_one (Nat.succ_pos _)) (stable_image hm hA hn) hQ
    (tail_degree (tail_nil t M)).cost) ?_
  rw [add_comm _ B]
  exact mul_le_mul_of_nonneg_right (pay_tail _) (by linarith)

end MonoidProduct.Sharp
