import MonoidProduct.Quantum.EnvelopeDisplays
import MonoidProduct.Dyck.Monoid.Peel

set_option linter.style.header false

/-!
# A single inverse monoid witnessing the cube-root lower bound

Take the largest height `k` with `(k + 2)³ ≤ N`. The same Dyck monoid
works for every sufficiently long word, including odd lengths.
-/

namespace MonoidProduct.Sharp
open QuantumQueryComplexity

/-- Each Dyck normal form has a unique inverse in the semigroup sense. -/
theorem dyck_inverse {k : ℕ} (x : DyckNF k) :
    ∃! y, x * y * x = x ∧ y * x * y = y :=
  ⟨x.inv, ⟨mul_inv_mul x, inv_mul_inv x⟩, fun _ h => inv_unique h.1 h.2⟩

/-- For each order budget `N ≥ 2^27` one aperiodic inverse monoid attains
`2^(N^(1/3)/40) √n` for **all** lengths `n ≥ 2^(N^(1/3))`. -/
theorem cubeRoot_inverse_witness {N : ℕ} (hN : 2 ^ 27 ≤ N) :
    ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M) (_ : IsAperiodicMonoid M),
      Fintype.card M ≤ N ∧ (∀ x : M, ∃! y, x * y * x = x ∧ y * x * y = y) ∧
      ∀ n : ℕ, (2 : ℝ) ^ ((N : ℝ) ^ (1 / 3 : ℝ)) ≤ n →
        (2 : ℝ) ^ ((N : ℝ) ^ (1 / 3 : ℝ) / 40) * Real.sqrt n ≤
          (qQuery (orderedProd : (Fin n → M) → M) (1 / 3) : ℝ) := by
  let k := cubeDepth N
  let r := (N : ℝ) ^ (1 / 3 : ℝ)
  have hk : 443 ≤ k :=
    Nat.le_findGreatest (P := fun k => (k + 2) ^ 3 ≤ N) (by omega) (by norm_num; omega)
  have hkN : (k + 2) ^ 3 ≤ N := cubeDepth_spec (by omega)
  refine ⟨DyckNF k, inferInstance, inferInstance, inferInstance, inferInstance,
    (card_dyckNF_le_cube k).trans hkN, dyck_inverse, ?_⟩
  intro n hn
  have hkr : (k : ℝ) ≤ r := by
    have hc : (k : ℝ) ^ 3 ≤ N := by
      exact_mod_cast (Nat.pow_le_pow_left (Nat.le_add_right k 2) 3).trans hkN
    calc (k : ℝ) = ((k : ℝ) ^ 3) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ r := Real.rpow_le_rpow (by positivity) hc (by norm_num)
  have hkn : 2 ^ k ≤ n := by
    have h := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hkr).trans hn
    rw [Real.rpow_natCast] at h
    exact_mod_cast h
  refine le_trans ?_ (envD_dyck_qQuery_two_pow (by omega) hkn)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hr : r < (k : ℝ) + 3 := envD_rpow_third_lt_cubeDepth N
  have hk' : (443 : ℝ) ≤ k := by exact_mod_cast hk
  calc (2 : ℝ) ^ (r / 40)
      ≤ 7 / 11008 * (2 : ℝ) ^ (r / 40 + 11) := by
        rw [Real.rpow_add (by norm_num)]
        norm_num
        linarith [show 0 ≤ (2 : ℝ) ^ (r / 40) by positivity]
    _ ≤ 7 / 11008 * (2 : ℝ) ^ ((k : ℝ) / 20) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by norm_num) (by linarith)) (by norm_num)

end MonoidProduct.Sharp
