import MonoidProduct.Dyck.FixedHeight.GeneralHeightInduction
import MonoidProduct.Dyck.FixedHeight.GeneralHeightCoefficientFinal
import MonoidProduct.Dyck.FixedHeight.GeneralHeightIterateBound
import MonoidProduct.Dyck.FixedHeight.GeneralPhysicalProductNative

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Unconditional cubic-exponential height bound for full monoid products

Every eligible dual, physical finder, finite sampler, validity factor and
recursive continuation is constructed below the final induction. The native
endpoints quantify over the full original monoid alphabet and have a fixed
worst-case query count. They assert query complexity, not efficient gates or
classical circuit synthesis.
-/
namespace MonoidProduct.FixedHeight
open QuantumQueryComplexity GeneralBoundary GeneralTerminal

/-- The actual simultaneous induction closes with one universal cubic exponent.
No preparation, dual-existence, event-oracle or analytic premise remains. -/
theorem exists_heightData_exp_cubic : ∃ c : ℕ, ∀ k : ℕ,
    Nonempty (HeightData k k ((2 : ℝ)^(c*(k+1)^3))) := by
  obtain ⟨A, hA, hdata⟩ := exists_heightData_all
  obtain ⟨c, hc⟩ := exists_heightStepCoefficient_bound
  obtain ⟨d, hd⟩ := exists_nat_ge A
  have hAd : A ≤ (2 : ℝ)^d := hd.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  refine ⟨8*c+d+6, ?_⟩
  intro k
  obtain ⟨P⟩ := hdata k
  have hbound := heightIterateCoefficient_cubic A heightRawCoefficient c d k (k-1)
    hA hAd heightRawCoefficient_nonneg (hc k) (by omega)
  exact ⟨P.enlarge hbound⟩

/-- Full product over arbitrary Mₖ letters has actual finite native circuits
with success at least 2/3 and a universal `2^(C*(k+1)^3) sqrt(n)` query cap.
The harmless height shift includes k=0; length zero is included exactly. -/
theorem exists_nativeProduct_exp_cubic : ∃ c : ℕ, ∀ k n : ℕ,
    ∃ A : NativeProductCircuit k n, A.Correct (1 / 3) ∧
      (A.queries : ℝ) ≤ (2 : ℝ)^(c*(k+1)^3)*Real.sqrt (n : ℝ) := by
  obtain ⟨c, hdata⟩ := exists_heightData_exp_cubic
  refine ⟨c+27, ?_⟩
  intro k n
  obtain ⟨P⟩ := hdata k
  exact (P.product k le_rfl).exists_nativeProduct_cubic c (P.product_bound k le_rfl) n

/-- For positive heights the native bound has literally the requested cubic
height exponent, without a shift: `2^(C*k^3) sqrt(n)`. -/
theorem exists_nativeProduct_exp_cubic_positive : ∃ c : ℕ, ∀ k : ℕ, 1 ≤ k →
    ∀ n : ℕ, ∃ A : NativeProductCircuit k n, A.Correct (1 / 3) ∧
      (A.queries : ℝ) ≤ (2 : ℝ)^(c*k^3)*Real.sqrt (n : ℝ) := by
  obtain ⟨c, hnative⟩ := exists_nativeProduct_exp_cubic
  refine ⟨8*c, ?_⟩
  intro k hk n
  obtain ⟨A, hA, hc⟩ := hnative k n
  refine ⟨A, hA, hc.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply pow_le_pow_right₀ (by norm_num)
  have hp : (k+1)^3 ≤ (2*k)^3 := Nat.pow_le_pow_left (by omega) 3
  have he : (2*k)^3=8*k^3 := by ring
  rw [he] at hp
  nlinarith

/-- Native bounded-error quantum query complexity of the full product obeys
the same universal cubic-exponential bound on every height and length. -/
theorem product_qQuery_exp_cubic : ∃ c : ℕ, ∀ k n : ℕ,
    (qQuery (orderedProd : (Fin n → DyckNF k) → DyckNF k) (1 / 3) : ℝ) ≤
      (2 : ℝ)^(c*(k+1)^3)*Real.sqrt (n : ℝ) := by
  obtain ⟨c, hnative⟩ := exists_nativeProduct_exp_cubic
  refine ⟨c, ?_⟩
  intro k n
  obtain ⟨A, hA, hc⟩ := hnative k n
  have hq : qQuery (orderedProd : (Fin n → DyckNF k) → DyckNF k) (1 / 3) ≤ A.queries :=
    qQueryOn_le (A := A.algorithm) hA
  have hqR : (qQuery (orderedProd : (Fin n → DyckNF k) → DyckNF k) (1 / 3) : ℝ) ≤
      (A.queries : ℝ) := by exact_mod_cast hq
  exact hqR.trans hc

/-- Every fixed height has a square-root full-product bound as a direct
corollary of the uniform cubic-exponential native theorem. -/
theorem product_qQuery_isBigO_sqrt (k : ℕ) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (qQuery (orderedProd : (Fin n → DyckNF k) → DyckNF k) (1 / 3) : ℝ))
      (fun n : ℕ => Real.sqrt (n : ℝ)) := by
  obtain ⟨c, hc⟩ := product_qQuery_exp_cubic
  refine Asymptotics.IsBigO.of_bound ((2 : ℝ)^(c*(k+1)^3))
    (Filter.Eventually.of_forall ?_)
  intro n
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_nonneg (Real.sqrt_nonneg _)] using hc k n

end MonoidProduct.FixedHeight
