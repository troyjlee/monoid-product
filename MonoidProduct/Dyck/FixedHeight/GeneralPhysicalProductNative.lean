import MonoidProduct.Dyck.FixedHeight.GeneralProductNative
import MonoidProduct.Dyck.FixedHeight.GeneralFinalValidityHull

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Native arbitrary-alphabet extraction from a proved physical product dual -/
namespace MonoidProduct.FixedHeight.GeneralTerminal
open QuantumQueryComplexity GeneralBoundary

/-- A physical product dual supplies lazy zero tests on the entire original
word, including the zero-length constant case. -/
theorem LowerProductDual.lazyZero_hasDual {k : ℕ} (D : LowerProductDual k) (n : ℕ) :
    HasDual (lazyZero k n) (2 * D.coefficient * Real.sqrt (n : ℝ)) := by
  have hd := physicalZero_hasDual D (M2.hostWindow n) le_rfl
  apply hd.ofEq
  intro x
  change decide (physicalProduct k (M2.extendWord x) (M2.hostWindow n) = DyckNF.zero) = _
  rw [show physicalProduct k (M2.extendWord x) (M2.hostWindow n) = lazyProduct k n x from
    GeneralBoundary.windowProduct_host x]
  rfl

/-- The original arbitrary-alphabet product circuit is a finite native algorithm,
with a deterministic query cap and correctness on every input. -/
theorem LowerProductDual.exists_nativeProduct {k : ℕ} (D : LowerProductDual k) (n : ℕ) :
    ∃ A : NativeProductCircuit k n, A.Correct (1 / 3) ∧
      (A.queries : ℝ) ≤
        (8192 * (1 + 24 * (k + 1 : ℝ)^2 * atomicWidth k * D.coefficient)) *
          Real.sqrt (n : ℝ) := by
  obtain ⟨A, hA, hc⟩ := exists_nativeProduct_of_lazyZero n (2 * D.coefficient)
    (mul_nonneg (by norm_num) D.nonneg) (D.lazyZero_hasDual _)
  refine ⟨A, hA, ?_⟩
  convert hc using 1 <;> ring

/-- The arbitrary-alphabet extraction overhead is at most a singly exponential
function of height, independently of the input length. -/
theorem physicalProduct_overhead_le (k : ℕ) :
    (8192 : ℕ) * (1 + 24 * (k + 1)^2 * atomicWidth k) ≤ 2^(3*k+24) := by
  have hk : k + 1 ≤ 2^(k + 1) := Nat.lt_two_pow_self.le
  have hw : atomicWidth k ≤ 2^(k + 3) := by
    unfold atomicWidth
    calc
      3*k+1 ≤ 4*(k+1) := by omega
      _ ≤ 4*2^(k+1) := Nat.mul_le_mul_left _ hk
      _ = 2^(k+3) := by rw [show k+3=(k+1)+2 by omega,pow_add]; ring
  have hpoly : 24*(k+1)^2*atomicWidth k ≤ 2^(3*k+10) := by
    calc
      _ ≤ 32*(2^(k+1))^2*2^(k+3) := by gcongr; omega
      _ = _ := by
        rw [show (32:ℕ)=2^5 by norm_num,←pow_mul,←pow_add,←pow_add]
        congr 1
        ring
  have hone : 1 ≤ 2^(3*k+10) := Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ 8192*(2^(3*k+10)+2^(3*k+10)) := by omega
    _ = 2^(3*k+24) := by
      rw [show (8192:ℕ)=2^13 by norm_num]
      calc
        _ = 2^13*2^(3*k+11) := by rw [show 3*k+11=(3*k+10)+1 by omega,pow_succ]; ring
        _ = _ := by rw [←pow_add]; congr 1; ring

/-- A common physical coefficient H is sufficient for an actual native product
cap `2^(3k+24) H sqrt(n)`; no further hidden height constant is introduced. -/
theorem LowerProductDual.exists_nativeProduct_dyadic {k : ℕ} (D : LowerProductDual k)
    (H : ℝ) (hH : 1 ≤ H) (hD : D.coefficient ≤ H) (n : ℕ) :
    ∃ A : NativeProductCircuit k n, A.Correct (1 / 3) ∧
      (A.queries : ℝ) ≤ (2 : ℝ)^(3*k+24) * H * Real.sqrt (n : ℝ) := by
  obtain ⟨A, hA, hc⟩ := D.exists_nativeProduct n
  refine ⟨A, hA, hc.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hp : (8192 : ℝ) * (1 + 24 * (k + 1 : ℝ)^2 * atomicWidth k) ≤
      (2 : ℝ)^(3*k+24) := by exact_mod_cast physicalProduct_overhead_le k
  have hf : 0 ≤ 24 * (k + 1 : ℝ)^2 * atomicWidth k := by positivity
  have hmul := mul_le_mul_of_nonneg_left hD hf
  have hbound := mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ H)
  nlinarith

/-- Once the physical induction coefficient is bounded cubically, the actual
arbitrary-alphabet native extraction preserves that same height order. -/
theorem LowerProductDual.exists_nativeProduct_cubic {k : ℕ} (D : LowerProductDual k)
    (c : ℕ) (hD : D.coefficient ≤ (2 : ℝ)^(c*(k+1)^3)) (n : ℕ) :
    ∃ A : NativeProductCircuit k n, A.Correct (1 / 3) ∧
      (A.queries : ℝ) ≤ (2 : ℝ)^((c+27)*(k+1)^3) * Real.sqrt (n : ℝ) := by
  obtain ⟨A, hA, hc⟩ := D.exists_nativeProduct_dyadic
    ((2 : ℝ)^(c*(k+1)^3)) (one_le_pow₀ (by norm_num)) hD n
  refine ⟨A, hA, hc.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have hlin : 3*k+24 ≤ 27*(k+1)^3 := by
    have he : (k+1)^3 = k^3 + 3*k^2 + 3*k + 1 := by ring
    omega
  nlinarith

end MonoidProduct.FixedHeight.GeneralTerminal
