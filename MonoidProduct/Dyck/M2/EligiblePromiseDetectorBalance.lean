import MonoidProduct.Dyck.M2.EligibleFamily
import MonoidProduct.Dyck.M2.ResetTerminalPreparation
import QuantumQueryComplexity.Quantum.Amplify

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Globally balanced oriented families on an explicit promise

The input read map is unchanged by restriction to a promise. Positive and
negative loads are balanced by reciprocal public scales before uniform native
circuit extraction. No input-dependent rescaling or positive-volume promise
is used.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity

/-- A filtered cross product read through an arbitrary finite promise domain. -/
def promiseFilteredSum {I S X K : Type} [Fintype I] [Fintype K] [DecidableEq S]
    (read : X → I → S) (u v : X → I → K → ℝ) (x y : X) : ℝ :=
  ∑ i, if read x i = read y i then 0 else ∑ k, u x i k * v y i k

/-- Promise-native global balancing of strictly positive public load bounds. -/
theorem hasDualOn_of_oriented_pos
    {ι σ X K : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    [Fintype X] [DecidableEq X] [Fintype K]
    (read : X → ι → σ) (f : X → Bool) (u v : X → ι → K → ℝ)
    (hcon : ∀ x y, f x = true → f y = false → promiseFilteredSum read u v x y = 1)
    {P N : ℝ} (hP0 : 0 < P) (hN0 : 0 < N)
    (hu : ∀ x, f x = true → ∑ i, ∑ k, u x i k * u x i k ≤ P)
    (hv : ∀ y, f y = false → ∑ i, ∑ k, v y i k * v y i k ≤ N) :
    HasDualOn read f (Real.sqrt (P * N)) := by
  classical
  -- the scaling
  set s : ℝ := Real.sqrt (Real.sqrt N / Real.sqrt P) with hs
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.2 hP0
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hs0 : 0 < s := Real.sqrt_pos.2 (div_pos hsN hsP)
  have hss : s * s = Real.sqrt N / Real.sqrt P := Real.mul_self_sqrt (div_pos hsN hsP).le
  have hsq : Real.sqrt (P * N) = Real.sqrt P * Real.sqrt N := Real.sqrt_mul hP0.le N
  have hload1 : s * s * P ≤ Real.sqrt (P * N) := by
    rw [hss, hsq, div_mul_eq_mul_div, ← Real.sqrt_mul_self hP0.le, Real.sqrt_mul_self hP0.le]
    rw [show Real.sqrt N * P / Real.sqrt P = Real.sqrt N * (P / Real.sqrt P) by ring]
    rw [Real.div_sqrt, mul_comm]
  have hload2 : N / (s * s) ≤ Real.sqrt (P * N) := by
    rw [hss, hsq, div_div_eq_mul_div, mul_comm N, mul_div_assoc, Real.div_sqrt]
  -- the two-copy solution, with `0/1` indicators of the output
  let p : X → ℝ := fun x => if f x = true then 1 else 0
  let q : X → ℝ := fun x => if f x = true then 0 else 1
  have hpt : ∀ x, f x = true → p x = 1 ∧ q x = 0 := fun x hx => by simp [p, q, hx]
  have hpf : ∀ x, f x = false → p x = 0 ∧ q x = 1 := fun x hx => by simp [p, q, hx]
  have hpp : ∀ x, p x * p x = p x := fun x => by cases hx : f x <;> simp [p, hx]
  have hqq : ∀ x, q x * q x = q x := fun x => by cases hx : f x <;> simp [q, hx]
  have hpq : ∀ x, p x * q x = 0 := fun x => by cases hx : f x <;> simp [p, q, hx]
  have hpq1 : ∀ x, p x + q x = 1 := fun x => by cases hx : f x <;> simp [p, q, hx]
  let U : X → ι → K ⊕ K → ℝ := fun x i k =>
    match k with
    | Sum.inl k => p x * (s * u x i k)
    | Sum.inr k => q x * (v x i k / s)
  let V : X → ι → K ⊕ K → ℝ := fun x i k =>
    match k with
    | Sum.inl k => q x * (v x i k / s)
    | Sum.inr k => p x * (s * u x i k)
  have hUV : ∀ x y i, ∑ k, U x i k * V y i k
      = p x * q y * ∑ k, u x i k * v y i k + q x * p y * ∑ k, v x i k * u y i k := by
    intro x y i
    rw [Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> simp only [U, V] <;> field_simp
  have hUU : ∀ x i, ∑ k, U x i k * U x i k
      = p x * (s * s * ∑ k, u x i k * u x i k) + q x * ((∑ k, v x i k * v x i k) / (s * s)) := by
    intro x i
    rw [Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [U]
      linear_combination (s * u x i k) ^ 2 * hpp x
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [U]
      linear_combination (v x i k / s) ^ 2 * hqq x
  have hVV : ∀ x i, ∑ k, V x i k * V x i k
      = q x * ((∑ k, v x i k * v x i k) / (s * s)) + p x * (s * s * ∑ k, u x i k * u x i k) := by
    intro x i
    rw [Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [V]
      linear_combination (v x i k / s) ^ 2 * hqq x
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [V]
      linear_combination (s * u x i k) ^ 2 * hpp x
  have hi : ∀ x y i, (if read x i = read y i then 0 else ∑ k, U x i k * V y i k)
      = p x * q y * (if read x i = read y i then 0 else ∑ k, u x i k * v y i k)
        + q x * p y * (if read x i = read y i then 0 else ∑ k, v x i k * u y i k) := by
    intro x y i
    split_ifs
    · ring
    · exact hUV x y i
  have hsum : ∀ x y, (∑ i, if read x i = read y i then 0 else ∑ k, U x i k * V y i k)
      = p x * q y * promiseFilteredSum read u v x y + q x * p y * promiseFilteredSum read v u x y := by
    intro x y
    simp only [hi, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have hswap : ∀ x y, promiseFilteredSum read v u x y = promiseFilteredSum read u v y x := by
    intro x y
    unfold promiseFilteredSum
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : read x i = read y i
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  let D : DualPairOn read (K ⊕ K) f :=
    { u := U
      v := V
      constraint := fun x y => by
        rw [hsum, hswap]
        cases hx : f x <;> cases hy : f y
        · obtain ⟨hp, hq⟩ := hpf x hx
          obtain ⟨hp', hq'⟩ := hpf y hy
          simp [hp, hq, hp', hq']
        · obtain ⟨hp, hq⟩ := hpf x hx
          obtain ⟨hp', hq'⟩ := hpt y hy
          rw [hcon y x hy hx]
          simp [hp, hq, hp', hq']
        · obtain ⟨hp, hq⟩ := hpt x hx
          obtain ⟨hp', hq'⟩ := hpf y hy
          rw [hcon x y hx hy]
          simp [hp, hq, hp', hq']
        · obtain ⟨hp, hq⟩ := hpt x hx
          obtain ⟨hp', hq'⟩ := hpt y hy
          simp [hp, hq, hp', hq'] }
  refine ⟨K ⊕ K, inferInstance, D, ⟨fun x => ?_, fun x => ?_⟩⟩
  · change ∑ i, ∑ k, U x i k * U x i k ≤ _
    simp only [hUU, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    cases hx : f x
    · obtain ⟨hp, hq⟩ := hpf x hx
      rw [hp, hq, zero_mul, zero_add, one_mul]
      exact (div_le_div_of_nonneg_right (hv x hx) (mul_self_nonneg s)).trans hload2
    · obtain ⟨hp, hq⟩ := hpt x hx
      rw [hp, hq, zero_mul, add_zero, one_mul]
      exact (mul_le_mul_of_nonneg_left (hu x hx) (mul_self_nonneg s)).trans hload1
  · change ∑ i, ∑ k, V x i k * V x i k ≤ _
    simp only [hVV, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    cases hx : f x
    · obtain ⟨hp, hq⟩ := hpf x hx
      rw [hp, hq, zero_mul, add_zero, one_mul]
      exact (div_le_div_of_nonneg_right (hv x hx) (mul_self_nonneg s)).trans hload2
    · obtain ⟨hp, hq⟩ := hpt x hx
      rw [hp, hq, zero_mul, zero_add, one_mul]
      exact (mul_le_mul_of_nonneg_left (hu x hx) (mul_self_nonneg s)).trans hload1


end MonoidProduct.M2
