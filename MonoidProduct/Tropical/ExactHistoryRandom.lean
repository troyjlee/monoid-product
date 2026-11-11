import MonoidProduct.Tropical.ExactHistory

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Finite public seeds for exact-history composition

A finite input-independent distribution over exact procedures can be averaged
at the factor level: the seed blocks are orthogonal and the factors are scaled
by the square root of the seed probability. Both loads are the expected
pointwise loads. Each seed's retained history must determine the same final
output; this is an exact/zero-error premise, not a bounded-error assertion.
-/

namespace MonoidProduct.Tropical.ExactHistory

open QuantumQueryComplexity
open scoped BigOperators

variable {I S X A O R : Type} [Fintype I] [DecidableEq I]
  [DecidableEq S] [Fintype X] [DecidableEq X]
  [DecidableEq A] [DecidableEq O] [Fintype R]

/-- Orthogonal seed blocks preserve the probability-weighted inner products. -/
private theorem sum_seed_mul {K : R → Type} [∀ r, Fintype (K r)]
    (p : R → ℝ) (hp : ∀ r, 0 ≤ p r) (u v : ∀ r, K r → ℝ) :
    (∑ q : Σ r, K r, (Real.sqrt (p q.1) * u q.1 q.2) *
      (Real.sqrt (p q.1) * v q.1 q.2)) =
      ∑ r, p r * ∑ k, u r k * v r k := by
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  calc
    (Real.sqrt (p r) * u r k) * (Real.sqrt (p r) * v r k) =
      (Real.sqrt (p r)) ^ 2 * (u r k * v r k) := by ring
    _ = _ := by rw [Real.sq_sqrt (hp r)]

/-- An explicit finite convex combination of two-family solutions for the
same output and the same physical observation map. -/
noncomputable def averageDual {K : R → Type} [∀ r, Fintype (K r)]
    {read : X → I → S} {f : X → O} (p : R → ℝ)
    (hp : ∀ r, 0 ≤ p r) (hprob : ∑ r, p r = 1)
    (Q : ∀ r, DualPairOn read (K r) f) : DualPairOn read (Σ r, K r) f where
  u x i q := Real.sqrt (p q.1) * (Q q.1).u x i q.2
  v x i q := Real.sqrt (p q.1) * (Q q.1).v x i q.2
  constraint x y := by
    have hstep (i : I) :
        (if read x i = read y i then (0 : ℝ) else
          ∑ q : Σ r, K r, (Real.sqrt (p q.1) * (Q q.1).u x i q.2) *
            (Real.sqrt (p q.1) * (Q q.1).v y i q.2)) =
        ∑ r, p r * (if read x i = read y i then (0 : ℝ) else
          ∑ k, (Q r).u x i k * (Q r).v y i k) := by
      by_cases hi : read x i = read y i
      · simp [hi]
      · simp only [ite_eq_right hi]
        exact sum_seed_mul p hp (fun r => (Q r).u x i) (fun r => (Q r).v y i)
    simp_rw [hstep]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, DualPairOn.constraint]
    rw [← Finset.sum_mul, hprob, one_mul]

/-- The first load is exactly the expected first load. -/
theorem averageDual_sum_u_sq {K : R → Type} [∀ r, Fintype (K r)]
    {read : X → I → S} {f : X → O} (p : R → ℝ)
    (hp : ∀ r, 0 ≤ p r) (hprob : ∑ r, p r = 1)
    (Q : ∀ r, DualPairOn read (K r) f) (x : X) :
    (∑ i, ∑ q, (averageDual p hp hprob Q).u x i q *
      (averageDual p hp hprob Q).u x i q) =
      ∑ r, p r * ∑ i, ∑ k, (Q r).u x i k * (Q r).u x i k := by
  change (∑ i, ∑ q : Σ r, K r, (Real.sqrt (p q.1) * (Q q.1).u x i q.2) *
    (Real.sqrt (p q.1) * (Q q.1).u x i q.2)) = _
  have hstep (i : I) :=
    sum_seed_mul p hp (fun r => (Q r).u x i) (fun r => (Q r).u x i)
  simp_rw [hstep]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]

/-- The second load is exactly the expected second load. -/
theorem averageDual_sum_v_sq {K : R → Type} [∀ r, Fintype (K r)]
    {read : X → I → S} {f : X → O} (p : R → ℝ)
    (hp : ∀ r, 0 ≤ p r) (hprob : ∑ r, p r = 1)
    (Q : ∀ r, DualPairOn read (K r) f) (x : X) :
    (∑ i, ∑ q, (averageDual p hp hprob Q).v x i q *
      (averageDual p hp hprob Q).v x i q) =
      ∑ r, p r * ∑ i, ∑ k, (Q r).v x i k * (Q r).v x i k := by
  change (∑ i, ∑ q : Σ r, K r, (Real.sqrt (p q.1) * (Q q.1).v x i q.2) *
    (Real.sqrt (p q.1) * (Q q.1).v x i q.2)) = _
  have hstep (i : I) :=
    sum_seed_mul p hp (fun r => (Q r).v x i) (fun r => (Q r).v x i)
  simp_rw [hstep]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]

/-- Expected pointwise profiles for an input-independent public seed.
Dimensions may vary with the seed. -/
theorem HasProfile.average {read : X → I → S} {f : X → O}
    (p : R → ℝ) (hp : ∀ r, 0 ≤ p r) (hprob : ∑ r, p r = 1)
    (c : R → X → ℝ) (h : ∀ r, HasProfile read f (c r)) :
    HasProfile read f (fun x => ∑ r, p r * c r x) := by
  choose K hK Q hQ using h
  let := hK
  refine ⟨Σ r, K r, inferInstance, averageDual p hp hprob Q, ?_, ?_⟩
  · intro x
    rw [averageDual_sum_u_sq]
    exact Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left ((hQ r).1 x) (hp r)
  · intro x
    rw [averageDual_sum_v_sq]
    exact Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left ((hQ r).2 x) (hp r)

/-- Finite-public-seed version of exact-history composition. Only the expected
sum of selected profiles is bounded; there is no worst-case-over-seeds loss.
For every seed, the exact retained history must determine `g`. -/
theorem profile_publicSeed_output [Fintype A] {m : ℕ}
    {read : X → I → S} (answer : R → Fin m → X → A) (a₀ : A)
    (c : R → Fin m → X → ℝ) (p : R → ℝ) (g : X → O) (T : X → ℝ)
    (hp : ∀ r, 0 ≤ p r) (hprob : ∑ r, p r = 1)
    (hlocal : ∀ (r : R) (j : Fin m) (t : Fin m → A),
      HasProfile (fiberRead read (preTrans (answer r) a₀ j.val) t)
        (fun z => answer r j z.val) (fun z => c r j z.val))
    (hdet : ∀ r x y, (fun j => answer r j x) = (fun j => answer r j y) → g x = g y)
    (hbudget : ∀ x, ∑ r, p r * (∑ j, c r j x) ≤ T x) :
    HasProfile read g (fun x => 2 * T x) := by
  have hseed (r : R) : HasProfile read g (fun x => 2 * ∑ j, c r j x) :=
    (profile_transcript (answer r) a₀ (c r) (hlocal r)).output g (hdet r)
  apply (HasProfile.average p hp hprob _ hseed).mono
  intro x
  calc
    (∑ r, p r * (2 * ∑ j, c r j x)) =
        2 * ∑ r, p r * (∑ j, c r j x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    _ ≤ 2 * T x := mul_le_mul_of_nonneg_left (hbudget x) (by norm_num)

end MonoidProduct.Tropical.ExactHistory
