import MonoidProduct.Stock.RadiusCost

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Actual one-sample stochastic weights

A uniform physical start followed by the certified upward estimator gives the
auxiliary sample used in OR composition. Its first and second moments and its
input-sensitive preparation cost are proved from the concrete query routine.
-/
namespace MonoidProduct.ColoredInversion.RadiusPreparation
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open StochasticWeights
open scoped BigOperators

variable {V : Type} [Fintype V] [LinearOrder V] {n : ℕ}

/-- Uniform physical start mass for a nonempty child. -/
noncomputable def startWeight (_ : Fin n) : ℝ := (n : ℝ)⁻¹

/-- Uniform start masses are nonnegative. -/
theorem startWeight_nonneg (p : Fin n) : 0 ≤ startWeight p := by unfold startWeight; positivity

/-- Uniform start masses sum to one on a nonempty child. -/
theorem startWeight_sum (hn : 0 < n) : (∑ p : Fin n, startWeight p) = 1 := by
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [startWeight, hne]

/-- Choose one uniform start, then run the actual upward-radius preparation. -/
noncomputable def sample (hn : 0 < n) : Preparation (Fin n) (CRecord V) (Fin (n + 1)) :=
  mixture startWeight startWeight_nonneg (startWeight_sum hn) estimate

/-- Scalar sample used to perturb a child norm weight. -/
noncomputable def sampleValue (o : Fin (n + 1)) : ℝ := Real.sqrt (o.val : ℝ) / Real.sqrt (n : ℝ)

/-- The normalized compatible-prefix potential. -/
noncomputable def normalizedPotential (x : CWord n V) : ℝ :=
  potential x / ((n : ℝ) * Real.sqrt (n : ℝ))

/-- Every possible output label, including zero-probability labels, gives a
scalar in `[0,1]`; no sample-validity verifier is needed. -/
theorem sampleValue_mem_unit (hn : 0 < n) (o : Fin (n + 1)) :
    0 ≤ sampleValue o ∧ sampleValue o ≤ 1 := by
  have hpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  constructor
  · exact div_nonneg (Real.sqrt_nonneg _) hpos.le
  · apply (div_le_one hpos).mpr
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show o.val ≤ n by have := o.isLt; omega))

/-- Exact averaging law for any scalar function of the sampled estimate. -/
theorem sample_expectation (hn : 0 < n) (x : CWord n V) (g : Fin (n + 1) → ℝ) :
    (∑ o, (sample hn).prob x o * g o) =
      (n : ℝ)⁻¹ * ∑ p : Fin n, ∑ o, (estimate p).prob x o * g o := by
  simp only [sample, mixture_prob, startWeight, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Finset.mul_sum, mul_assoc]

/-- The full potential is the sum of the true square-root radii. -/
theorem potential_eq_sum (x : CWord n V) :
    potential x = ∑ p : Fin n, Real.sqrt (radiusAt x n p.val : ℝ) := by
  have hI : interval n 0 n = Finset.univ := by ext i; simp [i.isLt]
  simp [potential, intervalPotential, hI]

/-- Exact normalized form of the sample's first moment. -/
theorem sample_mean_eq (hn : 0 < n) (x : CWord n V) :
    (∑ o, (sample hn).prob x o * sampleValue o) =
      (∑ p : Fin n, ∑ o, (estimate p).prob x o * Real.sqrt (o.val : ℝ)) /
        ((n : ℝ) * Real.sqrt (n : ℝ)) := by
  rw [sample_expectation]
  simp only [sampleValue, ← mul_div_assoc, ← Finset.sum_div]
  ring

/-- The actual sample's mean is at least the normalized potential. -/
theorem sample_mean_lower (hn : 0 < n) (x : CWord n V) :
    normalizedPotential x ≤ ∑ o, (sample hn).prob x o * sampleValue o := by
  rw [sample_mean_eq, normalizedPotential, potential_eq_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum (fun p _ => sqrt_radius_le_estimate_mean p x)

/-- The actual sample's mean has at most the stated multiplicative upward bias. -/
theorem sample_mean_upper (hn : 0 < n) (x : CWord n V) :
    (∑ o, (sample hn).prob x o * sampleValue o) ≤ (1 + epsilon) * normalizedPotential x := by
  rw [sample_mean_eq, normalizedPotential, potential_eq_sum]
  have h := Finset.sum_le_sum (fun p (_ : p ∈ (Finset.univ : Finset (Fin n))) => estimate_sqrt_mean p x)
  rw [← Finset.mul_sum] at h
  have hd := div_le_div_of_nonneg_right h (show 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) by positivity)
  simpa only [mul_div_assoc] using hd

/-- The required second moment follows pointwise from `0≤U≤1`, without any
independence or concentration premise. -/
theorem sample_second_moment (hn : 0 < n) (x : CWord n V) :
    (∑ o, (sample hn).prob x o * sampleValue o ^ 2) ≤ (1 + epsilon) * normalizedPotential x := by
  apply le_trans _ (sample_mean_upper hn x)
  apply Finset.sum_le_sum
  intro o _
  apply mul_le_mul_of_nonneg_left _ ((sample hn).prob_nonneg x o)
  have h := sampleValue_mem_unit hn o
  nlinarith

/-- Sampling one random start costs `O(Φ/n)` expected physical queries. -/
theorem sample_cost (hn : 0 < n) (x : CWord n V) :
    (sample hn).cost x ≤ (480004 * queryConstant) * potential x / n := by
  rw [sample, mixture_cost]
  have h := Finset.sum_le_sum (fun p (_ : p ∈ (Finset.univ : Finset (Fin n))) =>
    mul_le_mul_of_nonneg_left (estimate_cost p x) (startWeight_nonneg p))
  apply h.trans_eq
  simp only [startWeight, ← Finset.mul_sum, ← potential_eq_sum]
  ring

/-- One sample also obeys a uniform square-root physical-size cap. -/
theorem sample_cap (hn : 0 < n) (x : CWord n V) :
    (sample hn).cost x ≤ (240001 * queryConstant) * Real.sqrt (n : ℝ) := by
  rw [sample, mixture_cost]
  calc
    _ ≤ ∑ p : Fin n, startWeight p * ((240001 * queryConstant) * Real.sqrt (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro p _
      apply mul_le_mul_of_nonneg_left _ (startWeight_nonneg p)
      apply (estimate_cap p x).trans
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n p.val))
        (mul_nonneg (by norm_num) queryConstant_pos.le)
    _ = _ := by rw [← Finset.sum_mul, startWeight_sum hn, one_mul]

end MonoidProduct.ColoredInversion.RadiusPreparation
