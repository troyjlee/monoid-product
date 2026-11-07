import MonoidProduct.Stock.ChanAccounting
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Harmonic.Defs

/-!
# Chan optimization: depth-dependent amplification and contraction

These are finite-depth cost and first-error bounds for Section 8 of
`colored_inversion_stock_root_proof.tex`. All stochastic process hypotheses are
explicit; the statements do not assume good branching after a first error.
-/

namespace MonoidProduct.Stock.Chan

open scoped BigOperators

/-- A partial geometric series with nonnegative ratio below one is bounded by
its infinite sum. The bound is independent of the recursion depth. -/
theorem geometric_partial_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ) :
    (∑ h ∈ Finset.range d, r ^ h) ≤ 1 / (1 - r) := by
  have h := hasSum_geometric_of_norm_lt_one (show ‖r‖ < 1 by simpa [abs_of_nonneg hr0])
  simpa [one_div] using sum_le_hasSum (Finset.range d) (fun h _ => pow_nonneg hr0 h) h

/-- Linear amplification overhead remains summable when the expected branching
factor divided by the square-root shrinkage is strictly below one. -/
theorem amplified_partial_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ) :
    (∑ h ∈ Finset.range d, ((h : ℝ) + 1) * r ^ h) ≤ 1 / (1 - r) ^ 2 := by
  have hnorm : ‖r‖ < 1 := by simpa [abs_of_nonneg hr0]
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add
    (hasSum_geometric_of_norm_lt_one hnorm)
  have he : r / (1 - r) ^ 2 + (1 - r)⁻¹ = 1 / (1 - r) ^ 2 := by
    field_simp
    <;> ring
  rw [he] at h
  have hb := sum_le_hasSum (Finset.range d) (fun k _ =>
    add_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hr0 k)) (pow_nonneg hr0 k)) h
  simpa [add_mul] using hb

/-- The harmonic expected branching bound for `b` children. -/
noncomputable def branchingHarmonic (b : ℕ) : ℝ :=
  ∑ t : Fin b, 1 / ((t : ℕ) + 1 : ℝ)

/-- The branching bound is exactly the usual rational harmonic number, cast to
real numbers. No floating-point estimate is used. -/
theorem branchingHarmonic_eq (b : ℕ) : branchingHarmonic b = (harmonic b : ℝ) := by
  rw [branchingHarmonic, Fin.sum_univ_eq_sum_range (fun t => 1 / ((t : ℝ) + 1))]
  simp [harmonic, Rat.cast_sum, Nat.cast_add, Nat.cast_one]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The paper's fixed branching factor has harmonic mean below `6.13`, hence
strictly below the square-root shrinkage factor `16`. -/
theorem branchingHarmonic_256_lt : branchingHarmonic 256 < 613 / 100 := by
  rw [branchingHarmonic_eq]
  norm_num [harmonic, Finset.sum_range_succ]

/-- The contraction needed by Chan's reduction at branching factor `256`. -/
theorem branchingHarmonic_256_contraction : branchingHarmonic 256 / 16 < 1 := by
  have h := branchingHarmonic_256_lt
  linarith

/-- Error allocated to each extrema or decision call at recursion depth `h`.
The factor `calls` accounts for the bounded number of subroutines per node. -/
noncomputable def depthError (K calls H : ℝ) (h : ℕ) : ℝ :=
  1 / (K * calls * (2 * H) ^ h)

/-- Expected node counts `H^h` cancel against the depth error budget to leave
a geometric `2^-h` contribution. -/
theorem depthError_charge {K calls H : ℝ} (hK : 0 < K) (hc : 0 < calls) (hH : 0 < H)
    (h : ℕ) : calls * H ^ h * depthError K calls H h = (1 / K) * (1 / 2 : ℝ) ^ h := by
  unfold depthError
  rw [mul_pow, div_pow]
  field_simp
  <;> ring

/-- First-error mass summed over all depths is at most `2/K`, independent of
the depth. This applies to ideal-visit charges, without a hypothesis on the
number of descendants after a subroutine error. -/
theorem first_error_budget_le {K calls H : ℝ} (hK : 0 < K) (hc : 0 < calls)
    (hH : 0 < H) (d : ℕ) :
    (∑ h ∈ Finset.range d, calls * H ^ h * depthError K calls H h) ≤ 2 / K := by
  simp_rw [depthError_charge hK hc hH]
  rw [← Finset.mul_sum]
  have hg := geometric_partial_sum_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) d
  calc
    _ ≤ (1 / K) * (1 / (1 - (1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = 2 / K := by ring

/-- A finite family of first-error events obeys the geometric depth budget.
Each event bound may already integrate over the random ideal visited nodes. -/
theorem first_error_mass_le {Ω : Type} [Fintype Ω] (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) {K calls H : ℝ} (hK : 0 < K) (hc : 0 < calls)
    (hH : 0 < H) (d : ℕ) (E : Fin d → Ω → Prop)
    (hE : ∀ h, eventMass p (E h) ≤ calls * H ^ (h : ℕ) * depthError K calls H h) :
    eventMass p (fun ω => ∃ h, E h ω) ≤ 2 / K := by
  calc
    _ ≤ ∑ h, eventMass p (E h) := eventMass_exists_le p hp E
    _ ≤ ∑ h : Fin d, calls * H ^ (h : ℕ) * depthError K calls H h :=
      Finset.sum_le_sum (fun h _ => hE h)
    _ ≤ 2 / K := by
      rw [Fin.sum_univ_eq_sum_range (fun h => calls * H ^ h * depthError K calls H h)]
      exact first_error_budget_le hK hc hH d

/-- A finite ideal execution with per-depth expected work bounded by the
amplified geometric charge has a depth-independent expected query bound. -/
theorem ideal_expected_cost_le {Ω : Type} [Fintype Ω] (p : Ω → ℝ)
    {r scale : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hs : 0 ≤ scale)
    (d : ℕ) (cost : Fin d → Ω → ℝ)
    (hcost : ∀ h, expectedCost p (cost h) ≤ scale * ((h : ℕ) + 1 : ℝ) * r ^ (h : ℕ)) :
    expectedCost p (fun ω => ∑ h, cost h ω) ≤ scale / (1 - r) ^ 2 := by
  unfold expectedCost
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ h : Fin d, scale * ((h : ℕ) + 1 : ℝ) * r ^ (h : ℕ) :=
      Finset.sum_le_sum (fun h _ => hcost h)
    _ = scale * ∑ h ∈ Finset.range d, ((h : ℝ) + 1) * r ^ h := by
      rw [Fin.sum_univ_eq_sum_range (fun h => scale * ((h : ℝ) + 1) * r ^ h),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      ring
    _ ≤ scale * (1 / (1 - r) ^ 2) :=
      mul_le_mul_of_nonneg_left (amplified_partial_sum_le hr0 hr1 d) hs
    _ = scale / (1 - r) ^ 2 := by ring

end MonoidProduct.Stock.Chan
