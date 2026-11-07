import MonoidProduct.Stock.RadiusPreparation

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Physical query cost of the upward radius estimator

The query cost is expected active full-record queries in the concrete retained-
history preparation. Separate bounds hold at the physical endpoint and at the
input's first incompatible scale. No oracle-cost assumption is introduced.
-/
namespace MonoidProduct.ColoredInversion.RadiusPreparation
open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open RadiusSchedule

variable {V : Type} [Fintype V] [LinearOrder V] {n : ℕ}

/-- Fixed cap coefficient for a sixfold certified test on a `v+1` prefix. -/
noncomputable def queryConstant : ℝ := 24 * (49 * uniformExtractionConstant + 1)

/-- The test coefficient is positive and independent of alphabet and precision. -/
theorem queryConstant_pos : 0 < queryConstant := by norm_num [queryConstant, uniformExtractionConstant]

/-- Every physical prefix test costs at most a fixed multiple of `sqrt(v)`. -/
theorem prefixTest_cost (p : Fin n) (v : ℕ) (hv1 : 1 ≤ v) (x : CWord n V) :
    (prefixTest p v).cost x ≤ queryConstant * Real.sqrt (v : ℝ) := by
  by_cases hv : v < n - p.val
  · rw [prefixTest, dif_pos hv, pullback_cost]
    have h := repeatIncompatibilityTest_cost 6 (x ∘ prefixIndex p v hv)
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h
    have hs : Real.sqrt ((v + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (v : ℝ) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg v)]
      have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv1
      push_cast
      nlinarith
    have hc := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 12 * (49 * uniformExtractionConstant + 1) by norm_num [uniformExtractionConstant])
    unfold queryConstant
    nlinarith
  · simp only [prefixTest, dif_neg hv, Preparation.pure]
    have := queryConstant_pos
    positivity

/-- At or beyond the physical endpoint the finite procedure makes no queries. -/
theorem run_endpoint_cost (p : Fin n) (fuel v : ℕ) (hv : n - p.val ≤ v) (x : CWord n V) :
    (run p fuel v).cost x = 0 := by
  cases fuel <;> simp [run, Nat.not_lt.mpr hv, Preparation.pure]

/-- Exact expected-cost recurrence for one scheduled physical test. -/
theorem run_cost_step (p : Fin n) (fuel v : ℕ) (hv : v < n - p.val) (x : CWord n V) :
    (run p (fuel + 1) v).cost x = (prefixTest p v).cost x +
      (prefixTest p v).prob x false * (run p fuel (min (n - p.val) (next v))).cost x := by
  rw [run, dif_pos hv, bind_cost]
  simp [Fintype.sum_bool, Preparation.pure]

/-- The entire bad-prefix tail has expected cost at most twice its first test scale. -/
theorem run_tail_cost (p : Fin n) (fuel v : ℕ) (hv1 : 1 ≤ v) (x : CWord n V)
    (hr : radiusAt x n p.val ≤ v) :
    (run p fuel v).cost x ≤ 2 * queryConstant * Real.sqrt (v : ℝ) := by
  induction fuel generalizing v with
  | zero =>
      simp only [run, Preparation.pure]
      exact mul_nonneg (mul_nonneg (by norm_num) queryConstant_pos.le) (Real.sqrt_nonneg _)
  | succ fuel ih =>
      by_cases hv : v < n - p.val
      · rw [run_cost_step p fuel v hv]
        have hn : v ≤ min (n - p.val) (next v) := by have := lt_next v; omega
        have hi := ih _ (hv1.trans hn) (hr.trans hn)
        have hprob := prefixTest_miss p v hv x hr
        have htail0 := (run p fuel (min (n - p.val) (next v))).cost_nonneg x
        have hm := mul_le_mul hprob hi htail0 (by norm_num : (0 : ℝ) ≤ 1 / 262144)
        have hsize : ((min (n - p.val) (next v) : ℕ) : ℝ) ≤ 2 * v := by
          exact_mod_cast (min_le_right (n - p.val) (next v)).trans (next_le_double hv1)
        have hs : Real.sqrt ((min (n - p.val) (next v) : ℕ) : ℝ) ≤ 2 * Real.sqrt (v : ℝ) := by
          apply Real.sqrt_le_iff.mpr
          refine ⟨by positivity, ?_⟩
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg v)]
          nlinarith [Nat.cast_nonneg v (α := ℝ)]
        have hc := mul_le_mul_of_nonneg_left hs (show 0 ≤ queryConstant from queryConstant_pos.le)
        have ht := prefixTest_cost p v hv1 x
        have hnq := mul_nonneg queryConstant_pos.le (Real.sqrt_nonneg (v : ℝ))
        nlinarith
      · rw [run_endpoint_cost p _ v (by omega)]
        exact mul_nonneg (mul_nonneg (by norm_num) queryConstant_pos.le) (Real.sqrt_nonneg _)

/-- Deterministic-scale cap accounting. The proof replaces every continuation
probability by one, so it applies equally on all erroneous paths. -/
theorem run_cost_cap (p : Fin n) (fuel v : ℕ) (hv1 : 1 ≤ v) (hvN : v ≤ n - p.val)
    (x : CWord n V) :
    (run p fuel v).cost x ≤ queryConstant *
      (240001 * Real.sqrt (n - p.val : ℕ) - 240000 * Real.sqrt (v : ℝ)) := by
  have hs : Real.sqrt (v : ℝ) ≤ Real.sqrt (n - p.val : ℕ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hvN)
  have hnon : 0 ≤ queryConstant *
      (240001 * Real.sqrt (n - p.val : ℕ) - 240000 * Real.sqrt (v : ℝ)) := by
    apply mul_nonneg queryConstant_pos.le
    linarith [Real.sqrt_nonneg (n - p.val : ℕ)]
  induction fuel generalizing v with
  | zero => exact hnon
  | succ fuel ih =>
      by_cases hv : v < n - p.val
      · rw [run_cost_step p fuel v hv]
        have ht := prefixTest_cost p v hv1 x
        by_cases hn : next v ≤ n - p.val
        · rw [min_eq_right hn]
          have hsn : Real.sqrt (next v : ℝ) ≤ Real.sqrt (n - p.val : ℕ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast hn)
          have hnn : 0 ≤ queryConstant *
              (240001 * Real.sqrt (n - p.val : ℕ) - 240000 * Real.sqrt (next v : ℝ)) := by
            apply mul_nonneg queryConstant_pos.le
            linarith [Real.sqrt_nonneg (n - p.val : ℕ)]
          have hi := ih _ (hv1.trans (lt_next v).le) hn hsn hnn
          have hp := mul_le_mul_of_nonneg_right ((prefixTest p v).prob_le_one x false)
            ((run p fuel (next v)).cost_nonneg x)
          have hstep := mul_le_mul_of_nonneg_left (sqrt_step_budget hv1) queryConstant_pos.le
          nlinarith
        · rw [min_eq_left (by omega), run_endpoint_cost p fuel _ le_rfl, mul_zero, add_zero]
          have h := mul_le_mul_of_nonneg_left hs queryConstant_pos.le
          nlinarith
      · rw [run_endpoint_cost p _ v (by omega)]
        exact hnon

/-- Before reaching the bad-prefix scale, deterministic geometric growth pays
all test costs; afterward the actual miss probabilities give the tail bound. -/
theorem run_cost_before (p : Fin n) (fuel v : ℕ) (hv1 : 1 ≤ v) (x : CWord n V)
    (hvr : v ≤ radiusAt x n p.val) :
    (run p fuel v).cost x ≤ queryConstant *
      (480004 * Real.sqrt (radiusAt x n p.val : ℝ) - 240000 * Real.sqrt (v : ℝ)) := by
  have hs : Real.sqrt (v : ℝ) ≤ Real.sqrt (radiusAt x n p.val : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hvr)
  have hroot := Real.sqrt_nonneg (radiusAt x n p.val : ℝ)
  have hnon : 0 ≤ queryConstant *
      (480004 * Real.sqrt (radiusAt x n p.val : ℝ) - 240000 * Real.sqrt (v : ℝ)) := by
    apply mul_nonneg queryConstant_pos.le
    linarith
  induction fuel generalizing v with
  | zero => exact hnon
  | succ fuel ih =>
      by_cases hv : v < n - p.val
      · rw [run_cost_step p fuel v hv]
        have ht := prefixTest_cost p v hv1 x
        have hn : v ≤ min (n - p.val) (next v) := by have := lt_next v; omega
        have hp := mul_le_mul_of_nonneg_right ((prefixTest p v).prob_le_one x false)
          ((run p fuel (min (n - p.val) (next v))).cost_nonneg x)
        by_cases hnext : next v ≤ radiusAt x n p.val
        · have hsize := radiusAt_le x n p.val
          rw [min_eq_right (hnext.trans hsize)] at hp ⊢
          have hsn : Real.sqrt (next v : ℝ) ≤ Real.sqrt (radiusAt x n p.val : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast hnext)
          have hnn : 0 ≤ queryConstant *
              (480004 * Real.sqrt (radiusAt x n p.val : ℝ) - 240000 * Real.sqrt (next v : ℝ)) := by
            apply mul_nonneg queryConstant_pos.le
            linarith
          have hi := ih _ (hv1.trans (lt_next v).le) hnext hsn hnn
          have hstep := mul_le_mul_of_nonneg_left (sqrt_step_budget hv1) queryConstant_pos.le
          nlinarith
        · have hr : radiusAt x n p.val ≤ min (n - p.val) (next v) := by
            have := radiusAt_le x n p.val; omega
          have hi := run_tail_cost p fuel _ (hv1.trans hn) x hr
          have hsize : ((min (n - p.val) (next v) : ℕ) : ℝ) ≤ 2 * radiusAt x n p.val := by
            exact_mod_cast (min_le_right (n - p.val) (next v)).trans
              ((next_le_double hv1).trans (Nat.mul_le_mul_left 2 hvr))
          have hs2 : Real.sqrt ((min (n - p.val) (next v) : ℕ) : ℝ) ≤
              2 * Real.sqrt (radiusAt x n p.val : ℝ) := by
            apply Real.sqrt_le_iff.mpr
            refine ⟨by positivity, ?_⟩
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
            nlinarith [Nat.cast_nonneg (radiusAt x n p.val) (α := ℝ)]
          have hscaled := mul_le_mul_of_nonneg_left hs2 queryConstant_pos.le
          have hs' := mul_le_mul_of_nonneg_left hs queryConstant_pos.le
          have hpos := mul_nonneg queryConstant_pos.le hroot
          nlinarith
      · rw [run_endpoint_cost p _ v (by omega)]
        exact hnon

/-- The concrete estimator has inputwise expected query cost `O(sqrt(r))`. -/
theorem estimate_cost (p : Fin n) (x : CWord n V) :
    (estimate p).cost x ≤ (480004 * queryConstant) * Real.sqrt (radiusAt x n p.val : ℝ) := by
  have h := run_cost_before p n 1 le_rfl x (radiusAt_pos x p.isLt)
  change (estimate p).cost x ≤ _ at h
  have hc := queryConstant_pos.le
  simp only [Nat.cast_one, Real.sqrt_one] at h
  nlinarith

/-- The same concrete preparation obeys a uniform physical-endpoint cap. -/
theorem estimate_cap (p : Fin n) (x : CWord n V) :
    (estimate p).cost x ≤ (240001 * queryConstant) * Real.sqrt (n - p.val : ℕ) := by
  have h := run_cost_cap p n 1 le_rfl (by have := p.isLt; omega) x
  change (estimate p).cost x ≤ _ at h
  have hc := queryConstant_pos.le
  simp only [Nat.cast_one, Real.sqrt_one] at h
  nlinarith

end MonoidProduct.ColoredInversion.RadiusPreparation
