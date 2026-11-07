import MonoidProduct.Stock.ColoredRepeatedTest
import MonoidProduct.Stock.ColoredPreparationTools
import MonoidProduct.Stock.ColoredGeometry
import MonoidProduct.Stock.RadiusMoments
import MonoidProduct.Infix.ConcreteSeparatorCost

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Concrete certified upward radius preparation

Every test is a sixfold repeated authentic extrema test on a physical prefix.
The finite adaptive procedure returns an upper estimate on every branch,
including erroneous branches, and has the stated multiplicative moments.
-/

namespace MonoidProduct.ColoredInversion.RadiusPreparation
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.Infix.ConcreteSeparator
open StochasticWeights RadiusSchedule
open scoped BigOperators

variable {V : Type} [Fintype V] [LinearOrder V] {n : ℕ}

/-- Logical-to-physical map for a tested prefix of length `v+1`. -/
def prefixIndex (p : Fin n) (v : ℕ) (hv : v < n - p.val) (i : Fin (v + 1)) : Fin n :=
  ⟨p.val + i.val, by have := p.isLt; have := i.isLt; omega⟩

/-- The physical certified incompatibility test at one scheduled parameter.
Beyond the endpoint it is unused and returns FALSE without querying. -/
noncomputable def prefixTest (p : Fin n) (v : ℕ) : Preparation (Fin n) (CRecord V) Bool :=
  if hv : v < n - p.val then
    (repeatIncompatibilityTest (I := Fin (v + 1)) (V := V) 6).pullback (prefixIndex p v hv)
  else pure false

/-- Every returned incompatibility certificate places the true radius at or
before the tested parameter. This is an all-error-path statement. -/
theorem prefixTest_sound (p : Fin n) (v : ℕ) (x : CWord n V)
    (h : 0 < (prefixTest p v).prob x true) : radiusAt x n p.val ≤ v := by
  by_cases hv : v < n - p.val
  · rw [prefixTest, dif_pos hv, pullback_prob] at h
    by_contra hr
    have hc := (compatible_prefix_iff x (r := n) (p := p.val) (d := v + 1) (by omega)).mpr
      (show v + 1 ≤ radiusAt x n p.val by omega)
    have hn : ¬ IncompatibleRecords (x ∘ prefixIndex p v hv) := by
      rintro ⟨i, j, a, b, hi, hj, hab⟩
      have hb := hc (prefixIndex p v hv i) (by simp [prefixIndex, mem_interval]; have := i.isLt; omega)
        (prefixIndex p v hv j) (by simp [prefixIndex, mem_interval]; have := j.isLt; omega) a b hi hj
      exact (not_lt_of_ge hb) hab
    rw [repeatIncompatibilityTest_oneSided 6 _ hn] at h
    linarith
  · simp [prefixTest, hv, pure_prob] at h

/-- Every prefix longer than the true radius is incompatible. -/
theorem prefix_incompatible (p : Fin n) (v : ℕ) (hv : v < n - p.val) (x : CWord n V)
    (hr : radiusAt x n p.val ≤ v) : IncompatibleRecords (x ∘ prefixIndex p v hv) := by
  classical
  have hn : ¬ Compatible x (interval n p.val (p.val + (v + 1))) := by
    intro hc
    have hh := (compatible_prefix_iff x (r := n) (p := p.val) (d := v + 1) (by omega)).mp hc
    omega
  unfold Compatible at hn
  push_neg at hn
  obtain ⟨i, hi, j, hj, a, b, ha, hb, hab⟩ := hn
  simp only [mem_interval] at hi hj
  let i' : Fin (v + 1) := ⟨i.val - p.val, by omega⟩
  let j' : Fin (v + 1) := ⟨j.val - p.val, by omega⟩
  have hei : prefixIndex p v hv i' = i := by apply Fin.ext; dsimp [prefixIndex, i']; omega
  have hej : prefixIndex p v hv j' = j := by apply Fin.ext; dsimp [prefixIndex, j']; omega
  exact ⟨i', j', a, b, by simpa [Function.comp_def, hei], by simpa [Function.comp_def, hej], hab⟩

/-- A scheduled incompatible prefix is missed with probability at most `8^-6`. -/
theorem prefixTest_miss (p : Fin n) (v : ℕ) (hv : v < n - p.val) (x : CWord n V)
    (hr : radiusAt x n p.val ≤ v) : (prefixTest p v).prob x false ≤ 1 / 262144 := by
  rw [prefixTest, dif_pos hv, pullback_prob]
  exact (repeatIncompatibilityTest_miss 6 _ (prefix_incompatible p v hv x hr)).trans (by norm_num)

/-- A parameter below the true radius has failure probability exactly one. -/
theorem prefixTest_below (p : Fin n) (v : ℕ) (x : CWord n V)
    (hr : v < radiusAt x n p.val) : (prefixTest p v).prob x false = 1 := by
  have hz : (prefixTest p v).prob x true = 0 := by
    by_contra hne
    have hp := lt_of_le_of_ne ((prefixTest p v).prob_nonneg x true) (Ne.symm hne)
    have h := prefixTest_sound p v x hp
    omega
  have hsum := (prefixTest p v).sum_prob x
  simpa [Fintype.sum_bool, hz] using hsum

/-- The physical endpoint fallback, represented in a fixed finite output type. -/
def endpoint (p : Fin n) : Fin (n + 1) := ⟨n - p.val, by omega⟩

/-- The finite upward stopping preparation, with an explicit control-fuel cap. -/
noncomputable def run (p : Fin n) : ℕ → ℕ → Preparation (Fin n) (CRecord V) (Fin (n + 1))
  | 0, _ => pure (endpoint p)
  | fuel + 1, v => if hv : v < n - p.val then
      (prefixTest p v).bind fun b => if b then pure ⟨v, by omega⟩
        else run p fuel (min (n - p.val) (next v))
    else pure (endpoint p)

/-- Every positive-probability output is an upward estimate inside the physical
endpoint; this includes fuel exhaustion and every incorrect summary. -/
theorem run_support (p : Fin n) (fuel v : ℕ) (x : CWord n V) (o : Fin (n + 1))
    (ho : 0 < (run p fuel v).prob x o) : radiusAt x n p.val ≤ o.val ∧ o.val ≤ n - p.val := by
  induction fuel generalizing v with
  | zero =>
      have he := pure_support (endpoint p) o x ho
      subst o
      exact ⟨radiusAt_le x n p.val, le_rfl⟩
  | succ fuel ih =>
      by_cases hv : v < n - p.val
      · rw [run, dif_pos hv] at ho
        obtain ⟨b, hb, hbo⟩ := bind_support _ _ x o ho
        cases b
        · exact ih _ (by simpa using hbo)
        · simp only [Bool.true_eq, ite_true] at hbo
          have he := pure_support ⟨v, by omega⟩ o x hbo
          have hev := congrArg Fin.val he
          change v = o.val at hev
          exact ⟨by rw [← hev]; exact prefixTest_sound p v x hb, by omega⟩
      · rw [run, dif_neg hv] at ho
        have he := pure_support (endpoint p) o x ho
        subst o
        exact ⟨radiusAt_le x n p.val, le_rfl⟩

/-- Unused endpoint tests are assigned zero failure in the scalar recurrence. -/
noncomputable def failure (p : Fin n) (x : CWord n V) (v : ℕ) : ℝ :=
  if v < n - p.val then (prefixTest p v).prob x false else 0

/-- The actual finite preparation has exactly the scalar stopping mean. -/
theorem run_mean (p : Fin n) (fuel v : ℕ) (x : CWord n V) :
    (∑ o, (run p fuel v).prob x o * (o.val : ℝ)) =
      RadiusMoments.mean (n - p.val) (failure p x) fuel v := by
  induction fuel generalizing v with
  | zero => simp [run, pure_prob, RadiusMoments.mean, endpoint]
  | succ fuel ih =>
      by_cases hv : v < n - p.val
      · rw [run, dif_pos hv, bind_expectation, RadiusMoments.mean, if_pos hv]
        simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
        rw [ih]
        have hp := (prefixTest p v).sum_prob x
        simp only [Fintype.sum_bool] at hp
        simp only [pure_prob, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, if_true, failure, if_pos hv]
        nlinarith
      · simp [run, hv, pure_prob, RadiusMoments.mean, endpoint]

/-- Concrete upward estimator from a start position. It has finite fuel `n`;
the schedule reaches the endpoint before this bound even if every test misses. -/
noncomputable def estimate (p : Fin n) : Preparation (Fin n) (CRecord V) (Fin (n + 1)) :=
  run p n 1

/-- The concrete estimator's first moment is at most `(1+epsilon)` times the
true maximal compatible-prefix length. -/
theorem estimate_mean (p : Fin n) (x : CWord n V) :
    (∑ o, (estimate p).prob x o * (o.val : ℝ)) ≤ (1 + epsilon) * radiusAt x n p.val := by
  rw [estimate, run_mean]
  apply RadiusMoments.mean_le_radius
  · exact radiusAt_pos x p.isLt
  · exact radiusAt_le x n p.val
  · exact radiusAt_pos x p.isLt
  · omega
  · intro t ht
    have hr := radiusAt_le x n p.val
    simp only [failure, if_pos (show t < n - p.val by omega)]
    exact prefixTest_below p t x ht
  · intro t _
    unfold failure
    split_ifs
    · exact (prefixTest p t).prob_nonneg x false
    · exact le_rfl
  · intro t ht
    unfold failure
    split_ifs with hv
    · exact prefixTest_miss p t hv x ht
    · norm_num

/-- The estimator never underestimates the radius, including on error branches. -/
theorem estimate_support (p : Fin n) (x : CWord n V) (o : Fin (n + 1))
    (ho : 0 < (estimate p).prob x o) :
    radiusAt x n p.val ≤ o.val ∧ o.val ≤ n - p.val :=
  run_support p n 1 x o ho

/-- The concrete estimator's square-root moment has the same multiplicative allowance. -/
theorem estimate_sqrt_mean (p : Fin n) (x : CWord n V) :
    (∑ o, (estimate p).prob x o * Real.sqrt (o.val : ℝ)) ≤
      (1 + epsilon) * Real.sqrt (radiusAt x n p.val : ℝ) := by
  exact RadiusMoments.sqrt_moment ((estimate p).prob x) (fun o => (o.val : ℝ))
    ((estimate p).prob_nonneg x) ((estimate p).sum_prob x)
    (fun o => Nat.cast_nonneg o.val) (Nat.cast_nonneg _) (by norm_num [epsilon]) (estimate_mean p x)

/-- The square-root expectation is also bounded below by the true radius. -/
theorem sqrt_radius_le_estimate_mean (p : Fin n) (x : CWord n V) :
    Real.sqrt (radiusAt x n p.val : ℝ) ≤
      ∑ o, (estimate p).prob x o * Real.sqrt (o.val : ℝ) := by
  calc
    _ = ∑ o, (estimate p).prob x o * Real.sqrt (radiusAt x n p.val : ℝ) := by
      rw [← Finset.sum_mul, (estimate p).sum_prob x, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro o _
      by_cases ho : (estimate p).prob x o = 0
      · simp [ho]
      · have hp := lt_of_le_of_ne ((estimate p).prob_nonneg x o) (Ne.symm ho)
        exact mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by exact_mod_cast (estimate_support p x o hp).1)) hp.le

end MonoidProduct.ColoredInversion.RadiusPreparation
