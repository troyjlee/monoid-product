import MonoidProduct.Stock.RadiusSchedule
import MonoidProduct.Stock.StochasticWeights

set_option linter.style.header false

/-!
# One-sided stopping and upward radius moments

After the first incompatible prefix, every fresh certified test misses with
probability at most `1/8^6`. The finite recurrence below includes the physical
endpoint fallback, so its moment bounds include all unsuccessful runs.
-/
namespace MonoidProduct.ColoredInversion.RadiusMoments
open RadiusSchedule StochasticWeights

/-- A uniform upper envelope for the overshoot after entering the bad-prefix region. -/
noncomputable def envelope (v : ℝ) : ℝ := v + (1 + v / 40000) / 200000

/-- The overshoot envelope is an inductive super-solution for sixfold repeated tests. -/
theorem mean_step {v w b m : ℝ} (hv : 0 ≤ v)
    (hw : w ≤ v + 1 + v / 40000) (hb0 : 0 ≤ b) (hb : b ≤ 1 / 262144)
    (hm : m ≤ envelope w) : (1 - b) * v + b * m ≤ envelope v := by
  have hmajor : m - v ≤ (1 + v / 40000) * (1 + (1 + 1 / 40000) / 200000) := by
    unfold envelope at hm
    linarith
  have hc : 0 ≤ (1 + v / 40000) * (1 + (1 + 1 / 40000) / 200000 : ℝ) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hmajor hb0
  have h2 := mul_le_mul_of_nonneg_right hb hc
  unfold envelope
  nlinarith

/-- Mean output of the finite upward stopping procedure. -/
noncomputable def mean (N : ℕ) (fail : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => N
  | fuel + 1, v => if v < N then
      (1 - fail v) * v + fail v * mean N fail fuel (min N (next v))
    else N

/-- The deterministic next value meets the real-valued step envelope. -/
theorem next_upper (v : ℕ) : (next v : ℝ) ≤ v + 1 + (v : ℝ) / 40000 := by
  have h := Nat.div_mul_le_self v 40000
  have hm : max 1 (v / 40000) ≤ 1 + v / 40000 := by omega
  have hm' : ((max 1 (v / 40000) : ℕ) : ℝ) ≤ 1 + (v / 40000 : ℕ) := by exact_mod_cast hm
  have hd : (v / 40000 : ℕ) * (40000 : ℝ) ≤ v := by exact_mod_cast h
  simp only [next, Nat.cast_add]
  linarith

/-- Every finite capped tail has the uniform overshoot bound. The fuel premise
is discharged by starting with `N` and the schedule's strict advancement. -/
theorem mean_le_envelope (N : ℕ) (fail : ℕ → ℝ) (fuel v : ℕ)
    (hfuel : N ≤ v + fuel)
    (hfail0 : ∀ t, v ≤ t → 0 ≤ fail t)
    (hfail : ∀ t, v ≤ t → fail t ≤ 1 / 262144) :
    mean N fail fuel v ≤ envelope v := by
  induction fuel generalizing v with
  | zero =>
      simp only [mean, Nat.add_zero] at *
      have hn : (N : ℝ) ≤ v := by exact_mod_cast hfuel
      unfold envelope
      have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg v
      linarith
  | succ fuel ih =>
      by_cases hv : v < N
      · rw [mean, if_pos hv]
        have hn : v + 1 ≤ min N (next v) := by have := lt_next v; omega
        have hi := ih (min N (next v)) (by omega)
          (fun t ht => hfail0 t (by omega)) (fun t ht => hfail t (by omega))
        apply mean_step (Nat.cast_nonneg v) _ (hfail0 v le_rfl) (hfail v le_rfl) hi
        have hmin : ((min N (next v) : ℕ) : ℝ) ≤ next v := by exact_mod_cast min_le_right N (next v)
        exact hmin.trans (next_upper v)
      · rw [mean, if_neg hv]
        have hn : (N : ℝ) ≤ v := by exact_mod_cast (Nat.le_of_not_gt hv)
        unfold envelope
        have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
        linarith

/-- The first useful parameter and all subsequent misses together fit the
manuscript's `1+10^-4` multiplicative first-moment allowance. -/
theorem envelope_first_useful {r v : ℝ} (hr : 1 ≤ r)
    (hv : v ≤ (1 + 1 / 40000 : ℝ) * r) :
    envelope v ≤ (1 + epsilon) * r := by
  norm_num only [epsilon]
  unfold envelope
  linarith

/-- Before the first bad prefix every test is certainly negative; afterward
its miss probability is small. The complete finite estimator therefore has
the advertised multiplicative first moment, not just a tail bound. -/
theorem mean_le_radius (N r : ℕ) (fail : ℕ → ℝ) (fuel v : ℕ)
    (hr : 1 ≤ r) (hrN : r ≤ N) (hvr : v ≤ r) (hfuel : N ≤ v + fuel)
    (hbelow : ∀ t, t < r → fail t = 1)
    (hfail0 : ∀ t, r ≤ t → 0 ≤ fail t)
    (hfail : ∀ t, r ≤ t → fail t ≤ 1 / 262144) :
    mean N fail fuel v ≤ (1 + epsilon) * r := by
  induction fuel generalizing v with
  | zero =>
      simp only [mean]
      have he : N = r := by omega
      rw [he]
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      norm_num only [epsilon]
      nlinarith
  | succ fuel ih =>
      by_cases hlt : v < r
      · have hvN : v < N := by omega
        rw [mean, if_pos hvN, hbelow v hlt]
        simp only [sub_self, zero_mul, one_mul, zero_add]
        have hn : v + 1 ≤ min N (next v) := by have := lt_next v; omega
        by_cases hnext : min N (next v) ≤ r
        · exact ih _ hnext (by omega)
        · have hrnext : r ≤ min N (next v) := by omega
          have hm := mean_le_envelope N fail fuel (min N (next v)) (by omega)
            (fun t ht => hfail0 t (hrnext.trans ht))
            (fun t ht => hfail t (hrnext.trans ht))
          apply hm.trans (envelope_first_useful (by exact_mod_cast hr) ?_)
          have hstep := first_useful_le hlt (show r ≤ next v by omega)
          exact (show ((min N (next v) : ℕ) : ℝ) ≤ next v by exact_mod_cast min_le_right N (next v)).trans hstep
      · have he : v = r := by omega
        subst v
        exact (mean_le_envelope N fail (fuel + 1) r hfuel hfail0 hfail).trans
          (envelope_first_useful (by exact_mod_cast hr) (by have := Nat.cast_nonneg r (α := ℝ); nlinarith))

/-- A first-moment upper bound implies the required square-root moment bound.
This is finite weighted Cauchy--Schwarz, so no measure-theoretic assumption is hidden. -/
theorem sqrt_moment {Ω : Type*} [Fintype Ω] (w R : Ω → ℝ) {r a : ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hws : ∑ ω, w ω = 1)
    (hR : ∀ ω, 0 ≤ R ω) (hr : 0 ≤ r) (ha : 1 ≤ a)
    (hmean : expect w R ≤ a * r) :
    expect w (fun ω => Real.sqrt (R ω)) ≤ a * Real.sqrt r := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ω => Real.sqrt (w ω)) (fun ω => Real.sqrt (w ω) * Real.sqrt (R ω))
  have hfirst : (∑ ω, (Real.sqrt (w ω)) ^ 2) = 1 := by simp_rw [Real.sq_sqrt (hw _)]; exact hws
  have hsecond : (∑ ω, (Real.sqrt (w ω) * Real.sqrt (R ω)) ^ 2) = expect w R := by
    simp only [mul_pow, Real.sq_sqrt (hw _), Real.sq_sqrt (hR _), expect]
  have hcross : (∑ ω, Real.sqrt (w ω) * (Real.sqrt (w ω) * Real.sqrt (R ω))) =
      expect w (fun ω => Real.sqrt (R ω)) := by
    unfold expect
    apply Finset.sum_congr rfl
    intro ω _
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hw ω)]
  rw [hfirst, hsecond, hcross, one_mul] at hcs
  have hn : 0 ≤ expect w (fun ω => Real.sqrt (R ω)) :=
    Finset.sum_nonneg (fun ω _ => mul_nonneg (hw ω) (Real.sqrt_nonneg _))
  have hs := Real.sq_sqrt hr
  have hp := mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg (by linarith : 0 ≤ a) hr)
  have ht : 0 ≤ a * Real.sqrt r := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ hn ht).mp
  rw [mul_pow, hs]
  nlinarith only [hcs, hmean, hp]

end MonoidProduct.ColoredInversion.RadiusMoments
