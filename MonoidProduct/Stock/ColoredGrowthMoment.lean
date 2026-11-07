import MonoidProduct.Stock.ColoredGrowth

/-! Root-span moments for stopped dyadic growth, including all-missed outcomes. -/
namespace MonoidProduct.ColoredInversion
open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.Infix.SuccessorWindowBounds
variable {n : ℕ} {V : Type} [LinearOrder V] [Fintype V]

/-- Expected root output span, charging the supplied physical fallback on failure. -/
noncomputable def growthMoment (L : ℕ)
    (P : Preparation (Fin n) (CRecord V) (Option (Fin (n+1)))) (x : CWord n V) : ℝ :=
  (∑ w, P.prob x (some w) * Real.sqrt (w.val : ℝ)) + P.prob x none * Real.sqrt L

/-- A window contributes exactly its successful mass times its root width. -/
theorem rightGrowthWindow_reward (p j : ℕ) (x : CWord n V) :
    (∑ w : Fin (n+1), (rightGrowthWindow p j).prob x (some w) * Real.sqrt (w.val : ℝ)) =
      (1 - (rightGrowthWindow p j).prob x none) * Real.sqrt (growthWidth n p j) := by
  classical
  have hs := (setIncompatibilityTest (interval n p (p+growthWidth n p j))).sum_prob x
  simp only [Fintype.sum_bool] at hs
  simp only [rightGrowthWindow_some, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true, growthLength, rightGrowthWindow_none]
  congr 1
  linarith

/-- The moment obeys the exact stopped first-success recurrence. -/
theorem growthMoment_orElse (L : ℕ)
    (P Q : Preparation (Fin n) (CRecord V) (Option (Fin (n+1)))) (x : CWord n V) :
    growthMoment L (P.orElse Q) x =
      (∑ w, P.prob x (some w) * Real.sqrt (w.val : ℝ)) + P.prob x none * growthMoment L Q x := by
  unfold growthMoment
  simp only [orElse_prob, Option.some_ne_none, ite_false, ite_true, zero_add,
    add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
  simp only [mul_add, Finset.mul_sum, mul_assoc]
  ring

/-- The root-width charge is nonnegative and bounded by its dyadic scale. -/
theorem growthWidth_root_le (p j : ℕ) : Real.sqrt (growthWidth n p j : ℝ) ≤ scale j := by
  apply Real.sqrt_le_sqrt
  exact_mod_cast (min_le_left (2^j) (n-p))

/-- Charging the last window also on failure is bounded by the expected sum of
root widths visited. This includes the terminal failure charge, not just successes. -/
theorem rightGrowthFrom_moment (p j d : ℕ) (x : CWord n V) :
    growthMoment (growthWidth n p (j+d)) (rightGrowthFrom p j (d+1)) x ≤
      stopped (fun t => Real.sqrt (growthWidth n p t))
        (fun t => (rightGrowthWindow p t).prob x none) j (d+1) := by
  induction d generalizing j with
  | zero =>
    simp only [Nat.add_zero, rightGrowthFrom, growthMoment_orElse, rightGrowthWindow_reward,
      stopped, mul_zero, add_zero]
    simp only [growthMoment, never_prob, Option.some_ne_none, ite_false, zero_mul,
      Finset.sum_const_zero, ite_true, one_mul, zero_add]
    ring_nf
    exact le_rfl
  | succ d ih =>
    rw [rightGrowthFrom, growthMoment_orElse, rightGrowthWindow_reward, stopped]
    have he : j+(d+1) = (j+1)+d := by omega
    rw [he]
    have hm := mul_le_mul_of_nonneg_left (ih (j+1)) ((rightGrowthWindow p j).prob_nonneg x none)
    have hn := mul_nonneg ((rightGrowthWindow p j).prob_nonneg x none)
      (Real.sqrt_nonneg (growthWidth n p j : ℝ))
    nlinarith

/-- The final inspected span is the returned bad width, or the entire suffix
when every test misses. Its expected square root is at most twenty root radii. -/
theorem rightGrowth_moment (p : ℕ) (hp : p < n) (x : CWord n V) :
    growthMoment (n-p) (rightGrowth p) x ≤ 20 * Real.sqrt (radiusAt x n p) := by
  have hw : growthWidth n p (0+Nat.clog 2 (n-p)) = n-p := by
    simp only [growthWidth, zero_add]
    exact min_eq_right (Nat.le_pow_clog (b := 2) (by omega) _)
  have hm := rightGrowthFrom_moment p 0 (Nat.clog 2 (n-p)) x
  rw [hw] at hm
  have hb := rightGrowth_stopped_bound p hp x
    (fun t => Real.sqrt (growthWidth n p t)) 1 (by norm_num)
    (fun t => Real.sqrt_nonneg _) (fun t => by simpa using growthWidth_root_le (n := n) p t)
  exact hm.trans (by simpa using hb)
end MonoidProduct.ColoredInversion
