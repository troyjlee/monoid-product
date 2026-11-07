import MonoidProduct.Dyck.M2.EligibleFinderCost
import MonoidProduct.Dyck.M2.StratifiedAverageRoots

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Unconditional fresh-mask query and verifier-span bound for the concrete finder -/
namespace MonoidProduct.M2
open MonoidProduct.Infix.CappedQueryStopped

/-- Averaging actual finder work occurs before any successful-mask or isolation conditioning. -/
theorem stratifiedEligibleFinder_work_average {k b : ℕ} (hb : 0 < b)
    (W : ℕ) (hW : 1 ≤ W) (hkW : k ≤ W) (t : ℕ) (x : M2Word (k * b)) :
    stratifiedAverage (fun σ : StratifiedMask k b =>
      finderWork (stratifiedEligibleFinder hb σ W t) x) ≤
      finderWorkConstant * ((t : ℝ) + 32) * finderRoot (k * b : ℕ) ((W : ℝ) + k) := by
  have hp (σ : StratifiedMask k b) := eligibleFinder_work_bound b W hW (k * b)
    (stratifiedPhysicalMask σ) (stratifiedPhysicalMask_density hb σ)
    (stratifiedPhysicalMask_sparsity hb σ) (stratifiedPhysicalMask_linearCount hb σ)
    (by simpa only [stratifiedPhysicalMask_size] using hkW) t x
  have h := stratifiedAverage_mono hp
  have he := stratifiedAverage_fourthRoot_volume hb x (k * b : ℕ) W
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  change stratifiedAverage (fun σ : StratifiedMask k b =>
    finderRoot (k * b : ℕ) ((W : ℝ) + localVolume x (hostWindow (k * b))
      (stratifiedPhysicalMask σ))) ≤ finderRoot (k * b : ℕ) ((W : ℝ) + k) at he
  rw [stratifiedAverage_mul] at h
  have hm := mul_le_mul_of_nonneg_left he
    (show 0 ≤ finderWorkConstant * ((t : ℝ) + 32) by
      exact mul_nonneg finderWorkConstant_nonneg (by positivity))
  exact h.trans hm

/-- A square root raised to the fourth power is the square of its nonnegative argument. -/
theorem sqrt_fourth {v : ℝ} (hv : 0 ≤ v) : Real.sqrt v ^ 4 = v ^ 2 := by
  rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt hv]

/-- A nonnegative double square root raised to the fourth power recovers its argument. -/
theorem doubleSqrt_fourth {v : ℝ} (hv : 0 ≤ v) : Real.sqrt (Real.sqrt v) ^ 4 = v := by
  rw [sqrt_fourth (Real.sqrt_nonneg _), Real.sq_sqrt hv]

/-- The averaged fourth-root product is exactly the intended block-saving scale. -/
theorem finderRoot_stratified_factor (k b C : ℕ) (hb : 0 < b) :
    finderRoot (k * b : ℕ) (((C * k : ℕ) : ℝ) + k) =
      Real.sqrt (Real.sqrt ((C : ℝ) + 1)) * Real.sqrt (k * b : ℕ) /
        Real.sqrt (Real.sqrt (b : ℝ)) := by
  let a := finderRoot (k * b : ℕ) (((C * k : ℕ) : ℝ) + k)
  let z := Real.sqrt (Real.sqrt ((C : ℝ) + 1)) * Real.sqrt (k * b : ℕ) /
    Real.sqrt (Real.sqrt (b : ℝ))
  have ha : 0 ≤ a := finderRoot_nonneg _ _
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have he : a ^ 4 = z ^ 4 := by
    dsimp [a, z]
    rw [finderRoot_fourth (Nat.cast_nonneg _) (by positivity), div_pow, mul_pow,
      doubleSqrt_fourth (by positivity), sqrt_fourth (Nat.cast_nonneg _),
      doubleSqrt_fourth (Nat.cast_nonneg _)]
    push_cast
    field_simp
  exact le_antisymm
    ((pow_le_pow_iff_left₀ ha hz (by decide : 4 ≠ 0)).mp he.le)
    ((pow_le_pow_iff_left₀ hz ha (by decide : 4 ≠ 0)).mp he.ge)

/-- A universal fresh-mask coefficient, depending only on fixed amplification and public volume multiplier. -/
noncomputable def finderAverageConstant (C t : ℕ) : ℝ :=
  finderWorkConstant * ((t : ℝ) + 32) * Real.sqrt (Real.sqrt ((C : ℝ) + 1))

/-- The actual shrinking finder has the required unconditional averaged cost, including
all erroneous output-pair verifier spans: `O(√(kb)/b^(1/4))`. -/
theorem stratifiedEligibleFinder_work_sqrt_div {k b : ℕ} (hk : 0 < k) (hb : 0 < b)
    (C : ℕ) (hC : 1 ≤ C) (t : ℕ) (x : M2Word (k * b)) :
    stratifiedAverage (fun σ : StratifiedMask k b =>
      finderWork (stratifiedEligibleFinder hb σ (C * k) t) x) ≤
      finderAverageConstant C t * Real.sqrt (k * b : ℕ) / Real.sqrt (Real.sqrt (b : ℝ)) := by
  have hkW : k ≤ C * k := by nlinarith
  have hW : 1 ≤ C * k := by nlinarith
  have h := stratifiedEligibleFinder_work_average hb (C * k) hW hkW t x
  rw [finderRoot_stratified_factor k b C hb] at h
  apply h.trans_eq
  unfold finderAverageConstant
  ring

/-- Both expected physical queries and all returned-pair span charges individually obey
the proved averaged work bound. -/
theorem stratifiedEligibleFinder_query_average {k b : ℕ} (hk : 0 < k) (hb : 0 < b)
    (C : ℕ) (hC : 1 ≤ C) (t : ℕ) (x : M2Word (k * b)) :
    stratifiedAverage (fun σ : StratifiedMask k b =>
      (stratifiedEligibleFinder hb σ (C * k) t).cost x) ≤
      finderAverageConstant C t * Real.sqrt (k * b : ℕ) / Real.sqrt (Real.sqrt (b : ℝ)) := by
  apply (stratifiedAverage_mono (fun σ => show
    (stratifiedEligibleFinder hb σ (C * k) t).cost x ≤
      finderWork (stratifiedEligibleFinder hb σ (C * k) t) x from by
      unfold finderWork
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ =>
        mul_nonneg ((stratifiedEligibleFinder hb σ (C * k) t).prob_nonneg x p)
          (eligiblePairScale_nonneg p)))).trans
  exact stratifiedEligibleFinder_work_sqrt_div hk hb C hC t x

end MonoidProduct.M2
