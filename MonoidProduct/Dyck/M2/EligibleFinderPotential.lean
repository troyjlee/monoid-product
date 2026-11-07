import MonoidProduct.Dyck.M2.EligibleFinderWork

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Fourth-root work potential for all branches of the shrinking finder -/
namespace MonoidProduct.M2

/-- Fourth root of the product of physical length and the public-plus-actual volume budget. -/
noncomputable def finderRoot (n v : ℝ) : ℝ := Real.sqrt (Real.sqrt (n * v))

/-- The work potential is nonnegative. -/
theorem finderRoot_nonneg (n v : ℝ) : 0 ≤ finderRoot n v := Real.sqrt_nonneg _

/-- Its fourth power is exactly the nonnegative product. -/
theorem finderRoot_fourth {n v : ℝ} (hn : 0 ≤ n) (hv : 0 ≤ v) :
    finderRoot n v ^ 4 = n * v := by
  rw [show 4 = 2 * 2 by decide, pow_mul]
  simp only [finderRoot, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg hn hv)]

/-- The potential is monotone in both nonnegative physical parameters. -/
theorem finderRoot_mono {n m v w : ℝ} (hn : 0 ≤ n) (hv : 0 ≤ v)
    (hnm : n ≤ m) (hvw : v ≤ w) : finderRoot n v ≤ finderRoot m w := by
  unfold finderRoot
  exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (mul_le_mul hnm hvw hv (hn.trans hnm)))

/-- A product bound by sixteen times the target gives a factor-two root bound. -/
theorem finderRoot_two {a b n v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : 0 ≤ n) (hv : 0 ≤ v) (hprod : a * b ≤ 16 * (n * v)) :
    finderRoot a b ≤ 2 * finderRoot n v := by
  apply (pow_le_pow_iff_left₀ (finderRoot_nonneg _ _)
    (mul_nonneg (by norm_num) (finderRoot_nonneg _ _)) (by decide : 4 ≠ 0)).mp
  rw [mul_pow, finderRoot_fourth ha hb, finderRoot_fourth hn hv]
  norm_num
  exact hprod

/-- A successor distance bounded by both physical length and volume pays only their fourth-root product. -/
theorem sqrt_min_le_finderRoot (n v : ℕ) :
    Real.sqrt ((min n v : ℕ) : ℝ) ≤ finderRoot n v := by
  apply (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (finderRoot_nonneg _ _)
    (by decide : 4 ≠ 0)).mp
  rw [finderRoot_fourth (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  have he : Real.sqrt ((min n v : ℕ) : ℝ) ^ 4 = ((min n v : ℕ) : ℝ) ^ 2 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [he]
  rcases le_total n v with h | h
  · rw [min_eq_left h]
    have hh : (n : ℝ) ≤ v := by exact_mod_cast h
    nlinarith [Nat.cast_nonneg n (α := ℝ)]
  · rw [min_eq_right h]
    have hh : (v : ℝ) ≤ n := by exact_mod_cast h
    nlinarith [Nat.cast_nonneg v (α := ℝ)]

/-- On nonempty physical windows and public volume at least one, the root absorbs constants. -/
theorem one_le_finderRoot {n v : ℝ} (hn : 1 ≤ n) (hv : 1 ≤ v) : 1 ≤ finderRoot n v := by
  apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 1) (finderRoot_nonneg _ _)
    (by decide : 4 ≠ 0)).mp
  rw [finderRoot_fourth (by linarith) (by linarith)]
  norm_num
  nlinarith

/-- Physical midpoint contraction gives a fixed fourth-root contraction. -/
theorem finderRoot_contract {n m v w : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hsize : 4 * m ≤ 3 * n) (hvol : w ≤ v) :
    finderRoot m w ≤ (15 / 16 : ℝ) * finderRoot n v := by
  apply (pow_le_pow_iff_left₀ (finderRoot_nonneg _ _)
    (mul_nonneg (by norm_num) (finderRoot_nonneg _ _)) (by decide : 4 ≠ 0)).mp
  rw [mul_pow, finderRoot_fourth hm hw, finderRoot_fourth hn hv]
  have hmv := mul_le_mul_of_nonneg_left hvol hm
  have hnv := mul_le_mul_of_nonneg_right hsize hv
  have hprod := mul_nonneg hn hv
  nlinarith

/-- Each nonbase physical child has at most three quarters of its parent's length. -/
theorem finder_children_three_quarters (n : ℕ) (hn : 1 < n) :
    4 * (hostWindow n).firstHalf.length ≤ 3 * n ∧
      4 * (hostWindow n).secondHalf.length ≤ 3 * n := by
  dsimp [hostWindow, Window.firstHalf, Window.secondHalf, Window.midpoint, Window.length]
  omega

/-- Threshold-one balancing is exactly the universal dual constant times a fourth-root product. -/
theorem eligibleDetectorDualCap_one (K : ℝ) (hK : 0 ≤ K) (b k W : ℕ) :
    eligibleDetectorDualCap K b k 1 W = finderRoot ((b : ℝ) * k) ((k : ℝ) + W) * K := by
  unfold eligibleDetectorDualCap finderRoot
  simp only [Nat.cast_one, Real.sqrt_one, div_one]
  rw [show K * Real.sqrt ((b : ℝ) * k) * (K * Real.sqrt ((k : ℝ) + W)) =
    K ^ 2 * (Real.sqrt ((b : ℝ) * k) * Real.sqrt ((k : ℝ) + W)) by ring]
  rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK,
    ← Real.sqrt_mul (show 0 ≤ (b : ℝ) * k by positivity)]
  ring

/-- Public count bounds control the threshold-one detector on every input. -/
theorem finderDetector_cap_root {n b k W V : ℕ} (hbk : b * k ≤ 3 * n)
    (hkW : k ≤ W) :
    eligibleDetectorDualCap finderDetectorConstant b k 1 W ≤
      2 * finderDetectorConstant * finderRoot n ((W : ℝ) + V) := by
  have hK : 0 ≤ finderDetectorConstant := le_trans (by norm_num) finderDetectorConstant_one_le
  rw [eligibleDetectorDualCap_one _ hK]
  have hbkr : (b : ℝ) * k ≤ 3 * n := by exact_mod_cast hbk
  have hkWr : (k : ℝ) ≤ W := by exact_mod_cast hkW
  have hp : ((b : ℝ) * k) * ((k : ℝ) + W) ≤ 16 * ((n : ℝ) * ((W : ℝ) + V)) := by
    have hh := mul_le_mul hbkr (show (k : ℝ) + W ≤ 2 * W by linarith)
      (by positivity) (by positivity : (0 : ℝ) ≤ 3 * n)
    nlinarith [Nat.cast_nonneg n (α := ℝ), Nat.cast_nonneg W (α := ℝ),
      Nat.cast_nonneg V (α := ℝ), mul_nonneg (Nat.cast_nonneg n (α := ℝ)) (Nat.cast_nonneg V)]
  have h := finderRoot_two (by positivity) (by positivity) (Nat.cast_nonneg n)
    (show 0 ≤ (W : ℝ) + V by positivity) hp
  have hm := mul_le_mul_of_nonneg_right h hK
  nlinarith

/-- Public eligible-list maximum search also fits the same fourth-root budget. -/
theorem finderMaximum_cap_root {n b k W V : ℕ} (hb : 1 ≤ b)
    (hbk : b * k ≤ 3 * n) (hkW : k ≤ W) :
    Real.sqrt (k : ℝ) ≤ 2 * finderRoot n ((W : ℝ) + V) := by
  apply (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _)
    (mul_nonneg (by norm_num) (finderRoot_nonneg _ _)) (by decide : 4 ≠ 0)).mp
  rw [mul_pow, finderRoot_fourth (Nat.cast_nonneg _) (by positivity)]
  have he : Real.sqrt (k : ℝ) ^ 4 = (k : ℝ) ^ 2 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [he]
  have hk : k ≤ 3 * n := by nlinarith
  have hkr : (k : ℝ) ≤ 3 * n := by exact_mod_cast hk
  have hkWr : (k : ℝ) ≤ W := by exact_mod_cast hkW
  have hh := mul_le_mul hkr hkWr (Nat.cast_nonneg k) (by positivity : (0 : ℝ) ≤ 3 * n)
  norm_num
  nlinarith [mul_nonneg (Nat.cast_nonneg n (α := ℝ)) (Nat.cast_nonneg V)]

end MonoidProduct.M2
