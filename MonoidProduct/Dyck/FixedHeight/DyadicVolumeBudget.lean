import MonoidProduct.Dyck.FixedHeight.VolumeMixtureFunding
import MonoidProduct.Dyck.FixedHeight.EventVolume
import MonoidProduct.Dyck.FixedHeight.CarrierDetectorStage

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Public dyadic volume budgets and adequate-guess mass

The mixture itself is input independent. A smallest adequate guess is selected
only for the proof. Square-root-decaying weights suffice for the negative
profile and leave the quarter-root branch costs summable.
-/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2 CarrierDetectorStage

/-- The combined lower volume at source level one is at most five host lengths. -/
theorem lowerEventVolume_two_le (x : ℕ → LazyLetter) (J : Window) (E : Finset ℕ) :
    lowerEventVolume x J E 2 ≤ 5 * J.length := by
  have h0 := eventVolume_le_length x J E 0
  have h1 := eventVolume_le_length x J E 1
  simp only [lowerEventVolume, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add] at *
  omega

/-- A nonempty original public carrier controls the whole higher volume. -/
theorem lowerEventVolume_two_le_carrier {n : ℕ} (p : Parameters n)
    (hk : 0 < p.k) (x : M2Word n) :
    lowerEventVolume (extendWord x) p.J p.S.starts 2 ≤ 80 * p.b * p.k := by
  have hL := p.density.2 p.J ⟨le_rfl, le_rfl⟩ hk
  have hV := lowerEventVolume_two_le (extendWord x) p.J p.S.starts
  change p.J.length ≤ 16 * p.b * p.k at hL
  calc
    _ ≤ 5 * p.J.length := hV
    _ ≤ 5 * (16 * p.b * p.k) := Nat.mul_le_mul_left 5 hL
    _ = 80 * p.b * p.k := by ring

/-- Number of public dyadic volume doublings, depending only on density scale. -/
def volumeBudgetDepth (b : ℕ) : ℕ := Nat.log 2 (80 * b) + 1

/-- Every true higher volume is covered by the fixed finite public budget list. -/
theorem volumeBudgetDepth_covers {n : ℕ} (p : Parameters n)
    (hk : 0 < p.k) (x : M2Word n) :
    lowerEventVolume (extendWord x) p.J p.S.starts 2 ≤
      2 ^ volumeBudgetDepth p.b * p.k := by
  have hp := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (80 * p.b)).le
  exact (lowerEventVolume_two_le_carrier p hk x).trans
    (by simpa only [volumeBudgetDepth, Nat.mul_assoc] using Nat.mul_le_mul_right p.k hp)

/-- The largest public allowance remains a fixed multiple of `b*k`. -/
theorem volumeBudgetDepth_cap {b : ℕ} (hb : 0 < b) : 2 ^ volumeBudgetDepth b ≤ 160 * b := by
  have h := Nat.pow_log_le_self 2 (show 80 * b ≠ 0 by omega)
  dsimp [volumeBudgetDepth]
  rw [pow_succ]
  omega

/-- Only a logarithmic number of volume guesses is used, uniformly in host length. -/
theorem volumeBudgetDepth_log {b : ℕ} (hb : 0 < b) :
    volumeBudgetDepth b + 1 ≤ 9 * (Nat.log 2 b + 1) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
  have hpow : 80 * b < 2 ^ (Nat.log 2 b + 8) := by
    rw [show Nat.log 2 b + 8 = (Nat.log 2 b + 1) + 7 by omega, pow_add]
    norm_num
    omega
  have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
    (by omega : 80 * b ≠ 0)).mpr hpow
  unfold volumeBudgetDepth
  omega

/-- Among the finite public budgets there is an adequate one no larger than
 twice the input's carrier-plus-volume scale. It is not advice to the preparation. -/
theorem exists_adequate_volume_budget {k U N : ℕ} (hk : 0 < k)
    (hU : U ≤ 2 ^ N * k) :
    ∃ j : Fin (N + 1), U ≤ 2 ^ j.val * k ∧ 2 ^ j.val * k ≤ 2 * (k + U) := by
  let h : ∃ j : ℕ, U ≤ 2 ^ j * k := ⟨N, hU⟩
  let j := Nat.find h
  have hjN : j ≤ N := Nat.find_min' h hU
  have hj : U ≤ 2 ^ j * k := Nat.find_spec h
  refine ⟨⟨j, by omega⟩, hj, ?_⟩
  change 2 ^ j * k ≤ 2 * (k + U)
  by_cases hz : j = 0
  · simp [hz]
    omega
  · have hprev : ¬ U ≤ 2 ^ (j - 1) * k := Nat.find_min h (by dsimp [j]; omega)
    have he : j = j - 1 + 1 := by omega
    calc
      2 ^ j * k = 2 * (2 ^ (j - 1) * k) := by
        conv_lhs => rw [he, pow_succ]
        ring
      _ ≤ 2 * (k + U) := by omega

/-- Public geometric ratio whose adequate-guess probability has square-root decay. -/
noncomputable def volumeBudgetRatio : ℝ := Real.sqrt (1 / 2)

/-- The chosen ratio defines a strictly positive, convergent public distribution. -/
theorem volumeBudgetRatio_mem : 0 < volumeBudgetRatio ∧ volumeBudgetRatio < 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hp : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  unfold volumeBudgetRatio
  constructor
  · exact hp
  · nlinarith

/-- The geometric weight exactly compensates a square-root dyadic budget. -/
theorem volumeBudgetRatio_pow_square (j : ℕ) :
    (volumeBudgetRatio ^ j) ^ 2 * (2 : ℝ) ^ j = 1 := by
  have he : volumeBudgetRatio ^ 2 * 2 = 1 := by
    unfold volumeBudgetRatio
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  rw [← pow_mul, Nat.mul_comm j 2, pow_mul, ← mul_pow, he, one_pow]

/-- An adequate moderate-size public budget has the square-root mass needed
by the negative cost-per-good-output estimate, uniformly in the number of guesses. -/
theorem adequate_volume_budget_weight {k U N : ℕ} (hk : 0 < k)
    (j : Fin (N + 1)) (hj : 2 ^ j.val * k ≤ 2 * (k + U)) :
    ((1 - volumeBudgetRatio) / 2) * Real.sqrt k / Real.sqrt (k + U : ℕ) ≤
      budgetWeight volumeBudgetRatio N j := by
  have hr := volumeBudgetRatio_mem
  have hv : (0 : ℝ) < Real.sqrt (k + U : ℕ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k + U))
  have hw : 0 ≤ volumeBudgetRatio ^ j.val := pow_nonneg hr.1.le _
  have hsq := volumeBudgetRatio_pow_square j.val
  have hjr : (2 : ℝ) ^ j.val * k ≤ 2 * (k + U : ℕ) := by exact_mod_cast hj
  have hm := mul_le_mul_of_nonneg_right hjr (sq_nonneg (volumeBudgetRatio ^ j.val))
  have hrt := Real.sq_sqrt (Nat.cast_nonneg k)
  have hrv := Real.sq_sqrt (Nat.cast_nonneg (k + U))
  have hnum : Real.sqrt k ≤ 2 * volumeBudgetRatio ^ j.val * Real.sqrt (k + U : ℕ) := by
    have he : ((2 : ℝ) ^ j.val * k) * (volumeBudgetRatio ^ j.val) ^ 2 = k := by
      calc
        _ = ((volumeBudgetRatio ^ j.val) ^ 2 * (2 : ℝ) ^ j.val) * k := by ring
        _ = _ := by rw [hsq, one_mul]
    rw [he] at hm
    nlinarith [Real.sqrt_nonneg (k : ℝ), mul_nonneg hw hv.le]
  have hw' : Real.sqrt k / (2 * Real.sqrt (k + U : ℕ)) ≤ volumeBudgetRatio ^ j.val :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  apply le_trans _ (budgetWeight_lower hr.1.le hr.2 N j)
  have hh := mul_le_mul_of_nonneg_left hw' (show 0 ≤ 1 - volumeBudgetRatio by linarith)
  convert hh using 1 <;> ring

end MonoidProduct.FixedHeight
