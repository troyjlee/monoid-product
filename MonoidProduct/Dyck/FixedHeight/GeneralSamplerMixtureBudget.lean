import MonoidProduct.Dyck.FixedHeight.GeneralCarrier
import MonoidProduct.Dyck.M2.EligibleFinderPotential
import MonoidProduct.Dyck.FixedHeight.DyadicVolumeBudget

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Explicit height-parametric public volume guesses and quarter-root weights -/
namespace MonoidProduct.FixedHeight.GeneralMixture
open MonoidProduct.M2 CarrierBase

/-- Exact sum of the lower outgoing-span multiplicity bounds. -/
def volumeFactor (q : ℕ) : ℕ := ∑ r ∈ Finset.range (q+1), (r+2)

/-- Closed height dependence of the physical cumulative-volume bound. -/
theorem volumeFactor_closed (q : ℕ) : volumeFactor q = (q+1)*(q+4)/2 := by
  have h (q : ℕ) : 2*volumeFactor q = (q+1)*(q+4) := by
    induction q with
    | zero => norm_num [volumeFactor]
    | succ q ih =>
      have he : volumeFactor (q+1) = volumeFactor q+(q+3) := by
        simp [volumeFactor, Finset.sum_range_succ, Nat.add_assoc]
      rw [he]
      nlinarith
  have hh := h q
  omega

/-- The height volume factor is always strictly positive. -/
theorem volumeFactor_pos (q : ℕ) : 0 < volumeFactor q := by
  have hh : 2 ≤ volumeFactor q := by
    exact Finset.single_le_sum (f := fun r : ℕ => r+2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos q))
  omega

/-- All inputs satisfy the exact explicit height-times-physical-length allowance. -/
theorem volume_le_length (q : ℕ) (x : ℕ → LazyLetter) (J : Window) (E : Finset ℕ) :
    lowerEventVolume x J E (q+1) ≤ volumeFactor q*J.length := by
  unfold lowerEventVolume volumeFactor
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun r _ => eventVolume_le_length x J E r)

/-- Nonempty public carrier density converts physical length to the original k. -/
theorem volume_le_carrier {q G D b : ℕ} {J : Window} {S : PublicMask}
    (hD : GeneralCarrier G D b J S) (hk : 0 < carrierSize J S) (x : ℕ → LazyLetter) :
    lowerEventVolume x J S.starts (q+1) ≤ volumeFactor q*G*b*carrierSize J S := by
  have hl := hD.lower J ⟨le_rfl, le_rfl⟩ hk
  exact (volume_le_length q x J S.starts).trans (by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (volumeFactor q) hl)

/-- The public dyadic list depends only on q, G and b, never the input word. -/
def budgetDepth (q G b : ℕ) : ℕ := Nat.log 2 (volumeFactor q*G*b)+1

/-- The finite public list always contains an adequate allowance. -/
theorem budgetDepth_covers {q G D b : ℕ} {J : Window} {S : PublicMask}
    (hD : GeneralCarrier G D b J S) (hk : 0 < carrierSize J S) (x : ℕ → LazyLetter) :
    lowerEventVolume x J S.starts (q+1) ≤ 2^budgetDepth q G b*carrierSize J S := by
  have hp := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (volumeFactor q*G*b)).le
  exact (volume_le_carrier hD hk x).trans (Nat.mul_le_mul_right _ hp)

/-- The largest guessed allowance stays below twice the explicit physical cap. -/
theorem budgetDepth_cap {q G b : ℕ} (hG : 0 < G) (hb : 0 < b) :
    2^budgetDepth q G b ≤ 2*volumeFactor q*G*b := by
  have hz : volumeFactor q*G*b ≠ 0 := by positivity [volumeFactor_pos q]
  have h := Nat.pow_log_le_self 2 hz
  unfold budgetDepth
  rw [pow_succ]
  nlinarith

/-- The number of public guesses has one scale logarithm and an explicit
height/density multiplier, independent of physical input length. -/
theorem budgetDepth_log {q G b : ℕ} (hG : 0 < G) (hb : 0 < b) :
    budgetDepth q G b+1 ≤ (Nat.log 2 (volumeFactor q*G)+3)*(Nat.log 2 b+1) := by
  let A := volumeFactor q*G
  have hA : 0 < A := Nat.mul_pos (volumeFactor_pos q) hG
  have ha := Nat.lt_pow_succ_log_self (by decide : 1 < 2) A
  have hb' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
  have hm := (Nat.mul_lt_mul_of_pos_right ha hb).trans_le (Nat.mul_le_mul_left _ hb'.le)
  rw [← pow_add] at hm
  have hl := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.mul_pos hA hb).ne').mpr hm
  change Nat.log 2 (A*b)+1+1 ≤ (Nat.log 2 A+3)*(Nat.log 2 b+1)
  nlinarith

/-- The normalized mixture has unnormalized weights exactly 2^(-j/4). -/
noncomputable def ratio : ℝ := Real.sqrt volumeBudgetRatio

/-- The quarter-root ratio is a valid strictly positive geometric distribution. -/
theorem ratio_mem : 0 < ratio ∧ ratio < 1 := by
  have hv := volumeBudgetRatio_mem
  have hs := Real.sq_sqrt hv.1.le
  have hp := Real.sqrt_pos.mpr hv.1
  unfold ratio
  constructor
  · exact hp
  · nlinarith

/-- Exact cancellation of fourth-root growing volume guesses. -/
theorem ratio_pow_fourth (j : ℕ) : (ratio^j)^4*(2:ℝ)^j = 1 := by
  have h : ratio^4*2 = 1 := by
    have hv := volumeBudgetRatio_pow_square 1
    simp only [pow_one] at hv
    have hs : ratio^2 = volumeBudgetRatio := Real.sq_sqrt volumeBudgetRatio_mem.1.le
    rw [show 4=2*2 by decide, pow_mul, hs]
    exact hv
  rw [← pow_mul, Nat.mul_comm j 4, pow_mul, ← mul_pow, h, one_pow]

/-- An adequate moderate public guess retains its fourth-root good-mass weight. -/
theorem adequate_weight {k U N : ℕ} (hk : 0 < k) (j : Fin (N+1))
    (hj : 2^j.val*k ≤ 2*(k+U)) :
    ((1-ratio)/2)*finderRoot k 1/finderRoot (k+U:ℕ) 1 ≤ budgetWeight ratio N j := by
  have hr := ratio_mem
  have hv : 0 < finderRoot (k+U:ℕ) 1 := by
    unfold finderRoot
    positivity
  have hw : 0 ≤ ratio^j.val := pow_nonneg hr.1.le _
  have hm := mul_le_mul_of_nonneg_right
    (show (2:ℝ)^j.val*k ≤ 2*(k+U:ℕ) by exact_mod_cast hj) (pow_nonneg hw 4)
  have he : ((2:ℝ)^j.val*k)*(ratio^j.val)^4 = k := by
    calc
      _ = ((ratio^j.val)^4*(2:ℝ)^j.val)*k := by ring
      _ = _ := by rw [ratio_pow_fourth, one_mul]
  rw [he] at hm
  have hnum : finderRoot k 1 ≤ 2*ratio^j.val*finderRoot (k+U:ℕ) 1 := by
    apply (pow_le_pow_iff_left₀ (finderRoot_nonneg _ _)
      (by positivity [finderRoot_nonneg (k+U:ℕ) 1]) (by decide : 4≠0)).mp
    rw [mul_pow, mul_pow, finderRoot_fourth (Nat.cast_nonneg _) (by norm_num),
      finderRoot_fourth (Nat.cast_nonneg _) (by norm_num)]
    norm_num
    push_cast at hm
    nlinarith [mul_nonneg (pow_nonneg hw 4) (Nat.cast_nonneg (k+U) (α:=ℝ))]
  have hdiv : finderRoot k 1/(2*finderRoot (k+U:ℕ) 1) ≤ ratio^j.val :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  apply le_trans _ (budgetWeight_lower hr.1.le hr.2 N j)
  have hh := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 1-ratio by linarith [hr.2])
  convert hh using 1 <;> ring

end MonoidProduct.FixedHeight.GeneralMixture
