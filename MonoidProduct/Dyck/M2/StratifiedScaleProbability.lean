import MonoidProduct.Dyck.M2.StratifiedScaleCost
import MonoidProduct.Dyck.M2.FirstNoPrefix

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Early and late tails for the concrete physical scale estimator -/
namespace MonoidProduct.M2

/-- A finite dyadic sum is bounded by its next power. -/
theorem sum_two_pow_real_le (r : ℕ) :
    (∑ i ∈ Finset.range r, (2 : ℝ) ^ i) ≤ (2 : ℝ) ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, pow_succ]; linarith

/-- Truncating an arbitrary finite stage range at `r` keeps the same dyadic sum bound. -/
theorem sum_early_two_pow_le (r N : ℕ) (hr : r ≤ N) :
    (∑ i : Fin N, if i.val < r then (2 : ℝ) ^ i.val else 0) ≤ (2 : ℝ) ^ r := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < r then (2 : ℝ) ^ i else 0) N]
  have hN : N = r + (N - r) := by omega
  rw [hN, Finset.sum_range_add]
  have hfirst : (∑ i ∈ Finset.range r, if i < r then (2 : ℝ) ^ i else 0) =
      ∑ i ∈ Finset.range r, (2 : ℝ) ^ i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range.mp hi, ite_true]
  have hlast : (∑ i ∈ Finset.range (N - r),
      if r + i < r then (2 : ℝ) ^ (r + i) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp only [show ¬ r + i < r by omega, ite_false]
  rw [hfirst, hlast, add_zero]
  exact sum_two_pow_real_le r

/-- Early stopping has a summable tail for the actual finite physical estimator. -/
theorem stratifiedScale_early_probability (F : StratifiedDetectorFamily)
    {n : ℕ} (hn : 0 < n) (C e : ℕ) {a : ℕ} (ha : 0 < a)
    (r N : ℕ) (hr : r ≤ N) (x : M2Word n) (hm : 0 < resetCount x)
    (hscale : ((2 ^ r : ℕ) : ℝ) ≤ (resetCount x : ℝ) / 2) :
    prepEventMass (stratifiedScalePreparation F hn C e a N) x (fun i => i.val < r) ≤
      8 * (2 : ℝ) ^ r / resetCount x := by
  have hm0 : (0 : ℝ) < resetCount x := by exact_mod_cast hm
  have hsum := stratifiedScalePreparation_early_le F hn C e a N r hr x
  have hpoint (i : Fin N) : (if i.val < r then
      (stratifiedDetectorStage F hn (Nat.two_pow_pos i.val) C e a).prob x none else 0) ≤
      (8 / (resetCount x : ℝ)) * (if i.val < r then (2 : ℝ) ^ i.val else 0) := by
    by_cases hi : i.val < r
    · simp only [ite_eq_left hi]
      have hpow : (2 : ℝ) ^ i.val ≤ (2 : ℝ) ^ r :=
        pow_le_pow_right₀ (by norm_num) hi.le
      have hμ : 2 ≤ (resetCount x : ℝ) / (2 ^ i.val : ℕ) := by
        apply (le_div_iff₀ (by positivity : (0 : ℝ) < (2 ^ i.val : ℕ))).mpr
        push_cast at hscale ⊢
        linarith
      have h := stratifiedDetectorStage_no_envelope F hn (Nat.two_pow_pos i.val) C e ha x hμ
      convert h using 1 <;> push_cast <;> field_simp <;> ring
    · simp only [ite_eq_right hi, mul_zero, le_refl]
  calc
    _ ≤ _ := hsum
    _ ≤ ∑ i : Fin N, (8 / (resetCount x : ℝ)) *
        (if i.val < r then (2 : ℝ) ^ i.val else 0) := Finset.sum_le_sum (fun i _ => hpoint i)
    _ = (8 / (resetCount x : ℝ)) *
        (∑ i : Fin N, if i.val < r then (2 : ℝ) ^ i.val else 0) := by rw [Finset.mul_sum]
    _ ≤ (8 / (resetCount x : ℝ)) * (2 : ℝ) ^ r :=
      mul_le_mul_of_nonneg_left (sum_early_two_pow_le r N hr) (by positivity)
    _ = _ := by ring

/-- Fixed practical constants make every sufficiently late fresh detector stop
with probability at least three quarters. -/
theorem stratifiedStage_late_quarter (F : StratifiedDetectorFamily)
    {n b : ℕ} (hn : 0 < n) (hb : 0 < b) (x : M2Word n)
    (hscale : 16 * resetCount x ≤ b) :
    (stratifiedDetectorStage F hn hb 64 8 4).prob x (some ()) ≤ (1 / 4 : ℝ) := by
  have h := stratifiedDetectorStage_yes F hn hb (by norm_num : 0 < 64)
    (by norm_num : 0 < 4) x (e := 8)
  have hμ : (resetCount x : ℝ) / b ≤ 1 / 16 := by
    apply (div_le_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)).mpr
    have hs : (16 : ℝ) * resetCount x ≤ b := by exact_mod_cast hscale
    linarith
  norm_num at h
  linarith

/-- Four sufficiently late fresh stages give a `1/256` survival bound even
when they are followed by further stages in the public capped schedule. -/
theorem stratifiedScale_late_probability (F : StratifiedDetectorFamily)
    {n : ℕ} (hn : 0 < n) (s N : ℕ) (hN : s + 4 ≤ N) (x : M2Word n)
    (hscale : 16 * resetCount x ≤ 2 ^ s) :
    prepEventMass (stratifiedScalePreparation F hn 64 8 4 N) x
      (fun i => s + 4 ≤ i.val) ≤ (1 / 256 : ℝ) := by
  have h := firstNoPreparation_survive_suffix_le s 4 N hN
    (fun i => stratifiedDetectorStage F hn (Nat.two_pow_pos i.val) 64 8 4) x
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (fun i => by
      apply stratifiedStage_late_quarter
      have hp : 2 ^ s ≤ 2 ^ (s + i.val) := pow_le_pow_right₀ (by omega : 1 ≤ (2 : ℕ)) (by omega)
      exact hscale.trans hp)
  norm_num at h
  exact h

end MonoidProduct.M2
