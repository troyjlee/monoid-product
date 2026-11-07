import MonoidProduct.Dyck.FixedHeight.EligibleLiftFamily

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact finite physical child vectors with public fourth-root scales -/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix
open scoped Matrix

/-- Negative inputs use the public fourth-root carrier ratio. Positive inputs
use its reciprocal times the actual target multiplicity ratio. -/
noncomputable def liftCoefficient {n : ℕ} (q : ℕ) (J H : Window) (S T : PublicMask)
    (x : M2Word n) : ℝ :=
  if eventPredicate q J S x then
    ((liftCount q H T x : ℝ) / liftCount q J S x) /
      separatorScale (carrierSize J S) (carrierSize H T)
  else separatorScale (carrierSize J S) (carrierSize H T)

/-- Orthogonal finite child workspaces query the original physical coordinates. -/
noncomputable abbrev liftChildFamily {n q : ℕ} {ι : Type} [Fintype ι]
    (J : Window) (S : PublicMask) (H : ι → Window) (T : ι → PublicMask)
    (F : ∀ a, EligibleLiftFamily n q (H a) (T a)) : EligibleLiftFamily n q J S where
  dim := Σ a : ι, (F a).dim
  fintypeDim := inferInstance
  vec x i a := liftCoefficient q J (H a.1) S (T a.1) x * (F a.1).vec x i a.2

/-- The exact load is the sum of squared public-scaled child loads. -/
theorem liftChildFamily_load {n q : ℕ} {ι : Type} [Fintype ι]
    (J : Window) (S : PublicMask) (H : ι → Window) (T : ι → PublicMask)
    (F : ∀ a, EligibleLiftFamily n q (H a) (T a)) (x : M2Word n) :
    (liftChildFamily J S H T F).load x =
      ∑ a, liftCoefficient q J (H a) S (T a) x ^ 2 * (F a).load x := by
  simp only [EligibleLiftFamily.load, liftChildFamily]
  simp_rw [Fintype.sum_sigma]
  simp_rw [show ∀ c a : ℝ, c*a*(c*a)=c^2*(a*a) by intros; ring]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]

/-- The exact filtered constraint is the sum of the scaled child constraints. -/
theorem liftChildFamily_filteredSum {n q : ℕ} {ι : Type} [Fintype ι]
    (J : Window) (S : PublicMask) (H : ι → Window) (T : ι → PublicMask)
    (F : ∀ a, EligibleLiftFamily n q (H a) (T a)) (x y : M2Word n) :
    filteredSum (liftChildFamily J S H T F).vec (liftChildFamily J S H T F).vec x y =
      ∑ a, liftCoefficient q J (H a) S (T a) x * liftCoefficient q J (H a) S (T a) y *
        filteredSum (F a).vec (F a).vec x y := by
  unfold filteredSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs
  · simp
  · simp only [Finset.mul_sum]
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro z _
    ring

private theorem lift_coefficient_constraint {n q : ℕ} {J H : Window} {S T : PublicMask}
    (F : EligibleLiftFamily n q H T) (hF : F.Feasible) {x y : M2Word n}
    (hx : eventPredicate q J S x = true) (hy : eventPredicate q J S y = false)
    (hyH : eventPredicate q H T y = false) :
    liftCoefficient q J H S T x * liftCoefficient q J H S T y *
      filteredSum F.vec F.vec x y = (liftCount q H T x : ℝ) / liftCount q J S x := by
  simp only [liftCoefficient, hx, hy, ite_true, Bool.false_eq_true, ite_false]
  by_cases hr : liftCount q H T x = 0
  · simp [hr]
  · have hJ : 0 < (carrierSize J S : ℝ) := by
      exact_mod_cast carrierSize_pos_of_liftCount (eventPredicate_true.mp hx)
    have hH : 0 < (carrierSize H T : ℝ) := by
      exact_mod_cast carrierSize_pos_of_liftCount (Nat.pos_of_ne_zero hr)
    rw [hF x y (eventPredicate_true.mpr (Nat.pos_of_ne_zero hr)) hyH, mul_one]
    exact div_mul_cancel₀ _ (separatorScale_pos hJ hH).ne'

/-- Conservation makes the exact physical positive coefficients sum to one.
Zero-target children have zero contribution; no preferred child is selected. -/
theorem liftChildFamily_constraint {n q : ℕ} {ι : Type} [Fintype ι]
    (J : Window) (S : PublicMask) (H : ι → Window) (T : ι → PublicMask)
    (F : ∀ a, EligibleLiftFamily n q (H a) (T a))
    (hF : ∀ a, (F a).Feasible) (x y : M2Word n)
    (hx : eventPredicate q J S x = true) (hy : eventPredicate q J S y = false)
    (hcx : ∑ a, liftCount q (H a) (T a) x = liftCount q J S x)
    (hcy : ∑ a, liftCount q (H a) (T a) y = liftCount q J S y) :
    filteredSum (liftChildFamily J S H T F).vec (liftChildFamily J S H T F).vec x y = 1 := by
  have hyH (a : ι) : eventPredicate q (H a) (T a) y = false := by
    apply eventPredicate_false.mpr
    have ha : liftCount q (H a) (T a) y ≤ ∑ a, liftCount q (H a) (T a) y :=
      Finset.single_le_sum (f := fun a => liftCount q (H a) (T a) y)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have hz : liftCount q J S y = 0 := eventPredicate_false.mp hy
    change liftCount q (H a) (T a) y = 0
    omega
  rw [liftChildFamily_filteredSum]
  simp_rw [lift_coefficient_constraint _ (hF _) hx hy (hyH _)]
  rw [← Finset.sum_div]
  have he : (∑ a, (liftCount q (H a) (T a) x : ℝ)) = liftCount q J S x := by
    exact_mod_cast hcx
  rw [he]
  apply div_self
  exact_mod_cast (eventPredicate_true.mp hx).ne'

/-- Finite Cauchy-Schwarz pays the negative scaled loads under exact public
carrier and physical-volume budgets. This also includes one-child END. -/
theorem liftScale_negative_volume {ι : Type} [Fintype ι] {k v : ℝ}
    (l w : ι → ℝ) (hk : 0 < k) (hl : ∀ a, 0 ≤ l a) (hw : ∀ a, 0 ≤ w a)
    (hlen : ∑ a, l a ≤ k) (hvol : ∑ a, w a ≤ v) :
    (∑ a, separatorScale k (l a)^2 * Real.sqrt (l a+w a)) ≤ Real.sqrt (k+v) := by
  simp_rw [separatorScale_sq]
  have hcs := Real.sum_sqrt_mul_sqrt_le Finset.univ
    (fun a => div_nonneg (hl a) hk.le) (fun a => add_nonneg (hl a) (hw a))
  have hratio : Real.sqrt (∑ a, l a / k) ≤ 1 := by
    rw [← Finset.sum_div]
    exact Real.sqrt_le_one.mpr ((div_le_one hk).mpr hlen)
  have hsum : Real.sqrt (∑ a, (l a+w a)) ≤ Real.sqrt (k+v) := by
    apply Real.sqrt_le_sqrt
    rw [Finset.sum_add_distrib]
    linarith
  exact hcs.trans ((mul_le_mul_of_nonneg_right hratio (Real.sqrt_nonneg _)).trans
    (by simpa using hsum))

/-- A common nonnegative profile bounds all negative child loads without
replacing actual volume or carrier counts by input-dependent query scales. -/
theorem liftChildFamily_negative_bound {n q : ℕ} {ι : Type} [Fintype ι]
    (J : Window) (S : PublicMask) (H : ι → Window) (T : ι → PublicMask)
    (F : ∀ a, EligibleLiftFamily n q (H a) (T a)) (x : M2Word n)
    (hx : eventPredicate q J S x = false) (hk : 0 < carrierSize J S)
    (hlen : ∑ a, carrierSize (H a) (T a) ≤ carrierSize J S)
    (hvol : ∑ a, liftVolume q (H a) (T a) x ≤ liftVolume q J S x)
    {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ a, (F a).load x ≤
      Real.sqrt ((carrierSize (H a) (T a) : ℝ) + liftVolume q (H a) (T a) x) * K) :
    (liftChildFamily J S H T F).load x ≤
      Real.sqrt ((carrierSize J S : ℝ) + liftVolume q J S x) * K := by
  rw [liftChildFamily_load]
  simp only [liftCoefficient, hx, Bool.false_eq_true, ite_false]
  calc
    _ ≤ ∑ a, separatorScale (carrierSize J S) (carrierSize (H a) (T a)) ^ 2 *
      (Real.sqrt ((carrierSize (H a) (T a) : ℝ)+liftVolume q (H a) (T a) x) * K) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hF a) (sq_nonneg _)
    _ = (∑ a, separatorScale (carrierSize J S) (carrierSize (H a) (T a)) ^ 2 *
      Real.sqrt ((carrierSize (H a) (T a) : ℝ)+liftVolume q (H a) (T a) x)) * K := by
      simp only [Finset.sum_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (liftScale_negative_volume _ _ (by exact_mod_cast hk) (by intros; positivity)
        (by intros; positivity) (by exact_mod_cast hlen) (by exact_mod_cast hvol)) hK

/-- The exact positive bound has squared actual multiplicity proportions,
including zero-count children whose coefficient vanishes. -/
theorem liftChildFamily_positive_bound {n q : ℕ} {ι : Type} [Fintype ι]
    (J : Window) (S : PublicMask) (H : ι → Window) (T : ι → PublicMask)
    (F : ∀ a, EligibleLiftFamily n q (H a) (T a)) (x : M2Word n)
    (hx : eventPredicate q J S x = true) (b : ℕ) (K : ι → ℝ)
    (hF : ∀ a, eventPredicate q (H a) (T a) x = true → (F a).load x ≤
      Real.sqrt ((b : ℝ) * carrierSize (H a) (T a)) * K a) :
    (liftChildFamily J S H T F).load x ≤
      Real.sqrt ((b : ℝ) * carrierSize J S) *
        ∑ a, ((liftCount q (H a) (T a) x : ℝ) / liftCount q J S x) ^ 2 * K a := by
  rw [liftChildFamily_load, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  simp only [liftCoefficient, hx, ite_true]
  by_cases hr : liftCount q (H a) (T a) x = 0
  · simp [hr]
  · have hr' := Nat.pos_of_ne_zero hr
    simpa only [mul_assoc] using eligibleScale_positive_weighted
      (by exact_mod_cast carrierSize_pos_of_liftCount (eventPredicate_true.mp hx))
      (by exact_mod_cast carrierSize_pos_of_liftCount hr') (show (0:ℝ) ≤ b by positivity)
      (hF a (eventPredicate_true.mpr hr'))

end MonoidProduct.FixedHeight
