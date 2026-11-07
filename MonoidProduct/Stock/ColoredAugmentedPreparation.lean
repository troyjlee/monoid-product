import MonoidProduct.Stock.ColoredAuxiliary
import MonoidProduct.Stock.ColoredValidity
import MonoidProduct.Stock.ColoredPrimaryAverage
import MonoidProduct.Stock.ColoredContinuationGeometry

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Augmented band preparation and inputwise cost

Actual child-radius samples are appended after the primary outcome. Exact
validity ignores these samples. The resulting law has the original conditional
sample distribution at every fixed primary outcome. Even invalid erasures obey
the structural support needed for the expected-cost calculation.
-/
namespace MonoidProduct.ColoredInversion
open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open RadiusPreparation
open scoped BigOperators

variable {V : Type} [Fintype V] [LinearOrder V] {n : ℕ}

/-- Full retained label: the primary certificate and both radius samples. -/
abbrev AugmentedLabel (n : ℕ) := PrimaryLabel n × AuxLabel n

/-- Run the actual primary preparation and retain its fresh auxiliary samples. -/
noncomputable def augmentedPreparation (hn : 16 < n) :
    Preparation (Fin n) (CRecord V) (AugmentedLabel n) :=
  (primaryPreparation hn).bind fun p => (auxiliaryPreparation p).relabel fun a => (p, a)

/-- Exact joint law; the primary outcome is fixed before auxiliary sampling. -/
theorem augmentedPreparation_prob (hn : 16 < n) (x : CWord n V)
    (p : PrimaryLabel n) (a : AuxLabel n) :
    (augmentedPreparation hn).prob x (p, a) =
      (primaryPreparation hn).prob x p * (auxiliaryPreparation p).prob x a := by
  simp only [augmentedPreparation, bind_prob, relabel_prob, Prod.mk.injEq]
  simp_rw [ite_and]
  simp

/-- Appending samples leaves every primary-only expected statistic unchanged. -/
theorem augmentedPreparation_primary_expectation (hn : 16 < n) (x : CWord n V)
    (f : PrimaryLabel n → ℝ) :
    prepExpectation (augmentedPreparation hn) x (fun o => f o.1) =
      prepExpectation (primaryPreparation hn) x f := by
  unfold prepExpectation
  rw [Fintype.sum_prod_type]
  simp only [augmentedPreparation_prob]
  apply Finset.sum_congr rfl
  intro p _
  calc
    _ = (primaryPreparation hn).prob x p * f p * ∑ a, (auxiliaryPreparation p).prob x a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _; ring
    _ = _ := by rw [Preparation.sum_prob, mul_one]

/-- The augmented predicate depends only on the primary certificate. -/
noncomputable def augmentedValid (x : CWord n V) (o : AugmentedLabel n) : Bool :=
  primaryValid x o.1

/-- The augmented procedure retains the same constant success probability. -/
theorem augmentedPreparation_valid_mass (hn : 16 < n) (x : CWord n V) :
    (97 / 100 : ℝ) ≤ prepExpectation (augmentedPreparation hn) x
      (fun o => if augmentedValid x o then 1 else 0) := by
  rw [show (fun o : AugmentedLabel n => if augmentedValid x o then (1 : ℝ) else 0) =
    (fun o => (fun p => if primaryValid x p then (1 : ℝ) else 0) o.1) by rfl,
    augmentedPreparation_primary_expectation hn x (fun p => if primaryValid x p then 1 else 0)]
  exact primaryPreparation_valid_mass hn x

/-- Auxiliary samples add no new exact-verification cost. -/
theorem hasDual_augmentedValid (o : AugmentedLabel n) :
    HasDual (fun x : CWord n V => augmentedValid x o) (4096 * primaryVerifierScale o.1) :=
  hasDual_primaryValid o.1

/-- The original-distribution weighted exact verifier budget is potential-sensitive. -/
theorem augmentedPreparation_verifier_cost (hn : 16 < n) (x : CWord n V) :
    prepExpectation (augmentedPreparation hn) x (fun o => 4096 * primaryVerifierScale o.1) ≤
      (4096 * 320) * potential x / n := by
  rw [augmentedPreparation_primary_expectation hn x (fun p => 4096 * primaryVerifierScale p)]
  have h := mul_le_mul_of_nonneg_left (primaryPreparation_scale_moment hn x) (show (0 : ℝ) ≤ 4096 by norm_num)
  simpa [prepExpectation, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc, mul_div_assoc] using h

/-- A nonnegative numerator divided by a quarter-parent child length is bounded
by four times the same numerator divided by the parent length. -/
theorem child_ratio_le {L m a : ℝ} (hL : 0 < L) (hm : 0 < m) (ha : 0 ≤ a)
    (hlen : L ≤ 4 * m) : a / m ≤ 4 * a / L := by
  apply (div_le_div_iff₀ hm hL).mpr
  nlinarith

/-- Every structurally supported erasure has cheap auxiliary preparation, even
when the certificate itself is invalid. -/
theorem erasureSamples_cost_supported (hn : 0 < n) (p : Fin n) (l r : Fin (n + 1))
    (hp : CentralPivot n p) (hl : l.val ≤ p.val) (hr : p.val < r.val) (x : CWord n V) :
    (erasureSamples l r).cost x ≤
      4 * (480004 * queryConstant) * potential x / n +
        6 * (240001 * queryConstant) * primaryVerifierScale (.erase p l r) := by
  have hΦ : 0 ≤ potential x := intervalPotential_nonneg _ _ _
  have hC : 0 ≤ 480004 * queryConstant := mul_nonneg (by norm_num) queryConstant_pos.le
  have hD : 0 ≤ 240001 * queryConstant := mul_nonneg (by norm_num) queryConstant_pos.le
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hd : 8 * (r.val - l.val) ≤ n
  · have hL := central_erasure_child_lower p l r hp hl hr hd 0
    have hR := central_erasure_child_lower p l r hp hl hr hd 1
    change n ≤ 4 * l.val at hL
    change n ≤ 4 * (n - r.val) at hR
    have hlpos : (0 : ℝ) < l.val := by exact_mod_cast (show 0 < l.val by omega)
    have hrpos : (0 : ℝ) < (n - r.val : ℕ) := by exact_mod_cast (show 0 < n - r.val by omega)
    have hleft := child_ratio_le hnR hlpos
      (intervalPotential_nonneg (childLeftWord l.val (by have := l.isLt; omega) x) 0 l.val)
      (show (n : ℝ) ≤ 4 * l.val by exact_mod_cast hL)
    have hright := child_ratio_le hnR hrpos
      (intervalPotential_nonneg (childRightWord r.val x) 0 (n-r.val))
      (show (n : ℝ) ≤ 4 * (n - r.val : ℕ) by exact_mod_cast hR)
    have hsum : potential (childLeftWord l.val (by have := l.isLt; omega) x) +
        potential (childRightWord r.val x) ≤ potential x := by
      rw [childLeftWord_eq_subword, childRightWord_eq_subword]
      exact child_potential_le x (by omega) (by have := r.isLt; omega)
    have hrat := div_le_div_of_nonneg_right hsum hnR.le
    have hcost := erasureSamples_cost l r x
    dsimp [primaryVerifierScale]
    have hroot : 0 ≤ Real.sqrt (r.val - l.val : ℕ) := Real.sqrt_nonneg _
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hleft hright) hC
    have hmul2 := mul_le_mul_of_nonneg_left hrat (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC)
    calc
      _ ≤ _ := hcost
      _ ≤ _ := hmul
      _ = 4 * (480004 * queryConstant) *
          ((potential (childLeftWord l.val (by have := l.isLt; omega) x) +
            potential (childRightWord r.val x)) / n) := by unfold potential; ring
      _ ≤ _ := hmul2
      _ = 4 * (480004 * queryConstant) * potential x / n := by ring
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hD) hroot)
  · have hdn : n ≤ 9 * (r.val - l.val) := by omega
    have hroot : Real.sqrt (n : ℝ) ≤ 3 * Real.sqrt (r.val - l.val : ℕ) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact_mod_cast hdn
    have h := mul_le_mul_of_nonneg_left hroot (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hD)
    have hc := erasureSamples_cap l r x
    have ht : 0 ≤ 4 * (480004 * queryConstant) * potential x / n := by positivity
    dsimp [primaryVerifierScale]
    nlinarith

/-- The auxiliary-cost envelope holds on every actually emitted primary label. -/
theorem auxiliaryPreparation_cost_supported (hn : 16 < n) (x : CWord n V)
    (p : PrimaryLabel n) (hp : 0 < (primaryPreparation hn).prob x p) :
    (auxiliaryPreparation p).cost x ≤
      4 * (480004 * queryConstant) * potential x / n +
        6 * (240001 * queryConstant) * primaryVerifierScale p := by
  cases p with
  | erase p l r =>
      obtain ⟨hcentral, hl, hr⟩ := primaryPreparation_erase_support hn x p l r hp
      exact erasureSamples_cost_supported (by omega) p l r hcentral hl hr x
  | pair i j =>
      change 0 ≤ _
      have hΦ := intervalPotential_nonneg x 0 n
      dsimp [primaryVerifierScale]
      have hq := queryConstant_pos
      positivity
  | zero =>
      change 0 ≤ _
      have hΦ := intervalPotential_nonneg x 0 n
      dsimp [primaryVerifierScale]
      have hq := queryConstant_pos
      positivity
  | fail =>
      change 0 ≤ _
      have hΦ := intervalPotential_nonneg x 0 n
      dsimp [primaryVerifierScale]
      have hq := queryConstant_pos
      positivity

/-- A uniform absolute constant for the expected augmented preparation cost. -/
noncomputable def augmentedCostConstant : ℝ :=
  2720000 * (49 * uniformExtractionConstant + 1) +
    4 * (480004 * queryConstant) + 1920 * (240001 * queryConstant)

/-- Appending the actual stochastic samples preserves the potential-sensitive
expected physical-query cost. -/
theorem augmentedPreparation_cost (hn : 16 < n) (x : CWord n V) :
    (augmentedPreparation hn).cost x ≤ augmentedCostConstant * potential x / n := by
  rw [augmentedPreparation, bind_cost]
  have hsum : (∑ p, (primaryPreparation hn).prob x p * (auxiliaryPreparation p).cost x) ≤
      4 * (480004 * queryConstant) * potential x / n +
        6 * (240001 * queryConstant) * prepExpectation (primaryPreparation hn) x primaryVerifierScale := by
    calc
      _ ≤ ∑ p, (primaryPreparation hn).prob x p *
          (4 * (480004 * queryConstant) * potential x / n +
            6 * (240001 * queryConstant) * primaryVerifierScale p) := by
        apply Finset.sum_le_sum
        intro p _
        by_cases hp : (primaryPreparation hn).prob x p = 0
        · simp [hp]
        · exact mul_le_mul_of_nonneg_left
            (auxiliaryPreparation_cost_supported hn x p
              (lt_of_le_of_ne (prob_nonneg _ _ _) (Ne.symm hp))) (prob_nonneg _ _ _)
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          Preparation.sum_prob, one_mul, prepExpectation]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _; ring
  have hC : 0 ≤ 6 * (240001 * queryConstant) := by have := queryConstant_pos; positivity
  have hscale := mul_le_mul_of_nonneg_left (primaryPreparation_scale_moment hn x) hC
  have hprimary := primaryPreparation_cost hn x
  change (primaryPreparation hn).cost x +
    (∑ p, (primaryPreparation hn).prob x p * (auxiliaryPreparation p).cost x) ≤ _
  calc
    _ ≤ 2720000 * (49 * uniformExtractionConstant + 1) * potential x / n +
        (4 * (480004 * queryConstant) * potential x / n +
          6 * (240001 * queryConstant) * (320 * potential x / n)) :=
      add_le_add hprimary (hsum.trans (add_le_add le_rfl hscale))
    _ = _ := by unfold augmentedCostConstant; ring

end MonoidProduct.ColoredInversion
