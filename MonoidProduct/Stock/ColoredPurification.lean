import MonoidProduct.Stock.ColoredAugmentedPreparation
import MonoidProduct.Stock.PreparationOutput
import MonoidProduct.Stock.ColoredFamilyConstruction

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Exact purification of the concrete augmented band preparation

This is the inputwise state-conversion step, with no recursive error budget.
The retained primary law may change, but conditional auxiliary distributions
are preserved exactly. All preparation and validity costs are discharged for
the concrete physical query procedures.
-/
namespace MonoidProduct.ColoredInversion
open Matrix QuantumQueryComplexity
open MonoidProduct.Infix MonoidProduct.Infix.Purification
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open scoped Matrix BigOperators

variable {V : Type} [Fintype V] [LinearOrder V] {n : ℕ}

/-- Constant inputwise load of the purified local preparation. -/
noncomputable def localCostConstant : ℝ := 2 * (2 * augmentedCostConstant + 4096 * 320)

/-- The primary preparation's exact valid-label mass. -/
noncomputable def primaryValidMass (hn : 16 < n) (x : CWord n V) : ℝ :=
  prepExpectation (primaryPreparation hn) x (fun p => if primaryValid x p then 1 else 0)

/-- Its mass is bounded away from zero on every input. -/
theorem primaryValidMass_pos (hn : 16 < n) (x : CWord n V) : 0 < primaryValidMass hn x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 97 / 100) (primaryPreparation_valid_mass hn x)

/-- Exact finite Gram data supplied by the concrete preparation and purifier. -/
structure ColoredSeparatorData (n : ℕ) (V : Type) [Fintype V] [LinearOrder V] where
  /-- Purified, mutually orthogonal first-label state kernels. -/
  mass : AugmentedLabel n → Matrix (CWord n V) (CWord n V) ℝ
  /-- Query Gram factoring the complement of the purified state kernel. -/
  prep : Matrix (GramIdxOn (CWord n V) (Fin n)) (GramIdxOn (CWord n V) (Fin n)) ℝ
  /-- Each label kernel is positive semidefinite. -/
  mass_psd : ∀ o, (mass o).PosSemidef
  /-- The preparation query kernel is positive semidefinite. -/
  prep_psd : prep.PosSemidef
  /-- Purified states are unit states. -/
  normalized : ∀ x, ∑ o, mass o x x = 1
  /-- Nonzero common overlap requires exact primary validity on both inputs. -/
  supported : ∀ o x y, mass o x y ≠ 0 → PrimaryValid x o.1 ∧ PrimaryValid y o.1
  /-- Exact state-conversion identity. -/
  prep_factor : ∀ x y, gramROn id prep x y = 1 - ∑ o, mass o x y
  /-- The local load is charged to the actual compatible-prefix potential. -/
  prep_load : ∀ b x, gramCostOn prep b x ≤ localCostConstant * potential x / n
  /-- The conditioned primary distribution, allowed to depend on the input. -/
  primaryWeight : CWord n V → PrimaryLabel n → ℝ
  /-- Conditioned primary weights are nonnegative. -/
  primaryWeight_nonneg : ∀ x p, 0 ≤ primaryWeight x p
  /-- Conditioned primary weights sum to one. -/
  primaryWeight_sum : ∀ x, ∑ p, primaryWeight x p = 1
  /-- A positive conditioned primary weight implies exact validity. -/
  primaryWeight_valid : ∀ x p, 0 < primaryWeight x p → PrimaryValid x p
  /-- Purification leaves each fixed primary outcome's auxiliary law unchanged. -/
  conditional : ∀ x p a, mass (p, a) x x = primaryWeight x p * (auxiliaryPreparation p).prob x a

/-- The fully concrete band preparation and exact label verifiers construct
all local Gram data, including the unchanged conditional auxiliary law. -/
theorem coloredSeparatorData_exists (hn : 16 < n) : Nonempty (ColoredSeparatorData n V) := by
  classical
  let P := augmentedPreparation (V := V) hn
  let v : AugmentedLabel n → CWord n V → Bool := fun o x => augmentedValid x o
  choose Q hQ hQR hQS using fun o => Stock.PreparationOutput.exists_validityGram
    (v o) (hasDual_augmentedValid (V := V) o)
  have hdata := P.gram_data
  have hnorm := hdata.2.2.1
  have hvdiag (x : CWord n V) : labelGram P.labelKernel v true x x = primaryValidMass hn x := by
    calc
      _ = prepExpectation P x (fun o => if augmentedValid x o then 1 else 0) := by
        simp only [labelGram, Matrix.sum_apply, restrictKernel, Matrix.of_apply, and_self,
          Preparation.labelKernel_diag, prepExpectation, v]
        apply Finset.sum_congr rfl
        intro o _
        split_ifs <;> simp
      _ = _ := augmentedPreparation_primary_expectation hn x
        (fun p => if primaryValid x p then 1 else 0)
  have hsuccess (x : CWord n V) : (1 / 2 : ℝ) ≤ labelGram P.labelKernel v true x x := by
    rw [hvdiag]
    exact (by norm_num : (1 / 2 : ℝ) ≤ 97 / 100).trans (primaryPreparation_valid_mass hn x)
  have hbad (x : CWord n V) : labelGram P.labelKernel v false x x < 1 := by
    have he := labelGram_diag_add P.labelKernel v x
    rw [hnorm x] at he
    linarith [hsuccess x]
  obtain ⟨_, hunit, H, hH, hHR, hHS⟩ := purify_labels id v
    hdata.1 hdata.2.1 hQ (by norm_num : (0 : ℝ) < 1 / 2) hnorm hsuccess
    hdata.2.2.2.1 hdata.2.2.2.2 hQR (fun o b x => hQS o b x)
  let w (x : CWord n V) (p : PrimaryLabel n) : ℝ :=
    if primaryValid x p then (primaryPreparation hn).prob x p / primaryValidMass hn x else 0
  have hcond (x : CWord n V) (p : PrimaryLabel n) (a : AuxLabel n) :
      purifiedLabel P.labelKernel v (p, a) x x = w x p * (auxiliaryPreparation p).prob x a := by
    rw [purifiedLabel_diag P.labelKernel v hnorm, Preparation.labelKernel_diag, hvdiag]
    dsimp only [P, v, augmentedValid, w]
    rw [augmentedPreparation_prob]
    by_cases hv : primaryValid x p = true
    · simp only [hv, ite_true]; ring
    · simp [hv]
  have hws (x : CWord n V) : ∑ p, w x p = 1 := by
    have he := congrFun₂ (sum_purifiedLabel P.labelKernel v) x x
    rw [hunit x] at he
    simp only [Matrix.sum_apply] at he
    rw [Fintype.sum_prod_type] at he
    simp_rw [hcond, ← Finset.mul_sum, Preparation.sum_prob, mul_one] at he
    exact he
  refine ⟨{
    mass := purifiedLabel P.labelKernel v
    prep := H
    mass_psd := purifiedLabel_posSemidef hdata.2.1 v hbad
    prep_psd := hH
    normalized := ?_
    supported := ?_
    prep_factor := ?_
    prep_load := ?_
    primaryWeight := w
    primaryWeight_nonneg := ?_
    primaryWeight_sum := hws
    primaryWeight_valid := ?_
    conditional := hcond
  }⟩
  · intro x
    have he := congrFun₂ (sum_purifiedLabel P.labelKernel v) x x
    simpa only [Matrix.sum_apply, hunit x] using he
  · intro o x y hne
    constructor
    · by_contra hx
      apply hne
      exact purifiedLabel_invalid P.labelKernel v o x y (by simp [v, augmentedValid, primaryValid, hx])
    · by_contra hy
      apply hne
      simp [purifiedLabel, restrictKernel, Matrix.hadamard_apply, v, augmentedValid, primaryValid, hy]
  · intro x y
    rw [hHR]
    have he := congrFun₂ (sum_purifiedLabel P.labelKernel v) x y
    simpa only [Matrix.sum_apply] using congrArg (fun z : ℝ => 1 - z) he.symm
  · intro b x
    apply (hHS b x).trans
    simp only [Preparation.labelKernel_diag]
    have hP := augmentedPreparation_cost hn x
    have hV := augmentedPreparation_verifier_cost hn x
    change (2 * (augmentedPreparation hn).cost x +
      prepExpectation (augmentedPreparation hn) x (fun o => 4096 * primaryVerifierScale o.1)) / (1 / 2) ≤ _
    calc
      _ ≤ (2 * (augmentedCostConstant * potential x / n) +
          (4096 * 320) * potential x / n) / (1 / 2) :=
        div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hP (by norm_num)) hV) (by norm_num)
      _ = _ := by unfold localCostConstant; ring
  · intro x p
    unfold w
    split_ifs
    · exact div_nonneg (Preparation.prob_nonneg _ _ _) (primaryValidMass_pos hn x).le
    · exact le_rfl
  · intro x p hp
    by_contra hv
    simp [w, primaryValid, hv] at hp

/-- Any uniform per-primary expected continuation bound survives purification,
even though purification changes the primary distribution. -/
theorem ColoredSeparatorData.continuation_average (D : ColoredSeparatorData n V)
    (F : AugmentedLabel n → ColoredFamily n V) (x : CWord n V) (c : ℝ)
    (hc : ∀ p, PrimaryValid x p →
      prepExpectation (auxiliaryPreparation p) x (fun a => (F (p, a)).load x) ≤ c) :
    (∑ o, D.mass o x x * (F o).load x) ≤ c := by
  rw [Fintype.sum_prod_type]
  simp_rw [D.conditional, mul_assoc, ← Finset.mul_sum]
  calc
    _ ≤ ∑ p, D.primaryWeight x p * c := by
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : D.primaryWeight x p = 0
      · simp [hp]
      · exact mul_le_mul_of_nonneg_left
          (hc p (D.primaryWeight_valid x p
            (lt_of_le_of_ne (D.primaryWeight_nonneg x p) (Ne.symm hp)))) (D.primaryWeight_nonneg x p)
    _ = c := by rw [← Finset.sum_mul, D.primaryWeight_sum, one_mul]

end MonoidProduct.ColoredInversion
