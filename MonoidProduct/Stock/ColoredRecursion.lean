import MonoidProduct.Stock.ColoredPurification
import MonoidProduct.Stock.ColoredContinuationFamily

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Unconditional physical-length induction for colored inversion

Every local preparation and auxiliary distribution is the concrete one proved
in the preceding modules. Child factors are constructed by strong induction;
no recursive adversary bound is assumed. The output is a single exact Boolean
dual, so native quantum extraction is applied only after the induction closes.
-/
namespace MonoidProduct.ColoredInversion
open Matrix QuantumQueryComplexity
open MonoidProduct.Infix MonoidProduct.Infix.Purification
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open scoped Matrix BigOperators

variable {V : Type} [Fintype V] [LinearOrder V] {n : ℕ}

/-- A terminal label carries no continuation vectors. -/
abbrev zeroColoredFamily (n : ℕ) (V : Type) : ColoredFamily n V :=
  ⟨Empty, inferInstance, fun _ _ a => nomatch a⟩

/-- A terminal family has exactly zero load on every input. -/
@[simp] theorem zeroColoredFamily_load (x : CWord n V) : (zeroColoredFamily n V).load x = 0 := by
  simp [zeroColoredFamily, ColoredFamily.load]

/-- A primary label common to opposite answers must be an erasure, because
terminal labels certify their respective answers exactly. -/
theorem common_valid_primary_erasure (p : PrimaryLabel n) (x y : CWord n V)
    (hx : CIP n x = true) (hy : CIP n y = false)
    (hxv : PrimaryValid x p) (hyv : PrimaryValid y p) :
    ∃ q l r, p = PrimaryLabel.erase q l r := by
  cases p with
  | pair i j =>
      have hy' : CIP n y = true := (cip_eq_true y).mpr ⟨i, j, hyv⟩
      simp [hy] at hy'
  | zero =>
      obtain ⟨i, j, hij⟩ := (cip_eq_true x).mp hx
      exact False.elim (hxv.no_inversion ⟨i, by simp [i.isLt], j, by simp [j.isLt], hij⟩)
  | fail => exact False.elim hxv
  | erase q l r => exact ⟨q, l, r, rfl⟩

/-- A valid erasure has strictly smaller prefix and suffix children. -/
theorem valid_erasure_children_lt (x : CWord n V) (p : Fin n) (l r : Fin (n + 1))
    (h : PrimaryValid x (.erase p l r)) : l.val < n ∧ n - r.val < n := by
  have hl := h.2.1
  have hr := h.2.2.1
  have hp := p.isLt
  omega

/-- The concrete continuation family at every full label. Unsupported labels
that would not decrease length are assigned zero rather than recursed into. -/
noncomputable def coloredContinuationFamily (child : ∀ m, m < n → ColoredFamily m V)
    (o : AugmentedLabel n) : ColoredFamily n V :=
  match o.1 with
  | .erase _ l r =>
      if h : l.val < n ∧ n - r.val < n then
        weightedErasureFamily l r o.2 (child l.val h.1) (child (n-r.val) h.2)
      else zeroColoredFamily n V
  | _ => zeroColoredFamily n V

/-- The explicit recursive continuation factors the remaining overlap on each
shared valid label of an opposite-answer pair. -/
theorem coloredContinuationFamily_constraint (D : ColoredSeparatorData n V)
    (child : ∀ m, m < n → ColoredFamily m V)
    (hchild : ∀ m hm, (child m hm).Feasible) (o : AugmentedLabel n)
    (x y : CWord n V) (hx : CIP n x = true) (hy : CIP n y = false)
    (hxy : D.mass o x y ≠ 0) :
    gramROn id (coloredContinuationFamily child o).gram x y = 1 := by
  obtain ⟨hxv, hyv⟩ := D.supported o x y hxy
  rcases o with ⟨label, a⟩
  obtain ⟨p, l, r, he⟩ := common_valid_primary_erasure label x y hx hy hxv hyv
  subst label
  have hh := valid_erasure_children_lt x p l r hxv
  dsimp only [coloredContinuationFamily]
  rw [dif_pos hh, ColoredFamily.gramROn]
  exact weightedErasureFamily_constraint p l r a (hchild _ _) (hchild _ _) hxv hyv hx hy

/-- The actual conditional auxiliary distribution saves the required amount
for every valid primary outcome, using the inductively built child profiles. -/
theorem coloredContinuationFamily_expected_load {B : ℝ} (hB : 0 ≤ B) (hn : 0 < n)
    (child : ∀ m, m < n → ColoredFamily m V)
    (hchild : ∀ m hm z, (child m hm).load z ≤ profile B z)
    (x : CWord n V) (p : PrimaryLabel n) (hp : PrimaryValid x p) :
    prepExpectation (auxiliaryPreparation p) x
      (fun a => (coloredContinuationFamily child (p, a)).load x) ≤
      profile B x - B * potential x / n / 10 := by
  cases p with
  | erase p l r =>
      have hh := valid_erasure_children_lt x p l r hp
      simpa only [coloredContinuationFamily, dif_pos hh, auxiliaryPreparation] using
        weightedErasureFamily_expected_load hB hn x p l r hp
          (child l.val hh.1) (child (n-r.val) hh.2) (hchild _ _ _) (hchild _ _ _)
  | pair i j =>
      simp only [coloredContinuationFamily, zeroColoredFamily_load,
        prepExpectation, mul_zero, Finset.sum_const_zero]
      exact terminal_profile_saving hB hn x
  | zero =>
      simp only [coloredContinuationFamily, zeroColoredFamily_load,
        prepExpectation, mul_zero, Finset.sum_const_zero]
      exact terminal_profile_saving hB hn x
  | fail => exact False.elim hp

/-- The exact finite parent query Gram is the local preparation plus its
purified labelwise child contributions. -/
noncomputable def coloredStepGram (D : ColoredSeparatorData n V)
    (child : ∀ m, m < n → ColoredFamily m V) :
    Matrix (GramIdxOn (CWord n V) (Fin n)) (GramIdxOn (CWord n V) (Fin n)) ℝ :=
  correctedGram D.prep D.mass (fun o => (coloredContinuationFamily child o).gram)

/-- The parent is an actual positive-semidefinite finite query Gram. -/
theorem coloredStepGram_posSemidef (D : ColoredSeparatorData n V)
    (child : ∀ m, m < n → ColoredFamily m V) : (coloredStepGram D child).PosSemidef :=
  correctedGram_posSemidef D.prep_psd D.mass_psd (fun _ => ColoredFamily.gram_posSemidef _)

/-- Shared-weight cancellation gives the exact parent adversary identity. -/
theorem coloredStepGram_constraint (D : ColoredSeparatorData n V)
    (child : ∀ m, m < n → ColoredFamily m V)
    (hchild : ∀ m hm, (child m hm).Feasible) :
    ∀ x y, CIP n x = true → CIP n y = false → gramROn id (coloredStepGram D child) x y = 1 :=
  separator_assembly_factor (CIP n) D.prep_factor
    (coloredContinuationFamily_constraint D child hchild)

/-- The local preparation charge is absorbed by the uniform continuation saving. -/
theorem coloredStepGram_load {B : ℝ} (hB : 0 ≤ B) (hbudget : 10 * localCostConstant ≤ B)
    (hn : 0 < n) (D : ColoredSeparatorData n V)
    (child : ∀ m, m < n → ColoredFamily m V)
    (hchild : ∀ m hm z, (child m hm).load z ≤ profile B z) (b : Bool) (x : CWord n V) :
    gramCostOn (coloredStepGram D child) b x ≤ profile B x := by
  rw [coloredStepGram, separator_assembly_load]
  simp only [ColoredFamily.gramCostOn]
  have hcont := D.continuation_average (coloredContinuationFamily child) x
    (profile B x - B * potential x / n / 10)
    (coloredContinuationFamily_expected_load hB hn child hchild x)
  have hp : 0 ≤ potential x / n := div_nonneg (intervalPotential_nonneg _ _ _) (Nat.cast_nonneg _)
  have hpay : localCostConstant * potential x / n ≤ B * potential x / n / 10 := by
    have hh := mul_le_mul_of_nonneg_right hbudget hp
    nlinarith [show localCostConstant * potential x / n = localCostConstant * (potential x / n) by ring,
      show B * potential x / n / 10 = B * (potential x / n) / 10 by ring]
  exact (add_le_add (D.prep_load b x) hcont).trans (by linarith)

/-- Strong induction on physical length constructs the complete inputwise
profile family. Its only numeric assumptions choose a sufficiently large
absolute coefficient; all algorithmic and combinatorial obligations are proved. -/
theorem coloredFamily_profile_exists (B : ℝ) (hB : 1 ≤ B)
    (hbudget : 10 * localCostConstant ≤ B) (n : ℕ) :
    ∃ F : ColoredFamily n V, F.Feasible ∧ ∀ x, F.load x ≤ profile B x := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n ≤ 16
      · obtain ⟨F, hF, hcost⟩ := exists_readAllColoredFamily (V := V) n
        exact ⟨F, hF, fun x => (hcost x).trans (profile_base_case B hB x hn)⟩
      · have hn' : 16 < n := by omega
        choose child hfeas hload using fun m hm => ih m hm
        obtain ⟨D⟩ := coloredSeparatorData_exists (V := V) hn'
        obtain ⟨F, hF, hcost⟩ := exists_coloredFamily_of_gram
          (coloredStepGram_posSemidef D child) (coloredStepGram_constraint D child hfeas)
        refine ⟨F, hF, fun x => ?_⟩
        rw [hcost]
        split_ifs <;> exact coloredStepGram_load (by linarith) hbudget (by omega) D child hload _ x

/-- A concrete absolute coefficient closes every local budget. -/
noncomputable def coloredProfileConstant : ℝ := 10 * localCostConstant + 1

/-- The profile coefficient is at least one. -/
theorem coloredProfileConstant_ge_one : 1 ≤ coloredProfileConstant := by
  unfold coloredProfileConstant localCostConstant augmentedCostConstant RadiusPreparation.queryConstant
    uniformExtractionConstant
  norm_num

/-- The concrete coefficient pays for every purified local preparation. -/
theorem coloredProfileConstant_budget : 10 * localCostConstant ≤ coloredProfileConstant := by
  unfold coloredProfileConstant
  linarith

/-- Uniform absolute square-root dual coefficient, independent of alphabet and precision. -/
noncomputable def coloredSqrtConstant : ℝ := 10000 * coloredProfileConstant

/-- The constructed colored-inversion dual has an unconditional square-root
bound on every finite totally ordered value alphabet, including empty inputs. -/
theorem hasDual_CIP_sqrt (n : ℕ) :
    HasDual (CIP n (V := V)) (coloredSqrtConstant * Real.sqrt (n : ℝ)) := by
  obtain ⟨F, hF, hload⟩ := coloredFamily_profile_exists (V := V) coloredProfileConstant
    coloredProfileConstant_ge_one coloredProfileConstant_budget n
  apply F.hasDual hF
  · unfold coloredSqrtConstant
    have hc : 0 ≤ coloredProfileConstant := le_trans (by norm_num) coloredProfileConstant_ge_one
    positivity
  · intro x
    exact (hload x).trans ((profile_bounds coloredProfileConstant
      (le_trans (by norm_num) coloredProfileConstant_ge_one) x).2)

end MonoidProduct.ColoredInversion
