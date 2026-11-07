import MonoidProduct.Stock.RadiusSample
import MonoidProduct.Stock.ColoredChildren
import MonoidProduct.Stock.ColoredPrimaryDefs
import MonoidProduct.Stock.ColoredPreparationTools

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Physical auxiliary child samples

Each child sample is a genuine stopped full-record preparation. Its finite
readout is embedded into a common parent-sized label alphabet. Clipping the
scalar interpretation makes all possible labels safe, including labels of
zero probability, while leaving every actually sampled child value unchanged.
-/
namespace MonoidProduct.ColoredInversion
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open RadiusPreparation StochasticWeights
open scoped BigOperators

variable {V : Type} [Fintype V] [LinearOrder V] {n m : ℕ}

/-- A parent-sized sample label interpreted at a specified child length. -/
noncomputable def childSampleValue (m : ℕ) (o : Fin (n + 1)) : ℝ :=
  Real.sqrt (min o.val m : ℕ) / Real.sqrt (m : ℝ)

/-- All label values lie in the unit interval, even outside the actual support. -/
theorem childSampleValue_mem_unit (m : ℕ) (o : Fin (n + 1)) :
    0 ≤ childSampleValue m o ∧ childSampleValue m o ≤ 1 := by
  constructor
  · unfold childSampleValue; positivity
  · by_cases hm : m = 0
    · simp [childSampleValue, hm]
    · have hp : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hm)
      apply (div_le_one hp).mpr
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.min_le_right o.val m)

/-- Relabeling an authentic child readout leaves its scalar sample unchanged. -/
theorem childSampleValue_cast (hm : m ≤ n) (o : Fin (m + 1)) :
    childSampleValue m (Fin.castLE (Nat.succ_le_succ hm) o) = sampleValue o := by
  have ho : o.val ≤ m := by have := o.isLt; omega
  simp [childSampleValue, sampleValue, Nat.min_eq_left ho]

/-- Run a child sample through physical coordinates, with a deterministic zero
sample for an empty child. -/
noncomputable def sampleOn (hm : m ≤ n) (e : Fin m → Fin n) :
    Preparation (Fin n) (CRecord V) (Fin (n + 1)) :=
  if h : 0 < m then
    ((sample h).pullback e).relabel (Fin.castLE (Nat.succ_le_succ hm))
  else pure 0

/-- Exact expectation under the finite readout embedding. -/
theorem sampleOn_expectation (hm : m ≤ n) (hpos : 0 < m) (e : Fin m → Fin n)
    (x : CWord n V) (f : Fin (n + 1) → ℝ) :
    prepExpectation (sampleOn hm e) x f =
      ∑ o : Fin (m + 1), (sample hpos).prob (x ∘ e) o *
        f (Fin.castLE (Nat.succ_le_succ hm) o) := by
  rw [sampleOn, dif_pos hpos, prepExpectation_relabel]
  rfl

/-- The embedded sample has the same lower first moment as the physical child. -/
theorem sampleOn_mean_lower (hm : m ≤ n) (e : Fin m → Fin n) (x : CWord n V) :
    normalizedPotential (x ∘ e) ≤ prepExpectation (sampleOn hm e) x (childSampleValue m) := by
  by_cases hpos : 0 < m
  · rw [sampleOn_expectation hm hpos]
    simp_rw [childSampleValue_cast hm]
    exact sample_mean_lower (V := V) hpos (x ∘ e)
  · have hz : m = 0 := by omega
    subst m
    simp [normalizedPotential, sampleOn, prepExpectation_pure, childSampleValue]

/-- The embedded sample retains the small upward bias. -/
theorem sampleOn_mean_upper (hm : m ≤ n) (e : Fin m → Fin n) (x : CWord n V) :
    prepExpectation (sampleOn hm e) x (childSampleValue m) ≤
      (1 + epsilon) * normalizedPotential (x ∘ e) := by
  by_cases hpos : 0 < m
  · rw [sampleOn_expectation hm hpos]
    simp_rw [childSampleValue_cast hm]
    exact sample_mean_upper (V := V) hpos (x ∘ e)
  · have hz : m = 0 := by omega
    subst m
    simp [normalizedPotential, sampleOn, prepExpectation_pure, childSampleValue]

/-- The embedded sample retains its required second-moment estimate. -/
theorem sampleOn_second_moment (hm : m ≤ n) (e : Fin m → Fin n) (x : CWord n V) :
    prepExpectation (sampleOn hm e) x (fun o => childSampleValue m o ^ 2) ≤
      (1 + epsilon) * normalizedPotential (x ∘ e) := by
  by_cases hpos : 0 < m
  · rw [sampleOn_expectation hm hpos]
    simp_rw [childSampleValue_cast hm]
    exact sample_second_moment (V := V) hpos (x ∘ e)
  · have hz : m = 0 := by omega
    subst m
    simp [normalizedPotential, sampleOn, prepExpectation_pure, childSampleValue]

/-- Expected physical sample cost depends on the actual child's potential. -/
theorem sampleOn_cost (hm : m ≤ n) (e : Fin m → Fin n) (x : CWord n V) :
    (sampleOn hm e).cost x ≤ (480004 * queryConstant) * potential (x ∘ e) / m := by
  by_cases hpos : 0 < m
  · simpa [sampleOn, hpos, relabel, pullback] using sample_cost hpos (x ∘ e)
  · have hz : m = 0 := by omega
    subst m
    simp [sampleOn, Preparation.pure]

/-- Every child sample also has a uniform square-root cost bound. -/
theorem sampleOn_cap (hm : m ≤ n) (e : Fin m → Fin n) (x : CWord n V) :
    (sampleOn hm e).cost x ≤ (240001 * queryConstant) * Real.sqrt (m : ℝ) := by
  by_cases hpos : 0 < m
  · simpa [sampleOn, hpos, relabel, pullback] using sample_cap hpos (x ∘ e)
  · have hz : m = 0 := by omega
    subst m
    simp [sampleOn, Preparation.pure]

/-- Two preparations are sampled independently, retaining both labels. -/
def independentPair {I S A B : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Preparation I S A) (Q : Preparation I S B) : Preparation I S (A × B) :=
  P.bind fun a => Q.relabel fun b => (a, b)

/-- The physical product preparation has the product readout law. -/
theorem independentPair_prob {I S A B : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Preparation I S A) (Q : Preparation I S B) (x : I → S) (a : A) (b : B) :
    (independentPair P Q).prob x (a, b) = P.prob x a * Q.prob x b := by
  simp only [independentPair, bind_prob, relabel_prob, Prod.mk.injEq]
  simp_rw [ite_and]
  simp

/-- Independent sample costs add exactly. -/
theorem independentPair_cost {I S A B : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Preparation I S A) (Q : Preparation I S B) (x : I → S) :
    (independentPair P Q).cost x = P.cost x + Q.cost x := by
  simp only [independentPair, bind_cost, relabel, ← Finset.sum_mul, P.sum_prob, one_mul]

/-- First-coordinate expectations have the unchanged first marginal. -/
theorem independentPair_expectation_fst {I S A B : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Preparation I S A) (Q : Preparation I S B) (x : I → S) (f : A → ℝ) :
    prepExpectation (independentPair P Q) x (fun o => f o.1) = prepExpectation P x f := by
  simp only [prepExpectation, Fintype.sum_prod_type, independentPair_prob]
  simp_rw [mul_right_comm _ _ (f _), ← Finset.mul_sum, Q.sum_prob, mul_one]

/-- Second-coordinate expectations have the unchanged second marginal. -/
theorem independentPair_expectation_snd {I S A B : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Preparation I S A) (Q : Preparation I S B) (x : I → S) (f : B → ℝ) :
    prepExpectation (independentPair P Q) x (fun o => f o.2) = prepExpectation Q x f := by
  simp only [prepExpectation, Fintype.sum_prod_type, independentPair_prob, mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul, P.sum_prob, one_mul]

/-- Common finite auxiliary label alphabet for both children. -/
abbrev AuxLabel (n : ℕ) := Fin (n + 1) × Fin (n + 1)

/-- The auxiliary preparation for the two physical children of an erasure. -/
noncomputable def erasureSamples (l r : Fin (n + 1)) :
    Preparation (Fin n) (CRecord V) (AuxLabel n) :=
  independentPair
    (sampleOn (show l.val ≤ n by have := l.isLt; omega) (childLeftIndex l.val (by have := l.isLt; omega)))
    (sampleOn (Nat.sub_le n r.val) (childRightIndex r.val))

/-- Auxiliary sampling is skipped on terminal primary labels. -/
noncomputable def auxiliaryPreparation : PrimaryLabel n → Preparation (Fin n) (CRecord V) (AuxLabel n)
  | .erase _ l r => erasureSamples l r
  | _ => pure (0, 0)

/-- The two physical auxiliary sample costs are exactly additive. -/
theorem erasureSamples_cost (l r : Fin (n + 1)) (x : CWord n V) :
    (erasureSamples l r).cost x ≤ (480004 * queryConstant) *
      (potential (childLeftWord l.val (by have := l.isLt; omega) x) / l.val +
        potential (childRightWord r.val x) / ((n - r.val : ℕ) : ℝ)) := by
  rw [erasureSamples, independentPair_cost]
  have hL := sampleOn_cost (show l.val ≤ n by have := l.isLt; omega)
    (childLeftIndex l.val (by have := l.isLt; omega)) x
  have hR := sampleOn_cost (Nat.sub_le n r.val) (childRightIndex r.val) x
  dsimp [childLeftWord, childRightWord]
  calc
    _ ≤ _ := add_le_add hL hR
    _ = _ := by ring

/-- A uniform physical-size bound applies even when the erasure label is invalid. -/
theorem erasureSamples_cap (l r : Fin (n + 1)) (x : CWord n V) :
    (erasureSamples l r).cost x ≤ 2 * (240001 * queryConstant) * Real.sqrt (n : ℝ) := by
  rw [erasureSamples, independentPair_cost]
  have hL := sampleOn_cap (show l.val ≤ n by have := l.isLt; omega)
    (childLeftIndex l.val (by have := l.isLt; omega)) x
  have hR := sampleOn_cap (Nat.sub_le n r.val) (childRightIndex r.val) x
  have hc : 0 ≤ 240001 * queryConstant := by exact mul_nonneg (by norm_num) queryConstant_pos.le
  have hsL := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (show (l.val : ℝ) ≤ n by exact_mod_cast (show l.val ≤ n by have := l.isLt; omega))) hc
  have hsR := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (show ((n - r.val : ℕ) : ℝ) ≤ n by exact_mod_cast Nat.sub_le n r.val)) hc
  linarith

end MonoidProduct.ColoredInversion
