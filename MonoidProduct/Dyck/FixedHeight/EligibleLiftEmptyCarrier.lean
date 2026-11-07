import MonoidProduct.Dyck.FixedHeight.EligibleLiftMeasured
import MonoidProduct.Dyck.FixedHeight.EligibleOneSamplerChargeZero

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Zero-query exact raw data for a publicly empty local carrier

This also handles empty or reversed windows. No reciprocal carrier scale,
physical query, or positive-event witness is introduced in this case.
-/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped

/-- Empty public carriers make every exact final validity predicate constant:
EMPTY is valid and every nonterminal or positive terminal is invalid. -/
theorem lift_valid_carrier_zero {n q : ℕ} {J : Window} {S : PublicMask}
    (hk : carrierSize J S = 0) (x : M2Word n) (o : EligibleLiftOutput n) :
    o.Valid q J S x ↔ o = .empty := by
  have hs : liftCount q J S x = 0 := by
    have h := liftCount_le_carrierSize (q := q) J S x
    omega
  constructor
  · intro hv
    exact lift_valid_of_source_zero hv hs
  · intro ho
    subst o
    exact hs

/-- The publicly empty local problem has actual pure-EMPTY preparation,
zero total validity factors and zero load for arbitrary eligible-lift budgets. -/
noncomputable def EligibleLiftRawData.emptyCarrier {n q : ℕ} {J : Window} {S : PublicMask}
    (Q : EligibleLiftParameters) (hk : carrierSize J S = 0) :
    EligibleLiftRawData n q J S Q := by
  classical
  apply EligibleLiftRawData.ofPreparation Q (Preparation.pure .empty)
    (fun _ => 0) (fun _ => Matrix.PosSemidef.zero) ?_
    (fun _ _ => 0) ?_ ?_ ?_
  · intro o x y
    have hx := lift_valid_carrier_zero (q := q) hk x o
    have hy := lift_valid_carrier_zero (q := q) hk y o
    have he : liftValidity q J S o x = liftValidity q J S o y := by
      simp only [liftValidity, hx, hy]
    simp [gramROn_apply, he]
  · intro o side x
    simp [gramCostOn]
  · intro x
    have hv : (EligibleLiftOutput.empty (n := n)).Valid q J S x :=
      (lift_valid_carrier_zero hk x .empty).mpr rfl
    have h := prepEventMass_ge_label (Preparation.pure (.empty : EligibleLiftOutput n)) x
      (fun o => o.Valid q J S x) .empty hv
    simp only [Preparation.pure_prob, ite_true] at h
    linarith
  · intro x
    have hg := (prepEventMass_bounds (Preparation.pure (.empty : EligibleLiftOutput n)) x
      (fun o => o.Valid q J S x ∧ EligibleLiftProgress q Q.M J S x o)).1
    have h0 := Q.scale_nonneg q J S x
    rw [EligibleOneIsolation.preparationCharge_pure]
    exact mul_nonneg (mul_nonneg (mul_nonneg hg Q.preparation_nonneg) h0)
      (countEnvelope_pos Q.ε _).le

end MonoidProduct.FixedHeight
