import MonoidProduct.Dyck.M2.EligibleThresholdDetectorMixture
import MonoidProduct.Dyck.M2.EligibleProbabilityTools

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Fresh stratified mixtures with arbitrary finite output labels -/
namespace MonoidProduct.M2
open MonoidProduct.Infix.CappedQueryStopped

/-- Sample a fresh independent stratified mask, retain its history, then run its finite preparation. -/
noncomputable def stratifiedPreparation {k b n : ℕ} {O : Type} [Fintype O] [DecidableEq O]
    (hb : 0 < b) (P : StratifiedMask k b → Preparation (Fin n) LazyLetter O) :
    Preparation (Fin n) LazyLetter O :=
  Preparation.mixture (fun _ => (Fintype.card (StratifiedMask k b) : ℝ)⁻¹)
    (fun _ => by positivity) (stratifiedUniform_sum hb) P

/-- The fresh preparation keeps the exact unconditional mask-average output distribution. -/
theorem stratifiedPreparation_prob {k b n : ℕ} {O : Type} [Fintype O] [DecidableEq O]
    (hb : 0 < b) (P : StratifiedMask k b → Preparation (Fin n) LazyLetter O)
    (x : M2Word n) (o : O) :
    (stratifiedPreparation hb P).prob x o = stratifiedAverage (fun σ => (P σ).prob x o) := by
  rw [stratifiedPreparation, Preparation.mixture_prob]
  rw [stratifiedAverage, Fintype.expect_eq_sum_div_card, ← Finset.mul_sum]
  ring

/-- The actual expected query cost is the unconditional average, including failed masks. -/
theorem stratifiedPreparation_cost {k b n : ℕ} {O : Type} [Fintype O] [DecidableEq O]
    (hb : 0 < b) (P : StratifiedMask k b → Preparation (Fin n) LazyLetter O) (x : M2Word n) :
    (stratifiedPreparation hb P).cost x = stratifiedAverage (fun σ => (P σ).cost x) := by
  rw [stratifiedPreparation, Preparation.mixture_cost]
  rw [stratifiedAverage, Fintype.expect_eq_sum_div_card, ← Finset.mul_sum]
  ring

/-- Every finite output event obeys the same unconditional averaging identity. -/
theorem stratifiedPreparation_event {k b n : ℕ} {O : Type} [Fintype O] [DecidableEq O]
    (hb : 0 < b) (P : StratifiedMask k b → Preparation (Fin n) LazyLetter O)
    (x : M2Word n) (E : O → Prop) :
    prepEventMass (stratifiedPreparation hb P) x E =
      stratifiedAverage (fun σ => prepEventMass (P σ) x E) := by
  classical
  unfold prepEventMass
  rw [stratifiedAverage_sum]
  apply Finset.sum_congr rfl
  intro o _
  by_cases ho : E o
  · simp only [ite_eq_left ho, stratifiedPreparation_prob]
  · simp only [ite_eq_right ho, stratifiedAverage_const hb]

end MonoidProduct.M2
