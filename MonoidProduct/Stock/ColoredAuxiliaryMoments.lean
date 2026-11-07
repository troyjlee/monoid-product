import MonoidProduct.Stock.ColoredAuxiliary
import MonoidProduct.Stock.ColoredContinuationSaving

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! First and second moments of the concrete physical auxiliary samples, in
exactly the coordinates used by the stochastic continuation theorem. -/
namespace MonoidProduct.ColoredInversion
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open RadiusPreparation StochasticWeights

variable {V : Type} [Fintype V] [LinearOrder V] {n : ℕ}

/-- Both actual scalar samples, in prefix-then-suffix order. -/
noncomputable def erasureSampleVector (l r : Fin (n + 1)) (a : AuxLabel n) : Fin 2 → ℝ :=
  ![childSampleValue l.val a.1, childSampleValue (n - r.val) a.2]

/-- All auxiliary readouts yield two admissible unit-interval scalar values. -/
theorem erasureSampleVector_mem_unit (l r : Fin (n + 1)) (a : AuxLabel n) (i : Fin 2) :
    0 ≤ erasureSampleVector l r a i ∧ erasureSampleVector l r a i ≤ 1 := by
  fin_cases i <;> exact childSampleValue_mem_unit _ _

/-- Exact prefix marginal for arbitrary scalar functions. -/
theorem erasureSamples_expectation_left (l r : Fin (n + 1)) (x : CWord n V)
    (f : Fin (n + 1) → ℝ) :
    prepExpectation (erasureSamples l r) x (fun a => f a.1) =
      prepExpectation (sampleOn (show l.val ≤ n by have := l.isLt; omega)
        (childLeftIndex l.val (by have := l.isLt; omega))) x f :=
  independentPair_expectation_fst _ _ x f

/-- Exact suffix marginal for arbitrary scalar functions. -/
theorem erasureSamples_expectation_right (l r : Fin (n + 1)) (x : CWord n V)
    (f : Fin (n + 1) → ℝ) :
    prepExpectation (erasureSamples l r) x (fun a => f a.2) =
      prepExpectation (sampleOn (Nat.sub_le n r.val) (childRightIndex r.val)) x f :=
  independentPair_expectation_snd _ _ x f

/-- Normalized physical potential agrees with the actual prefix child. -/
theorem erasureF_left (l r : Fin (n + 1)) (x : CWord n V) :
    physicalF (erasureRealLengths l r) (erasurePotentials x l r) 0 =
      normalizedPotential (childLeftWord l.val (by have := l.isLt; omega) x) := by
  rw [childLeftWord_eq_subword]
  simp [physicalF, erasureRealLengths, erasureLengths, erasurePotentials, normalizedPotential]

/-- Normalized physical potential agrees with the actual suffix child. -/
theorem erasureF_right (l r : Fin (n + 1)) (x : CWord n V) :
    physicalF (erasureRealLengths l r) (erasurePotentials x l r) 1 =
      normalizedPotential (childRightWord r.val x) := by
  rw [childRightWord_eq_subword]
  simp [physicalF, erasureRealLengths, erasureLengths, erasurePotentials, normalizedPotential]

/-- Each exact actual sample marginal has the required lower and upper mean. -/
theorem erasureSamples_mean (l r : Fin (n + 1)) (x : CWord n V) (i : Fin 2) :
    physicalF (erasureRealLengths l r) (erasurePotentials x l r) i ≤
      expect ((erasureSamples l r).prob x) (fun a => erasureSampleVector l r a i) ∧
    expect ((erasureSamples l r).prob x) (fun a => erasureSampleVector l r a i) ≤
      (1 + epsilon) * physicalF (erasureRealLengths l r) (erasurePotentials x l r) i := by
  fin_cases i
  · simp only [Fin.zero_eta, erasureF_left]
    change normalizedPotential (childLeftWord l.val (by have := l.isLt; omega) x) ≤
        prepExpectation (erasureSamples l r) x (fun a => childSampleValue l.val a.1) ∧
      prepExpectation (erasureSamples l r) x (fun a => childSampleValue l.val a.1) ≤ _
    rw [erasureSamples_expectation_left l r x (childSampleValue l.val)]
    exact ⟨sampleOn_mean_lower _ _ _, sampleOn_mean_upper _ _ _⟩
  · simp only [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, erasureF_right]
    change normalizedPotential (childRightWord r.val x) ≤
        prepExpectation (erasureSamples l r) x (fun a => childSampleValue (n-r.val) a.2) ∧
      prepExpectation (erasureSamples l r) x (fun a => childSampleValue (n-r.val) a.2) ≤ _
    rw [erasureSamples_expectation_right l r x (childSampleValue (n-r.val))]
    exact ⟨sampleOn_mean_lower _ _ _, sampleOn_mean_upper _ _ _⟩

/-- Each concrete auxiliary marginal has the required second-moment estimate. -/
theorem erasureSamples_second_moment (l r : Fin (n + 1)) (x : CWord n V) (i : Fin 2) :
    expect ((erasureSamples l r).prob x) (fun a => erasureSampleVector l r a i ^ 2) ≤
      (1 + epsilon) * physicalF (erasureRealLengths l r) (erasurePotentials x l r) i := by
  fin_cases i
  · simp only [Fin.zero_eta, erasureF_left]
    change prepExpectation (erasureSamples l r) x (fun a => childSampleValue l.val a.1 ^ 2) ≤ _
    rw [erasureSamples_expectation_left l r x (fun o => childSampleValue l.val o ^ 2)]
    exact sampleOn_second_moment _ _ _
  · simp only [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, erasureF_right]
    change prepExpectation (erasureSamples l r) x (fun a => childSampleValue (n-r.val) a.2 ^ 2) ≤ _
    rw [erasureSamples_expectation_right l r x (fun o => childSampleValue (n-r.val) o ^ 2)]
    exact sampleOn_second_moment _ _ _

end MonoidProduct.ColoredInversion
