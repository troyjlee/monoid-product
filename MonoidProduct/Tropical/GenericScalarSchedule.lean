import MonoidProduct.Tropical.GenericScalarFactors
import MonoidProduct.Tropical.FiniteThresholdBottom
import MonoidProduct.Stock.OptimizationSchedule

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Native query schedules for arbitrary-width optimization

These bounds use actual extracted native calls and linear-depth amplification.
The coefficients depend only on the semantic input costs,
independently of the finite input alphabet.
-/
namespace MonoidProduct.Tropical.GenericScalar
open QuantumQueryComplexity MonoidProduct.Stock.Chan MonoidProduct.Stock.Optimization

variable {k : ℕ} (F : Factors k)
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]

/-- Threshold coefficient on arbitrary physical coordinate maps, including
repeated reads. The factor two is shared-input coordinate composition. -/
noncomputable def thresholdConstant : ℝ :=
  2 * F.realConstant

/-- The actual threshold coefficient is nonnegative. -/
theorem thresholdConstant_nonneg : 0 ≤ thresholdConstant F :=
  mul_nonneg (by norm_num) F.real_nonneg

/-- Native incumbent decisions are available for every tropical value,
including bottom, on the unchanged physical oracle and arbitrary child maps. -/
theorem mapped_threshold_hasDual {letter : S → TMat (k + 3)}
    (hL : ∀ a, IsPure (letter a)) {m : ℕ} (e : Fin m → I) (t : Trop) :
    HasDual (fun x : I → S => decide (t < linProd letter m (fun i => x (e i)) 0 (Fin.last (k + 2))))
      (thresholdConstant F * Real.sqrt m) := by
  classical
  have h := ((tropical_test F hL m t).weighted_const
    (c₀ := 2) (by norm_num)).composeShared (fun _ => by norm_num)
    (fun i => hasDual_ofCoord (e i) (id : S → S))
  convert h using 1 <;> try rfl
  unfold thresholdConstant
  ring

/-- An amplified genuine native test for strict improvement over any incumbent. -/
theorem exists_test_call {letter : S → TMat (k + 3)} (hL : ∀ a, IsPure (letter a))
    {m : ℕ} (e : Fin m → I) (t : Trop) (amp : ℕ) :
    ∃ T : Call I S Bool,
      (T.cap : ℝ) ≤ (8 * (amp + 1) : ℕ) * uniformExtractionConstant *
        (1 + thresholdConstant F * Real.sqrt m) ∧
      ∀ x, (IdealCall.deterministic T (fun x =>
        decide (t < linProd letter m (fun i => x (e i)) 0 (Fin.last (k + 2))))).error x ≤
          (1 / 8 : ℝ) ^ (amp + 1) :=
  Call.exists_amplified_of_hasDual (mapped_threshold_hasDual F hL e t)
    (mul_nonneg (thresholdConstant_nonneg F) (Real.sqrt_nonneg _)) amp

/-- Linear-depth cap coefficient for a primitive with square-root dual cost C. -/
noncomputable def nativeCapCoefficient (C : ℝ) : ℝ :=
  64 * uniformExtractionConstant * (1 + C)

/-- Nonnegative clean costs give nonnegative native cap coefficients. -/
theorem nativeCapCoefficient_nonneg {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ nativeCapCoefficient C := by
  unfold nativeCapCoefficient uniformExtractionConstant
  positivity

/-- Scheduled native caps are linear in absolute depth and in the square root
of a complete 256-ary block length. This covers both the crossing call and its
child tests, whose absolute depth is one larger. -/
theorem native_cap_schedule {C : ℝ} (hC : 0 ≤ C) (d h ℓ : ℕ) (hℓ : ℓ ≤ h + 1) :
    (8 * (amplificationDepth ℓ + 1) : ℕ) * uniformExtractionConstant *
      (1 + C * Real.sqrt (256 ^ d : ℕ)) ≤
        nativeCapCoefficient C * ((h : ℝ) + 1) * (16 : ℝ) ^ d := by
  rw [sqrt_stockLength]
  have hs : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  have hℓ' : (ℓ : ℝ) ≤ h + 1 := by exact_mod_cast hℓ
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hu : 0 ≤ uniformExtractionConstant := by unfold uniformExtractionConstant; positivity
  have ha : 8 * (2 * (ℓ : ℝ) + 5 + 1) ≤ 64 * ((h : ℝ) + 1) := by linarith
  have hb : 1 + C * (16 : ℝ) ^ d ≤ (1 + C) * (16 : ℝ) ^ d := by nlinarith
  unfold amplificationDepth nativeCapCoefficient
  push_cast
  calc
    _ ≤ (64 * ((h : ℝ) + 1)) * uniformExtractionConstant * ((1 + C) * (16 : ℝ) ^ d) :=
      mul_le_mul (mul_le_mul_of_nonneg_right ha hu) hb (by positivity) (by positivity)
    _ = _ := by ring

/-- Fixed combined local coefficient for one crossing and 256 child tests. -/
noncomputable def scalarOptimizerCoefficient : ℝ :=
  nativeCapCoefficient (crossingConstant F 256) + 256 * nativeCapCoefficient (thresholdConstant F)

/-- The combined coefficient is nonnegative. -/
theorem scalarOptimizerCoefficient_nonneg : 0 ≤ scalarOptimizerCoefficient F :=
  add_nonneg (nativeCapCoefficient_nonneg (crossingConstant_nonneg F 256))
    (mul_nonneg (by norm_num) (nativeCapCoefficient_nonneg (thresholdConstant_nonneg F)))

end MonoidProduct.Tropical.GenericScalar
