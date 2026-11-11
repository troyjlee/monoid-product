import MonoidProduct.Tropical.GenericScalarFactors

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Generic exact scalar cleanup from genuine threshold validation -/
namespace MonoidProduct.Tropical.GenericScalar
open QuantumQueryComplexity ExactHistory FiniteScalarValidation
open scoped BigOperators
variable {k : ℕ} (F : Factors k)
variable {S : Type} [Fintype S] [DecidableEq S]

open Classical in
/-- Actual pure scalar proposals have exact validity factors at the supplied uniform
square-root threshold cost. No scalar optimizer or attaining path is assumed. -/
theorem scalar_validity {n : ℕ} {letter : S → TMat (k + 3)}
    (hL : ∀ s, IsPure (letter s)) (v : Trop) :
    HasDual (fun x : Fin n → S => decide (linProd letter n x 0 (Fin.last (k + 2)) = v))
      (4 * F.realConstant * Real.sqrt n) := by
  have hh := hasDual_eq (fun x : Fin n → S => linProd letter n x 0 (Fin.last (k + 2)))
    (mul_nonneg F.real_nonneg (Real.sqrt_nonneg _))
    (fun τ => F.realTest hL n τ) v
  convert hh using 1
  ring

open MonoidProduct.Infix.CappedQueryStopped MonoidProduct.Infix.CappedQueryStopped.Preparation

open Classical in
/-- A genuinely successful capped scalar preparation yields exact scalar dual
factors using the threshold-only validators. The preparation and its
operational success/cost remain explicit; no optimizer is assumed to exist. -/
theorem scalar_of_preparation {n : ℕ} {letter : S → TMat (k + 3)}
    (hL : ∀ s, IsPure (letter s)) {P : Type} [Fintype P] [DecidableEq P]
    (A : Preparation (Fin n) S P) (decode : P → Trop) (B : ℝ)
    (hcost : ∀ x, A.cost x ≤ B)
    (hsuccess : ∀ x, (2 / 3 : ℝ) ≤
      ∑ p, if linProd letter n x 0 (Fin.last (k + 2)) = decode p then A.prob x p else 0) :
    HasDual (fun x : Fin n → S => linProd letter n x 0 (Fin.last (k + 2)))
      (3 * (2 * B + 4 * F.realConstant * Real.sqrt n)) := by
  classical
  let valid : P → (Fin n → S) → Bool :=
    fun p x => decide (linProd letter n x 0 (Fin.last (k + 2)) = decode p)
  let V := 4 * F.realConstant * Real.sqrt n
  have hv (p : P) : HasDual (valid p) V := scalar_validity F hL (decode p)
  have hh := MonoidProduct.Stock.PreparationOutput.hasDual_of_valid_preparation_arbitrary A
    (fun x => linProd letter n x 0 (Fin.last (k + 2))) valid (fun _ => V) (δ := 2 / 3)
    (c := (3 / 2) * (2 * B + V)) (by norm_num)
    (fun x => by simpa only [valid, decide_eq_true_eq] using hsuccess x) hv
    (fun p x y hx hy => (of_decide_eq_true hx).trans (of_decide_eq_true hy).symm) (by
      intro x
      rw [← Finset.sum_mul, sum_prob, one_mul]
      have hc := hcost x
      nlinarith)
  convert hh using 1
  dsimp [V]
  ring

end MonoidProduct.Tropical.GenericScalar
