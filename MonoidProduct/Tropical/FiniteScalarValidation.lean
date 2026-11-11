import MonoidProduct.Tropical.FiniteThresholdBottom
import MonoidProduct.Stock.PreparationOutput

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Scalar validity from two public threshold cuts
Finite input domains permit public predecessor-separating cuts. Their choice
uses all possible values of the specified function, never the unknown input.
Two exact threshold factors therefore validate a scalar proposal without a
path witness, numerical search, or prior scalar optimization assumption.
-/
namespace MonoidProduct.Tropical.FiniteScalarValidation
open QuantumQueryComplexity ExactHistory FiniteThresholdBottom
open scoped BigOperators
variable {X I S : Type} [Fintype X]

/-- A public real cut separates all possible values below a finite proposal
from the proposal itself, even if the proposal never occurs. -/
theorem exists_cut (f : X → Trop) (a : ℝ) :
    ∃ b : ℝ, b < a ∧ ∀ x, f x < (a : Trop) → f x ≤ (b : Trop) := by
  classical
  let g : X → ℝ := fun x => if f x < (a : Trop) then WithBot.unbotD (a - 1) (f x) else a - 1
  let values := insert (a - 1) (Finset.univ.image g)
  have hn : values.Nonempty := ⟨a - 1, Finset.mem_insert_self _ _⟩
  refine ⟨values.max' hn, ?_, ?_⟩
  · apply (Finset.max'_lt_iff values hn).mpr
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · linarith
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      dsimp [g]
      split_ifs with hx
      · cases he : f x using WithBot.recBotCoe with
        | bot => simp only [WithBot.unbotD_bot]; linarith
        | coe v =>
            simp only [he, WithBot.coe_lt_coe] at hx
            simpa only [WithBot.unbotD_coe] using hx
      · linarith
  · intro x hx
    have hg : g x ≤ values.max' hn := values.le_max' _
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩))
    dsimp only [g] at hg
    rw [ite_eq_left hx] at hg
    cases he : f x using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe v =>
        simp only [he, WithBot.unbotD_coe] at hg
        exact WithBot.coe_le_coe.mpr hg

/-- The two strict threshold bits characterize equality with a finite proposal. -/
theorem cut_iff (f : X → Trop) (a b : ℝ) (hba : b < a)
    (hcut : ∀ x, f x < (a : Trop) → f x ≤ (b : Trop)) (x : X) :
    ((b : Trop) < f x ∧ ¬ (a : Trop) < f x) ↔ f x = (a : Trop) := by
  constructor
  · rintro ⟨hb, ha⟩
    apply le_antisymm (le_of_not_gt ha)
    by_contra hn
    exact (not_le_of_gt hb) (hcut x (lt_of_not_ge hn))
  · intro he
    rw [he]
    exact ⟨WithBot.coe_lt_coe.mpr hba, lt_irrefl _⟩

variable [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]

open Classical in
/-- Four times a uniform threshold dual cost suffices to validate any proposed
scalar. Bottom uses only absence; finite values use a public separating cut and
the proposal threshold, followed by one explicitly charged Boolean mask. -/
theorem hasDual_eq (f : (I → S) → Trop) {C : ℝ} (hC : 0 ≤ C)
    (hreal : ∀ τ : ℝ, HasDual (fun x => decide ((τ : Trop) < f x)) C) (v : Trop) :
    HasDual (fun x => decide (f x = v)) (4 * C) := by
  classical
  cases v using WithBot.recBotCoe with
  | bot =>
      have hh := (hreal (lowerFloor f)).postcomp hC Bool.not
      have hh' : HasDual (fun x => decide (f x = ⊥)) (2 * C) := by
        convert hh using 1
        funext x
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
          lowerFloor_iff, not_lt, le_bot_iff]
      exact hh'.mono (by linarith)
  | coe a =>
      obtain ⟨b, hba, hcut⟩ := exists_cut f a
      have hp := LocalQuery.hasDual_pair (hreal b) (hreal a)
      have hh := hp.postcomp (by linarith : 0 ≤ C + C)
        (fun p : Bool × Bool => p.1 && !p.2)
      convert hh using 1
      · funext x
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not]
        exact (cut_iff f a b hba hcut x).symm
      · ring

open Classical in
/-- Actual pure-four scalar proposals have exact validity factors at a universal
square-root cost. No scalar optimizer or attaining path is assumed. -/
theorem widthFour_validity {n : ℕ} {letter : S → TMat 4}
    (hL : ∀ s, IsPure (letter s)) (v : Trop) :
    HasDual (fun x : Fin n → S => decide (linProd letter n x 0 3 = v))
      (4 * LocalQuery.PaidThresholdAllLengths.dualConstant * Real.sqrt n) := by
  have hh := hasDual_eq (fun x : Fin n → S => linProd letter n x 0 3)
    (mul_nonneg LocalQuery.PaidThresholdAllLengths.dualConstant_nonneg (Real.sqrt_nonneg _))
    (fun τ => LocalQuery.PaidThresholdAllLengths.hasDual hL τ n) v
  convert hh using 1
  ring

open MonoidProduct.Infix.CappedQueryStopped MonoidProduct.Infix.CappedQueryStopped.Preparation

open Classical in
/-- A genuinely successful capped scalar preparation yields exact scalar dual
factors using the constructed threshold-only validators. The preparation and its
operational success/cost remain explicit; no optimizer is assumed to exist. -/
theorem widthFour_of_preparation {n : ℕ} {letter : S → TMat 4}
    (hL : ∀ s, IsPure (letter s)) {P : Type} [Fintype P] [DecidableEq P]
    (A : Preparation (Fin n) S P) (decode : P → Trop) (B : ℝ)
    (hcost : ∀ x, A.cost x ≤ B)
    (hsuccess : ∀ x, (2 / 3 : ℝ) ≤
      ∑ p, if linProd letter n x 0 3 = decode p then A.prob x p else 0) :
    HasDual (fun x : Fin n → S => linProd letter n x 0 3)
      (3 * (2 * B + 4 * LocalQuery.PaidThresholdAllLengths.dualConstant * Real.sqrt n)) := by
  classical
  let valid : P → (Fin n → S) → Bool := fun p x => decide (linProd letter n x 0 3 = decode p)
  let V := 4 * LocalQuery.PaidThresholdAllLengths.dualConstant * Real.sqrt n
  have hv (p : P) : HasDual (valid p) V := widthFour_validity hL (decode p)
  have hh := MonoidProduct.Stock.PreparationOutput.hasDual_of_valid_preparation_arbitrary A
    (fun x => linProd letter n x 0 3) valid (fun _ => V) (δ := 2 / 3)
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

end MonoidProduct.Tropical.FiniteScalarValidation
