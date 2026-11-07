import MonoidProduct.Dyck.M2.BoundaryRecursion
import MonoidProduct.Dyck.M2.EligibleValidity
import MonoidProduct.Dyck.M2.ResetTerminalDual

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Total exact validity factors for final M₂ reset outputs

Signed reset labels check the full physical gap, including both purported
endpoint signs. Terminal labels check both the bounded reset count and the
full monoid product. The bounds apply to every input, including erroneous
labels and reversed endpoint pairs.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix
open scoped Matrix
attribute [local instance] Classical.propDecidable

/-- Reset validity is precisely the signed physical-gap predicate, with equal signs. -/
theorem resetLabelValid_iff_signedGap {n : ℕ} (x : M2Word n) (p : ResetLabel n) :
    resetLabelValid x p ↔ SignedGap x p.1 p.2.1 p.2.2 p.2.2 :=
  (signedGap_iff_consecutive x p.1 p.2.1 p.2.2 p.2.2).symm

/-- Every purported signed reset has a total square-root-width validity dual;
malformed endpoint order gives the constant false predicate. -/
theorem hasDual_resetLabelValid {n : ℕ} (p : ResetLabel n) :
    HasDual (fun x : M2Word n => decide (resetLabelValid x p))
      (16 * Real.sqrt (pairWidth p.1 p.2.1 : ℝ)) := by
  by_cases h : p.1 < p.2.1
  · exact (hasDual_signedGap p.1 p.2.1 h p.2.2 p.2.2).ofEq (fun x => by
      simp only [resetLabelValid_iff_signedGap])
  · have hf (x : M2Word n) : ¬ resetLabelValid x p := fun hx => h hx.1.1
    exact (hasDual_const (f := fun x : M2Word n => decide (resetLabelValid x p))
      (fun x y => by simp only [hf, decide_false])).mono (by positivity)

/-- Public total validity charge: signed pairs pay only their closed physical
span, while bounded-count terminal labels pay a fixed-cap square-root cost. -/
noncomputable def resetOutputValidityCost {n : ℕ} (M : ℕ) : ResetOutput n → ℝ
  | none => 0
  | some (.inl p) => 16 * Real.sqrt (pairWidth p.1 p.2.1 : ℝ)
  | some (.inr _) => 2 * terminalSummaryConstant M * Real.sqrt (n : ℝ)

/-- Every final-output validity charge is nonnegative, without an input promise. -/
theorem resetOutputValidityCost_nonneg {n : ℕ} (M : ℕ) (p : ResetOutput n) :
    0 ≤ resetOutputValidityCost M p := by
  rcases p with _ | (p | q)
  · exact le_rfl
  · exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  · exact mul_nonneg (mul_nonneg (by norm_num) (terminalSummaryConstant_nonneg M))
      (Real.sqrt_nonneg _)

/-- Final-output validity has an unconditional exact Boolean dual for every
label, including failure, invalid resets, and over-threshold terminal claims. -/
theorem hasDual_resetOutputValid {n : ℕ} (M : ℕ) (p : ResetOutput n) :
    HasDual (fun x : M2Word n => decide (resetOutputValid M x p))
      (resetOutputValidityCost M p) := by
  rcases p with _ | (p | q)
  · exact hasDual_const (fun _ _ => rfl)
  · exact hasDual_resetLabelValid p
  · exact (terminalValidity_hasDual M q n).ofEq (fun x => by
      apply Bool.decide_congr
      rfl)

/-- Exact PSD validity Gram witnesses for final purification. Both vector
families have the same stated public load on every physical input; the filtered
cross term is zero for equal validity bits and one for unequal validity bits. -/
theorem exists_resetOutputValidityGram {n : ℕ} (M : ℕ) (p : ResetOutput n) :
    ∃ G : Matrix (GramIdxOn (M2Word n) (Fin n))
        (GramIdxOn (M2Word n) (Fin n)) ℝ,
      G.PosSemidef ∧
      (∀ x y, gramROn id G x y =
        if decide (resetOutputValid M x p) = decide (resetOutputValid M y p) then 0 else 1) ∧
      ∀ b x, gramCostOn G b x ≤ resetOutputValidityCost M p :=
  MonoidProduct.Stock.PreparationOutput.exists_validityGram _ (hasDual_resetOutputValid M p)

end MonoidProduct.M2
