import MonoidProduct.Dyck.FixedHeight.M3FinalSampler

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact shared-verifier charge of the measured final M₃ sampler -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.ColoredInversion MonoidProduct.M2 EligibleTwoPhysicalStage
attribute [local instance] Classical.decEq

/-- Classical output relabeling preserves all measured query work and pushes
forward the same final validity charge. -/
theorem m3PreparationCharge_relabel {I S O R : Type} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R]
    (P : Preparation I S O) (f : O → R) (x : I → S) (cost : R → ℝ) :
    preparationCharge (P.relabel f) x cost = preparationCharge P x (cost ∘ f) := by
  change 2*P.cost x+prepExpectation (P.relabel f) x cost =
    2*P.cost x+prepExpectation P x (cost ∘ f)
  rw [prepExpectation_relabel]

/-- A constant fixed-cap coefficient includes both native terminal queries and
the exact total terminal verifier on every erroneous output. -/
noncomputable def m3FinalTerminalChargeConstant (M : ℕ) : ℝ :=
  2*boundedTerminalPreparationConstant M+2*boundedTerminalConstant M

/-- Every input satisfies the native terminal plus total-verification root bound. -/
theorem m3FinalTerminal_charge (M n : ℕ) (x : Word n) :
    preparationCharge (m3FinalTerminal M n) x (m3FinalValidityCost M) ≤
      m3FinalTerminalChargeConstant M*Real.sqrt (n:ℝ) := by
  classical
  rw [m3FinalTerminal,m3PreparationCharge_relabel]
  let P := boundedTerminalPreparation (n:=n) M (M2.hostWindow n) le_rfl
  have hc : P.cost x ≤ boundedTerminalPreparationConstant M*Real.sqrt (n:ℝ) := by
    simpa only [P,M2.hostWindow,M2.Window.length,Nat.sub_zero] using
      boundedTerminalPreparation_cost (n:=n) M (M2.hostWindow n) (show (M2.hostWindow n).hi ≤ n from le_rfl) x
  have hv (o : Option (DyckNF 3)) :
      (m3FinalValidityCost (n:=n) M ∘ m3FinalTerminalOutput) o ≤
        2*boundedTerminalConstant M*Real.sqrt (n:ℝ) := by
    cases o
    · change 0 ≤ _
      positivity [boundedTerminalConstant_nonneg M]
    · exact le_rfl
  have hs := Finset.sum_le_sum (fun o (_ : o ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hv o) (P.prob_nonneg x o))
  rw [← Finset.sum_mul,P.sum_prob,one_mul] at hs
  change 2*P.cost x+_ ≤ _
  unfold m3FinalTerminalChargeConstant
  nlinarith

/-- Hull relabeling charges exactly the actual native finder work and each
measured signed hull's physical span, including wrong answers. -/
theorem m3FinalHulls_charge {n : ℕ}
    (P : Preparation (Fin n) LazyLetter (Option (SourceHull n))) (M : ℕ) (x : Word n) :
    preparationCharge (m3FinalHulls P) x (m3FinalValidityCost M) =
      2*P.cost x + ∑ e, P.prob x e *
        (match e with | none => 0 | some e => eventTwoValidityConstant*Real.sqrt (eventHullWidth e.1 e.2.1:ℝ)) := by
  rw [m3FinalHulls,m3PreparationCharge_relabel]
  unfold preparationCharge
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  cases e <;> rfl

/-- A proved public cap on supported hull spans suffices for the exact total
verification work; no correctness premise is imposed on those histories. -/
theorem m3FinalHulls_charge_le {n : ℕ}
    (P : Preparation (Fin n) LazyLetter (Option (SourceHull n))) (M W : ℕ) (x : Word n)
    (hspan : ∀ e, 0 < P.prob x (some e) → eventHullWidth e.1 e.2.1 ≤ W) :
    preparationCharge (m3FinalHulls P) x (m3FinalValidityCost M) ≤
      2*P.cost x+eventTwoValidityConstant*Real.sqrt (W:ℝ) := by
  rw [m3FinalHulls_charge]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ e, P.prob x e*(eventTwoValidityConstant*Real.sqrt (W:ℝ)) := by
      apply Finset.sum_le_sum
      intro e _
      cases e with
      | none => simp only [mul_zero]; positivity [eventTwoValidityConstant_pos,P.prob_nonneg x none]
      | some e =>
        by_cases hp : 0 < P.prob x (some e)
        · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hspan e hp))
              eventTwoValidityConstant_pos.le) (P.prob_nonneg x _)
        · have hz : P.prob x (some e) = 0 := le_antisymm (le_of_not_gt hp) (P.prob_nonneg x _)
          simp [hz]
    _ = _ := by rw [← Finset.sum_mul,P.sum_prob,one_mul]

/-- The exact raw charge retains each measured stop's actual probability, so
terminal work is weighted only by the true first-NO mass. -/
theorem m3FinalSampler_charge {n : ℕ} (M : ℕ) (F : EligibleTwoDetectorFamily)
    (p : Parameters n) (D : ℕ)
    (hulls : Fin (p.scaleDepth D) → Preparation (Fin n) LazyLetter (Option (SourceHull n)))
    (x : Word n) : preparationCharge (m3FinalSampler M F p D hulls) x (m3FinalValidityCost M) =
      2*(boundedScalePreparation F p D).cost x +
        ∑ i, (boundedScalePreparation F p D).prob x i *
          preparationCharge (m3FinalFinish M hulls i) x (m3FinalValidityCost M) := by
  rw [m3FinalSampler,m3PreparationCharge_relabel,m3FinalSamplerHistory,preparationCharge_bind]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [m3PreparationCharge_relabel]
  rfl

end MonoidProduct.FixedHeight
