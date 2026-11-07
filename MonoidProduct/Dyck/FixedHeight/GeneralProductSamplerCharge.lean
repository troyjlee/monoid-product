import MonoidProduct.Dyck.FixedHeight.GeneralProductSamplerAssembly

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact shared-verifier charge of the measured final M_(q+1) sampler -/
namespace MonoidProduct.FixedHeight.GeneralTerminal
variable {q : ℕ}
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.ColoredInversion MonoidProduct.M2
attribute [local instance] Classical.decEq

/-- Classical output relabeling preserves all measured query work and pushes
forward the same final validity charge. -/
theorem productCharge_relabel {I S O R : Type} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R]
    (P : Preparation I S O) (f : O → R) (x : I → S) (cost : R → ℝ) :
    preparationCharge (P.relabel f) x cost = preparationCharge P x (cost ∘ f) := by
  change 2*P.cost x+prepExpectation (P.relabel f) x cost =
    2*P.cost x+prepExpectation P x (cost ∘ f)
  rw [prepExpectation_relabel]

/-- A constant fixed-cap coefficient includes both native terminal queries and
the exact total terminal verifier on every erroneous output. -/
noncomputable def productTerminalChargeConstant (F : NativeBlockFamily q) (D : LowerProductDual q) (M : ℕ) : ℝ :=
  2*boundedTerminalPreparationConstant F D M+2*boundedTerminalConstant F D M

/-- Every input satisfies the native terminal plus total-verification root bound. -/
theorem productTerminal_charge (hq : 0 < q) (F : NativeBlockFamily q) (D : LowerProductDual q) (M n : ℕ) (x : Word n) :
    preparationCharge (productTerminal hq F D M n) x (finalValidityCost F D M) ≤
      productTerminalChargeConstant F D M*Real.sqrt (n:ℝ) := by
  classical
  rw [productTerminal,productCharge_relabel]
  let P := boundedTerminalPreparation (n:=n) hq F D M (M2.hostWindow n) le_rfl
  have hc : P.cost x ≤ boundedTerminalPreparationConstant F D M*Real.sqrt (n:ℝ) := by
    simpa only [P,M2.hostWindow,M2.Window.length,Nat.sub_zero] using
      boundedTerminalPreparation_cost (n:=n) hq F D M (M2.hostWindow n) (show (M2.hostWindow n).hi ≤ n from le_rfl) x
  have hv (o : Option (DyckNF (q+1))) :
      (finalValidityCost (n:=n) F D M ∘ finalTerminalOutput q) o ≤
        2*boundedTerminalConstant F D M*Real.sqrt (n:ℝ) := by
    cases o
    · change 0 ≤ _
      positivity [boundedTerminalConstant_nonneg F D M]
    · exact le_rfl
  have hs := Finset.sum_le_sum (fun o (_ : o ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hv o) (P.prob_nonneg x o))
  rw [← Finset.sum_mul,P.sum_prob,one_mul] at hs
  change 2*P.cost x+_ ≤ _
  unfold productTerminalChargeConstant
  nlinarith

/-- Hull relabeling charges exactly the actual native finder work and each
measured signed hull's physical span, including wrong answers. -/
theorem productHulls_charge (F : NativeBlockFamily q) (D : LowerProductDual q) {n : ℕ}
    (P : Preparation (Fin n) LazyLetter (Option (SourceHull n))) (M : ℕ) (x : Word n) :
    preparationCharge (productHulls (q:=q) P) x (finalValidityCost F D M) =
      2*P.cost x + ∑ e, P.prob x e *
        (match e with | none => 0 | some e => eventValidityConstant D*Real.sqrt (eventHullWidth e.1 e.2.1:ℝ)) := by
  rw [productHulls,productCharge_relabel]
  unfold preparationCharge
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  cases e <;> rfl

/-- A proved public cap on supported hull spans suffices for the exact total
verification work; no correctness premise is imposed on those histories. -/
theorem productHulls_charge_le (F : NativeBlockFamily q) (D : LowerProductDual q) {n : ℕ}
    (P : Preparation (Fin n) LazyLetter (Option (SourceHull n))) (M W : ℕ) (x : Word n)
    (hspan : ∀ e, 0 < P.prob x (some e) → eventHullWidth e.1 e.2.1 ≤ W) :
    preparationCharge (productHulls (q:=q) P) x (finalValidityCost F D M) ≤
      2*P.cost x+eventValidityConstant D*Real.sqrt (W:ℝ) := by
  rw [productHulls_charge F D]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ e, P.prob x e*(eventValidityConstant D*Real.sqrt (W:ℝ)) := by
      apply Finset.sum_le_sum
      intro e _
      cases e with
      | none => simp only [mul_zero]; positivity [eventValidityConstant_pos D,P.prob_nonneg x none]
      | some e =>
        by_cases hp : 0 < P.prob x (some e)
        · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hspan e hp))
              (eventValidityConstant_pos D).le) (P.prob_nonneg x _)
        · have hz : P.prob x (some e) = 0 := le_antisymm (le_of_not_gt hp) (P.prob_nonneg x _)
          simp [hz]
    _ = _ := by rw [← Finset.sum_mul,P.sum_prob,one_mul]

/-- Exact raw charge retains the actual stopping law, so terminal work is
weighted only by first-NO mass, not by arbitrary finder failures. -/
theorem productSampler_charge (hq : 0 < q) (F : NativeBlockFamily q)
    (D : LowerProductDual q) {n t : ℕ} (M : ℕ)
    (scale : Preparation (Fin n) LazyLetter (Fin (t+1)))
    (hulls : Fin t → Preparation (Fin n) LazyLetter (Option (SourceHull n)))
    (x : Word n) : preparationCharge (productSampler hq F D M scale hulls) x
      (finalValidityCost F D M) = 2*scale.cost x +
        ∑ i, scale.prob x i * preparationCharge (productFinish hq F D M hulls i) x
          (finalValidityCost F D M) := by
  rw [productSampler, productCharge_relabel, productSamplerHistory, preparationCharge_bind]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [productCharge_relabel]
  rfl

end MonoidProduct.FixedHeight.GeneralTerminal
