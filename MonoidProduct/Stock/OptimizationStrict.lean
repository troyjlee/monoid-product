import MonoidProduct.Stock.OptimizationPadded
import MonoidProduct.Stock.OptimizationValidity

/-! # Strict stock preparation with an exact canonical attaining pair -/

namespace MonoidProduct.Stock.Optimization
open QuantumQueryComplexity
open MonoidProduct.Stock.Chan
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {n : ℕ} {S P : Type} [Fintype S] [DecidableEq S]
  [AddCommGroup P] [LinearOrder P] [IsOrderedAddMonoid P]

/-- Every adjacent maximum belongs to the exact finite gain alphabet. -/
theorem adjacentMaximum_mem (value : Fin (n+2) → S → P) (x : Fin (n+2) → S) :
    adjacentMaximum (fun i => value i (x i)) ∈ gainAlphabet value := by
  obtain ⟨i,hi⟩ := adjacentMaximum_attained (fun i => value i (x i))
  rw [hi]
  exact sub_mem_gainAlphabet value _ _ _ _

/-- Exact adjacent maximum in the finite input-independent gain alphabet. -/
noncomputable def encodedAdjacent (value : Fin (n+2) → S → P) (x : Fin (n+2) → S) :
    GainValue value := ⟨_,adjacentMaximum_mem value x⟩

/-- Finite recoding leaves the adjacent-maximum query dual unchanged. -/
theorem encodedAdjacent_hasDual (value : Fin (n+2) → S → P) :
    HasDual (encodedAdjacent value) (192*Real.sqrt (n+1)) :=
  (adjacentMaximum_hasDual value).ofKer fun _ _ => ⟨Subtype.ext,congrArg Subtype.val⟩

/-- Actual native adjacent-gain preparation, success at least `7/8`. -/
theorem adjacent_preparation (value : Fin (n+2) → S → P) :
    ∃ A : Preparation (Fin (n+2)) S (GainValue value),
      (∀ x, A.cost x ≤ 8*uniformExtractionConstant*(1+192*Real.sqrt (n+1))) ∧
      ∀ x, 7/8 ≤ A.prob x (encodedAdjacent value x) := by
  obtain ⟨T,hcap,herr⟩ := Call.exists_amplified_of_hasDual
    (encodedAdjacent_hasDual value) (by positivity) 0
  refine ⟨T.preparation,?_,?_⟩
  · intro x
    exact (T.cost_le x).trans (by simpa using hcap)
  · intro x
    have h := herr x
    rw [IdealCall.deterministic_error] at h
    norm_num at h
    linarith

/-- Nonpositive adjacent preprocessing and positive optional optimization exactly
recover the canonical strict optimum on perturbed prices. -/
theorem optimumScore_adjacent_optional (z : Fin (n+2) → P) :
    optimumScore z = if adjacentMaximum (perturbedPrice z) ≤ 0 then
      adjacentMaximum (perturbedPrice z) else optionalProfit (perturbedPrice z) := by
  split_ifs with h
  · apply le_antisymm
    · apply maxFun_le
      intro p
      exact gain_le_adjacentMaximum_of_nonpos (perturbedPrice z) h _ _ p.property
    · obtain ⟨i,hi⟩ := adjacentMaximum_attained (perturbedPrice z)
      rw [hi]
      exact le_maxFun (tradeScore z) ⟨(i.castSucc,i.succ),by simp⟩
  · have hp : 0 ≤ optimumScore z := by
      obtain ⟨i,hi⟩ := adjacentMaximum_attained (perturbedPrice z)
      have hl := le_maxFun (tradeScore z) ⟨(i.castSucc,i.succ),by simp⟩
      have hh : 0 < adjacentMaximum (perturbedPrice z) := lt_of_not_ge h
      change perturbedPrice z i.succ - perturbedPrice z i.castSucc ≤ optimumScore z at hl
      rw [←hi] at hl
      exact (hh.trans_le hl).le
    apply le_antisymm
    · apply maxFun_le
      intro p
      exact gain_le_optionalProfit (perturbedPrice z) _ _ p.property
    · apply optionalProfit_le _ hp
      intro i j hij
      exact le_maxFun (tradeScore z) ⟨(i,j),hij⟩

section PairPreparations
variable {I A B : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B]

/-- Run two actual finite preparations and retain their complete pair of labels. -/
noncomputable def pairedPreparation (Q : Preparation I S A) (R : Preparation I S B) :
    Preparation I S (A×B) := Q.bind fun a => R.relabel fun b => (a,b)

/-- Retaining a fixed first label gives the expected point-mass first coordinate. -/
theorem relabel_pair_prob (R : Preparation I S B) (a a' : A) (b : B) (x : I → S) :
    (R.relabel fun b => (a,b)).prob x (a',b) = if a=a' then R.prob x b else 0 := by
  by_cases h : a=a'
  · subst a'
    rw [relabel_prob_of_injective R (fun b => (a,b)) (fun h k hk => (Prod.mk.inj hk).2)]
    simp
  · rw [relabel_prob]
    simp [h]

/-- The paired preparation has the exact product outcome law on each input. -/
theorem pairedPreparation_prob (Q : Preparation I S A) (R : Preparation I S B)
    (x : I → S) (a : A) (b : B) :
    (pairedPreparation Q R).prob x (a,b) = Q.prob x a * R.prob x b := by
  unfold pairedPreparation
  rw [bind_prob]
  simp_rw [relabel_pair_prob]
  simp [mul_ite]

/-- Running both actual preparations adds their costs exactly. -/
theorem pairedPreparation_cost (Q : Preparation I S A) (R : Preparation I S B) (x : I → S) :
    (pairedPreparation Q R).cost x = Q.cost x + R.cost x := by
  unfold pairedPreparation
  rw [bind_cost]
  change Q.cost x + ∑ a, Q.prob x a * R.cost x = _
  rw [←Finset.sum_mul,sum_prob,one_mul]
end PairPreparations

/-- Finite retained labels of strict stock optimization: exact adjacent-gain
candidate and optional-profit candidate from the honest-capped recursion. -/
abbrev StrictLabel (value : Fin (n+2) → S → P) :=
  GainValue (perturbedValue value) ×
    Option (GainValue (paddedValue (by omega) (perturbedValue value)))

noncomputable instance strictLabelDecidableEq (value : Fin (n+2) → S → P) :
    DecidableEq (StrictLabel value) := Classical.decEq _

/-- The candidate score actually read from the finite prepared labels. -/
noncomputable def strictCandidate (value : Fin (n+2) → S → P) (p : StrictLabel value) :
    Lex (P×ℤ) := if p.1.val ≤ 0 then p.1.val else p.2.elim 0 Subtype.val

/-- The distinguished successful label consists of the two actual exact values. -/
noncomputable def strictCorrectLabel (value : Fin (n+2) → S → P) (x : Fin (n+2) → S) :
    StrictLabel value := (encodedAdjacent (perturbedValue value) x,
      some (paddedProfitLabel (by omega) (perturbedValue value) x))

/-- Its readout is exactly the canonical strict optimum, including the negative
and zero-profit cases. -/
theorem strictCorrectLabel_score (value : Fin (n+2) → S → P) (x : Fin (n+2) → S) :
    strictCandidate value (strictCorrectLabel value x) = optimumScore (fun i => value i (x i)) := by
  unfold strictCandidate strictCorrectLabel
  dsimp only [encodedAdjacent,Option.elim]
  rw [paddedProfitLabel_value,optimumScore_adjacent_optional]
  rfl

/-- Concrete strict stock preparation succeeds on an exact value-and-pair score
with probability at least `2/3`, conditional only on the CIP square-root bound. -/
theorem strict_stock_preparation (value : Fin (n+2) → S → P) {C : ℝ}
    (hC : 0 ≤ C) (hcip : FiniteCIPBound C) :
    ∃ A : Preparation (Fin (n+2)) S (StrictLabel value),
      (∀ x, A.cost x ≤ stockBudget C (n+2) +
        8*uniformExtractionConstant*(1+192*Real.sqrt (n+1))) ∧
      ∀ x, 2/3 ≤ A.prob x (strictCorrectLabel value x) := by
  obtain ⟨Q,hQcost,hQsuccess⟩ := adjacent_preparation (perturbedValue value)
  obtain ⟨R,hRcost,hRsuccess,_⟩ := stock_preparation (by omega) (perturbedValue value) hC hcip
  refine ⟨pairedPreparation Q R,?_,?_⟩
  · intro x
    rw [pairedPreparation_cost]
    linarith [hQcost x,hRcost x]
  · intro x
    have he : (pairedPreparation Q R).prob x (strictCorrectLabel value x) =
        Q.prob x (encodedAdjacent (perturbedValue value) x) *
          R.prob x (some (paddedProfitLabel (by omega) (perturbedValue value) x)) := by
      convert pairedPreparation_prob Q R x (encodedAdjacent (perturbedValue value) x)
        (some (paddedProfitLabel (Nat.zero_lt_succ _) (perturbedValue value) x)) using 1
      congr 1
    rw [he]
    have h := mul_le_mul (hQsuccess x) (hRsuccess x) (by norm_num : (0:ℝ)≤5/6)
      (Q.prob_nonneg x _)
    norm_num at h
    linarith

end MonoidProduct.Stock.Optimization
