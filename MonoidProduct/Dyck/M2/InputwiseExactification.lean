import MonoidProduct.Stock.PreparationOutput

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Inputwise Boolean exactification of finite preparations

Section 2 of the stratified M2 candidate. A single bounded-error preparation
supplies an exact Boolean dual with load bounded by eight times its own
inputwise expected cost. No maximum over inputs or new verifier is used.
-/
namespace MonoidProduct.M2
open Matrix QuantumQueryComplexity
open MonoidProduct.Infix.QueryGram MonoidProduct.Infix.Purification
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.Stock.PreparationOutput
open scoped BigOperators Matrix

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]

/-- Rescale the correct Boolean output component down and the error component
up, solely as mathematical witness vectors, not as an oracle operation. -/
noncomputable def weightedBooleanState (P : Preparation I S Bool)
    (f : (I → S) → Bool) (x : I → S) (h : P.H) : ℝ :=
  (if P.readout h = f x then (1 / 2 : ℝ) else 2) * P.state x h

/-- On opposite answers the reciprocal component scales cancel exactly. -/
theorem weightedBooleanState_cross (P : Preparation I S Bool)
    (f : (I → S) → Bool) (x y : I → S) (hxy : f x ≠ f y) :
    dot (weightedBooleanState P f x) (weightedBooleanState P f y) =
      dot (P.state x) (P.state y) := by
  unfold dot
  apply Finset.sum_congr rfl
  intro h _
  cases hx : f x <;> cases hy : f y <;> cases ho : P.readout h <;>
    simp_all [weightedBooleanState] <;> ring

/-- Exact norm formula in terms of the actual success probability. -/
theorem weightedBooleanState_norm (P : Preparation I S Bool)
    (f : (I → S) → Bool) (x : I → S) :
    dot (weightedBooleanState P f x) (weightedBooleanState P f x) =
      4 - (15 / 4 : ℝ) * P.prob x (f x) := by
  have he : dot (weightedBooleanState P f x) (weightedBooleanState P f x) =
      4 * dot (P.state x) (P.state x) - (15 / 4 : ℝ) * P.prob x (f x) := by
    unfold dot prob mass
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro h _
    by_cases he : P.readout h = f x <;> simp [weightedBooleanState, he] <;> ring
  rw [he, P.norm]
  ring

/-- A Boolean preparation correct with probability at least fifteen sixteenths
has a uniformly contracting weighted-state Gram kernel. -/
theorem weightedBooleanState_norm_le (P : Preparation I S Bool)
    (f : (I → S) → Bool) (hs : ∀ x, (15 / 16 : ℝ) ≤ P.prob x (f x)) (x : I → S) :
    dot (weightedBooleanState P f x) (weightedBooleanState P f x) ≤ 1 / 2 := by
  rw [weightedBooleanState_norm]
  linarith [hs x]

/-- The exact finite Gram dual constructed by the geometric inverse.
The bound is genuinely inputwise in the supplied preparation's expected cost. -/
theorem exists_inputwiseBooleanGram (P : Preparation I S Bool)
    (f : (I → S) → Bool) (hs : ∀ x, (15 / 16 : ℝ) ≤ P.prob x (f x)) :
    ∃ G : Matrix (GramIdxOn (I → S) I) (GramIdxOn (I → S) I) ℝ,
      G.PosSemidef ∧ gramROn id G = dualTargetOn f ∧
      ∀ b x, gramCostOn G b x ≤ 8 * P.cost x := by
  let B := kernel (weightedBooleanState P f)
  have hB : B.PosSemidef := kernel_posSemidef _
  have hhalf (x : I → S) : B x x ≤ 1 / 2 := weightedBooleanState_norm_le P f hs x
  have hsmall (x y : I → S) : |B x y| < 1 :=
    entry_abs_lt_one hB (fun x => lt_of_le_of_lt (hhalf x) (by norm_num)) x y
  have hgeo := geometricKernel_posSemidef hB hsmall
  let G := tensorGram P.queryKernel (geometricKernel B) ⊙ outputMask f
  refine ⟨G, (tensorGram_posSemidef P.queryKernel_posSemidef hgeo).hadamard
    (outputMask_posSemidef f), ?_, ?_⟩
  · ext x y
    dsimp only [G]
    rw [gramROn_outputMask, gramROn_tensorGram, Matrix.hadamard_apply]
    have hp : gramROn id P.queryKernel x y = 1 - dot (P.state x) (P.state y) :=
      P.constraint x y
    rw [hp, dualTargetOn_apply]
    by_cases he : f x = f y
    · simp [he]
    · have hcross : B x y = dot (P.state x) (P.state y) :=
        weightedBooleanState_cross P f x y he
      have hne : 1 - B x y ≠ 0 := by
        have := (abs_lt.mp (hsmall x y)).2
        linarith
      simp only [he, if_false, geometricKernel, ← hcross, mul_one]
      exact mul_inv_cancel₀ hne
  · intro b x
    dsimp only [G]
    rw [gramCostOn_outputMask, gramCostOn_tensorGram]
    have hden : 0 < 1 - B x x := by linarith [hhalf x]
    have hg : geometricKernel B x x ≤ 2 := by
      unfold geometricKernel
      rw [← one_div]
      apply (div_le_iff₀ hden).2
      linarith [hhalf x]
    have hgn : 0 ≤ geometricKernel B x x := le_of_lt (inv_pos.mpr hden)
    have hq := P.gram_data.2.2.2.2 b x
    have hc := P.cost_nonneg x
    have hmul := mul_le_mul hq hg hgn (by positivity : 0 ≤ 2 * P.cost x)
    nlinarith

/-- Uniform corollary of the stronger inputwise exactification theorem. -/
theorem hasDual_of_booleanPreparation (P : Preparation I S Bool)
    (f : (I → S) → Bool) (hs : ∀ x, (15 / 16 : ℝ) ≤ P.prob x (f x))
    {c : ℝ} (hc : ∀ x, P.cost x ≤ c) : HasDual f (8 * c) := by
  obtain ⟨G, hG, hR, hload⟩ := exists_inputwiseBooleanGram P f hs
  obtain ⟨d, Q, hQ⟩ := exists_dualPairOn_of_gram hG hR
    (fun b x => (hload b x).trans (mul_le_mul_of_nonneg_left (hc x) (by norm_num)))
  exact HasDual.of_hasDualOn_id (hasDualOn_of_dualPairOn Q hQ)

end MonoidProduct.M2
