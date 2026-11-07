import MonoidProduct.Dyck.FixedHeight.EligibleOneSamplerChargeAverage

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact original EMPTY probability, without a separate validity conditioning -/
namespace MonoidProduct.FixedHeight.EligibleOneIsolation
open MonoidProduct.M2 CarrierBase CarrierThinning MonoidProduct.ColoredInversion
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped CarrierDetectorStage
attribute [local instance] Classical.propDecidable

/-- A successor cannot emit EMPTY, even on erroneous or malformed source inputs. -/
theorem eventOneSuccessor_empty_probability {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (W t : ℕ) (e : SourceHull n) (x : M2Word n) :
    (eventOneSuccessor J S hhi W t e).prob x .empty = 0 := by
  apply le_antisymm _ (Preparation.prob_nonneg _ _ _)
  by_contra h
  have hp := eventOneSuccessor_support J S hhi W t e x .empty (lt_of_not_ge h)
  exact hp.1 rfl

/-- Only the retained original first-NO history can yield the final EMPTY label. -/
theorem finishHistory_empty_probability {n : ℕ} (p : Parameters n) (N : ℕ)
    (x : M2Word n) (h : PivotOutput p N) :
    (finishHistory p N h).prob x .empty = if h = some none then 1 else 0 := by
  rcases h with _ | (_ | ⟨i,σ,v⟩)
  · simp [finishHistory,Preparation.pure_prob]
  · simp [finishHistory,Preparation.pure_prob]
  · cases v <;> simp [finishHistory,Preparation.pure_prob,eventOneSuccessor_empty_probability]

/-- Fresh isolation cannot create an initial EMPTY history. -/
theorem pivotContinuation_empty_probability {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (N : ℕ) (x : M2Word n) (i : Fin (N + 1)) :
    (pivotContinuation p hJ N i).prob x (some none) = if i = 0 then 1 else 0 := by
  unfold pivotContinuation
  by_cases hi : i.val = 0
  · have hi' : i = 0 := Fin.ext hi
    simp [hi',Preparation.pure_prob]
  · have hi' : i ≠ 0 := fun h => hi (congrArg Fin.val h)
    rw [ite_eq_right hi,ite_eq_right hi']
    split_ifs
    · rw [Preparation.relabel_prob]
      apply Finset.sum_eq_zero
      intro o _
      simp
    · simp [Preparation.pure_prob]

/-- The actual full sampler's EMPTY mass equals the single original factor-one
NO branch exactly, with every selected-mask and successor path accounted for. -/
theorem sampler_empty_probability {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (D : ℕ) (x : M2Word n) :
    (sampler p hJ D).prob x .empty = (boundedScalePreparation concreteFamily p D).prob x 0 := by
  rw [sampler,Preparation.bind_prob]
  simp only [finishHistory_empty_probability,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [pivotSampler,Preparation.bind_prob]
  simp only [pivotContinuation_empty_probability,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- The actual probability-weighted EMPTY verification charge uses this same
first-NO mass, rather than an independently estimated success probability. -/
theorem sampler_empty_charge {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (D : ℕ) (K : ℝ) (x : M2Word n) :
    (sampler p hJ D).prob x .empty * finalValidityCost K p.b p.J p.S x .empty =
      (boundedScalePreparation concreteFamily p D).prob x 0 *
        emptyOneValidityCost K p.b p.J p.S x := by
  rw [sampler_empty_probability]
  simp only [finalValidityCost,ite_true]

/-- A probability-one finite label determines every expected readout exactly. -/
theorem prepExpectation_of_prob_one {I A O : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Fintype O] [DecidableEq O]
    (P : Preparation I A O) (x : I → A) (o : O) (h : P.prob x o = 1) (f : O → ℝ) :
    prepExpectation P x f = f o := by
  have hz (v : O) (hv : v ≠ o) : P.prob x v = 0 := by
    have hs := P.sum_prob x
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ o),h] at hs
    have hi := Finset.single_le_sum (f := P.prob x)
      (fun j _ => P.prob_nonneg x j) (Finset.mem_erase.mpr ⟨hv,Finset.mem_univ v⟩)
    exact le_antisymm (by linarith) (P.prob_nonneg x v)
  unfold prepExpectation
  rw [Finset.sum_eq_single o]
  · rw [h,one_mul]
  · intro v _ hv
    rw [hz v hv,zero_mul]
  · simp

/-- A publicly empty carrier gives exact first-NO probability one, not merely a
high-probability negative detector guarantee. -/
theorem firstNo_empty_carrier {n : ℕ} (F : DetectorFamily) (p : Parameters n)
    (D : ℕ) (hk : p.k = 0) (x : M2Word n) :
    (boundedScalePreparation F p D).prob x 0 = 1 := by
  rw [boundedScalePreparation_first_prob,CarrierDetectorStage.preparation_prob]
  have h (σ : (p.atScale 0).Seed) :
      (maskPreparation F (p.atScale 0) σ).prob x none = 1 := by
    simp [maskPreparation,(p.atScale 0).selected_empty hk σ,Preparation.never_prob]
  simp_rw [h]
  exact stratifiedAverage_const (p.atScale 0).thinning_pos 1

/-- On a publicly empty carrier, the actual sampler performs no further work:
its exact raw charge is the original EMPTY verifier's load alone. -/
theorem sampler_charge_empty_carrier {n : ℕ} (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) (hk : p.k = 0) (K : ℝ) (x : M2Word n) :
    preparationCharge (sampler p hJ D) x (finalValidityCost K p.b p.J p.S x) =
      emptyOneValidityCost K p.b p.J p.S x := by
  have hp := firstNo_empty_carrier concreteFamily p D hk x
  have hc : (boundedScalePreparation concreteFamily p D).cost x = 0 :=
    scalePreparation_cost_empty concreteFamily p hk _ x
  have hpc : (pivotSampler p hJ D).cost x = 0 := by
    rw [pivotSampler,Preparation.bind_cost,hc,zero_add]
    change prepExpectation _ x _ = 0
    rw [prepExpectation_of_prob_one _ x 0 hp]
    simp only [pivotContinuation,Fin.val_zero,ite_true]
    rfl
  rw [sampler,preparationCharge_bind,hpc,mul_zero,zero_add]
  change prepExpectation _ x _ = _
  rw [pivotSampler,prepExpectation_bind]
  change prepExpectation _ x _ = _
  rw [prepExpectation_of_prob_one _ x 0 hp]
  simp only [pivotContinuation,Fin.val_zero,ite_true,prepExpectation_pure,
    finishHistory_empty_charge]

end MonoidProduct.FixedHeight.EligibleOneIsolation
