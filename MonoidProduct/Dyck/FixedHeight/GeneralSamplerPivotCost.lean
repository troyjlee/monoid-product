import MonoidProduct.Dyck.FixedHeight.GeneralSamplerFinishScaleCharge
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerCostConfigured

set_option linter.style.header false
namespace MonoidProduct.FixedHeight.GeneralIsolation
open MonoidProduct.M2 CarrierBase GeneralSamplerStage
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
attribute [local instance] Classical.propDecidable Classical.decEq
variable {q G Δ n : ℕ}

/-- Actual work at the fresh physical scale. The dependence on `bB` is retained;
it must not be replaced by a scale-independent constant. -/
noncomputable def freshCost (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (i : ℕ) : ℝ :=
  GeneralFinder.workCoefficient B F (stronger p i).scale q le_rfl *
    ((GeneralFinder.finderRounds (Δ+2) q:ℝ)+64) *
    finderRoot p.J.length (allowance (stronger p i))

theorem freshCost_nonneg (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (i : ℕ) : 0 ≤ freshCost B F p i := by
  unfold freshCost
  positivity [GeneralFinder.workCoefficient_nonneg B F (stronger p i).scale q le_rfl,
    finderRoot_nonneg p.J.length (allowance (stronger p i))]

/-- Every nonexhausted branch is bounded by the real fresh finder cap. -/
theorem pivotContinuation_cost_cap (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (N : ℕ) (i : Fin N) (x : Word n) :
    (pivotContinuation B F p hJ N i.castSucc).cost x ≤ freshCost B F p i.val := by
  by_cases hi : i.val = 0
  · simp only [pivotContinuation,Fin.val_castSucc,hi,ite_true,Preparation.pure]
    exact freshCost_nonneg B F p 0
  · simp only [pivotContinuation,Fin.val_castSucc,hi,ite_false,i.isLt,dite_true,
      Preparation.relabel]
    exact preparation_cost_cap B F (stronger p i.val) hJ _ x

/-- Exact first-NO weights, including early stopping on erroneous outcomes,
average the full physical-scale finder costs on every input. -/
theorem pivotSampler_cost_weighted (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) (x : Word n) :
    (pivotSampler A B F p hJ D).cost x ≤ (boundedScalePreparation A p D).cost x +
      ∑ i : Fin (p.scaleDepth D), (boundedScalePreparation A p D).prob x i.castSucc *
        freshCost B F p i.val := by
  have hn : p.scaleDepth D ≠ 0 := by dsimp [Parameters.scaleDepth]; omega
  rw [pivotSampler,Preparation.bind_cost,Fin.sum_univ_castSucc]
  simp only [pivotContinuation,Fin.val_last,hn,ite_false,lt_self_iff_false,dite_false,
    Preparation.pure,mul_zero,add_zero]
  apply add_le_add_right
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pivotContinuation_cost_cap B F p hJ _ i x) (Preparation.prob_nonneg _ _ _)
/-- Public volume rounding separates the retained finder coefficient at `bB`
from the exact inverse-quarter thinning gain. This bound is unconditional in
source count and input correctness. -/
theorem freshCost_normalized (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (D : ℕ) (hD : 0 < D) (hk : 0 < p.k)
    (i : Fin (p.scaleDepth D)) :
    freshCost B F p i.val ≤
      GeneralFinder.workCoefficient B F (stronger p i.val).scale q le_rfl *
      ((GeneralFinder.finderRounds (Δ+2) q:ℝ)+64) *
      (((G:ℝ)+1)*(1+(1073741824:ℝ)+3*(2048*D))) *
      CarrierDetectorStage.volumeScale p.b p.k p.W *
      (((stronger p i.val).B:ℝ)^(-1/4:ℝ)) := by
  have hr := GeneralFinish.finderRoot_volumeScale (stronger p i.val) (2048*D)
    (GeneralFinish.stronger_block_cap p D hD hk i)
  have hn : 0 ≤ GeneralFinder.workCoefficient B F (stronger p i.val).scale q le_rfl *
      ((GeneralFinder.finderRounds (Δ+2) q:ℝ)+64) := by
    positivity [GeneralFinder.workCoefficient_nonneg B F (stronger p i.val).scale q le_rfl]
  have hm := mul_le_mul_of_nonneg_left hr hn
  unfold freshCost
  convert hm using 1 <;> simp only [stronger,Parameters.k,Nat.cast_mul,Nat.cast_ofNat] <;> ring

end MonoidProduct.FixedHeight.GeneralIsolation
