import MonoidProduct.Dyck.FixedHeight.GeneralProductSamplerPivot

set_option linter.style.header false
set_option linter.unusedSectionVars false

namespace MonoidProduct.FixedHeight.GeneralTerminal
open MonoidProduct.M2 CarrierBase GeneralSamplerStage
open MonoidProduct.Infix.CappedQueryStopped
variable {q G Δ : ℕ}

/-- The concrete physical pivot/product sampler supplies exact boundary Gram data
once its actual probability-weighted charge estimate is proved. Validity, progress,
terminal correctness, rank-one semantics and all finite query matrices are constructed. -/
theorem exists_separatorGramData_of_pivotSampler (hq : 0 < q) (D : LowerProductDual q)
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    {n : ℕ} (M : ℕ) (hM : 0 < M) (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi)
    {cap : ℕ} (hcap : 1024 ≤ cap) (ha : 0 < p.a) (hC : 64 ≤ p.C) (he : 8 ≤ p.e)
    (hkW : 0 < p.k + p.W) (hhost : p.J = hostWindow n)
    (hS : p.S.starts = p.J.positions) (hV : ∀ x : Word n, liftVolume (q+1) p.J p.S x ≤ p.W)
    (ε C : ℝ)
    (hbudget : ∀ x, preparationCharge (pivotProductSampler hq D A B F M p hJ cap) x
      (finalValidityCost (B q le_rfl) D M) ≤
      C * Real.sqrt (n:ℝ) * countEnvelope ε (finiteEventCount q x)) :
    Nonempty (GeneralBoundary.SeparatorGramData (k:=q+1) (finiteEventCount q) n M ε
      (C / (1/5000000)) (1/5000000)) := by
  apply exists_separatorGramData_of_preparation hq (B q le_rfl) D M
    (pivotProductSampler hq D A B F M p hJ cap) ε C (1/5000000) (1/5000000) (by norm_num)
  · intro x
    exact (pivotProductSampler_good hq D A B F M hM p hJ hcap ha hC he hkW hhost hS x (hV x)).trans
      (prepEventMass_mono _ _ (fun _ h => h.1))
  · intro x _
    exact pivotProductSampler_good hq D A B F M hM p hJ hcap ha hC he hkW hhost hS x (hV x)
  · exact hbudget

end MonoidProduct.FixedHeight.GeneralTerminal
