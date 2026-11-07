import MonoidProduct.Dyck.FixedHeight.GeneralSamplerFinishHistory

set_option linter.style.header false
namespace MonoidProduct.FixedHeight.GeneralFinish
open MonoidProduct.M2 CarrierBase GeneralSamplerStage GeneralIsolation
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
attribute [local instance] Classical.propDecidable Classical.decEq
variable {q G Δ n : ℕ}

/-- The actual sampler also progresses on zero-source inputs, via its original
factor-one EMPTY branch. No fresh source is required in this case. -/
theorem sampler_progress_all_counts (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) {D : ℕ} (hcap : 1024 ≤ D)
    (ha : 0 < p.a) (hC : 64 ≤ p.C) (he : 8 ≤ p.e) (hkW : 0 < p.k+p.W)
    (M : ℕ) (hM : 4 ≤ M) (x : Word n)
    (hV : liftVolume (q+1) p.J p.S x ≤ p.W) :
    (1/10000000:ℝ) ≤ prepEventMass (sampler A B F p hJ D) x
      (fun o => o.Valid q p.J p.S x ∧ EligibleLiftProgress q M p.J p.S x o) := by
  rcases Nat.eq_zero_or_pos (liftCount q p.J p.S x) with hz | hp
  · have hv := (GeneralFinder.liftVolume_mono_level (Nat.le_succ q) p.J p.S x).trans hV
    have hh := boundedScalePreparation_empty A p D ha (by omega) hkW x hz hv
    have hc : (1:ℝ)/(p.C:ℝ) ≤ 1/64 := by
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hC)
    have hee : (1/2:ℝ)^p.e ≤ (1/2:ℝ)^8 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) he
    have hl : (1/10000000:ℝ) ≤ (sampler A B F p hJ D).prob x .empty := by
      rw [sampler_empty_probability]
      norm_num at hee
      linarith
    apply hl.trans
    apply prepEventMass_ge_label (sampler A B F p hJ D) x _ (EligibleLiftOutput.empty)
    constructor
    · exact hz
    · intro a
      exact Fin.elim0 a
  · exact sampler_progress_probability A B F p hJ hcap ha hC he M hM x hp hV
end MonoidProduct.FixedHeight.GeneralFinish
