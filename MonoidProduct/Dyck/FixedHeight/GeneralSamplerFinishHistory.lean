import MonoidProduct.Dyck.FixedHeight.GeneralSamplerFinishProgress
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerPivot

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual scale-selected all-height sampler with original-eligibility progress -/
namespace MonoidProduct.FixedHeight.GeneralFinish
open MonoidProduct.M2 CarrierBase CarrierThinning GeneralSamplerStage GeneralIsolation
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
open EligibleOneIsolation (centralStarts)
attribute [local instance] Classical.propDecidable Classical.decEq
variable {q G Δ n : ℕ}

/-- Finish a recorded scale-selected history. Only the original initial NO
branch emits EMPTY; exhaustion and absent isolated pivots fail. -/
noncomputable def finishHistory (B : NativeBlockFamily q) (p : Parameters G Δ n) (N : ℕ) :
    PivotOutput p N → Preparation (Fin n) LazyLetter (EligibleLiftOutput n)
  | none => Preparation.pure .fail
  | some none => Preparation.pure .empty
  | some (some h) => finishPivot B (stronger p h.1.val) h.2

/-- Fully constructed raw eligible-lift sampler at every source height: actual
scale detection, fresh isolation, physical extremal finding, and true successor. -/
noncomputable def sampler (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) :
    Preparation (Fin n) LazyLetter (EligibleLiftOutput n) :=
  (pivotSampler A B F p hJ D).bind (finishHistory (B q le_rfl) p (p.scaleDepth D))

/-- Each real central scale-selected history remains central and originally
eligible with at least half probability after its fresh successor search. -/
theorem finishHistory_good (B : NativeBlockFamily q) (p : Parameters G Δ n) (N : ℕ)
    (x : Word n) (h : PivotOutput p N) (hh : GoodHistory q p N x h) :
    (1/2:ℝ) ≤ prepEventMass (finishHistory B p N h) x (CentralLift q p.J p.S x) := by
  rcases h with _ | (_ | ⟨i,σ,v⟩)
  · exact hh.elim
  · exact hh.elim
  · exact finishPivot_good B (stronger p i.val) x (σ,v) hh

/-- Concrete constant central valid-output probability on the higher-volume
promise; no sampler-success or query-cost assumption is introduced. -/
theorem sampler_central_probability (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) {D : ℕ} (hcap : 1024 ≤ D)
    (ha : 0 < p.a) (hC : 64 ≤ p.C) (he : 8 ≤ p.e) (x : Word n)
    (hm : 0 < liftCount q p.J p.S x) (hV : liftVolume (q+1) p.J p.S x ≤ p.W) :
    (1/10000000:ℝ) ≤ prepEventMass (sampler A B F p hJ D) x (CentralLift q p.J p.S x) := by
  have hp := pivotSampler_good A B F p hJ hcap ha hC he x hm hV
  have h := prepEventMass_bind_lower_on (pivotSampler A B F p hJ D)
    (finishHistory (B q le_rfl) p (p.scaleDepth D)) x
    (GoodHistory q p (p.scaleDepth D) x) (CentralLift q p.J p.S x)
    (by norm_num : (0:ℝ) ≤ 1/2) (fun h hh => finishHistory_good (B q le_rfl) p _ x h hh)
  exact (show (1/10000000:ℝ) ≤ (1/2)*prepEventMass (pivotSampler A B F p hJ D) x
    (GoodHistory q p (p.scaleDepth D) x) by linarith).trans h

/-- The actual all-height sampler supplies a fixed mass of outputs satisfying
both exact original-family validity and the actual recursive progress predicate. -/
theorem sampler_progress_probability (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) {D : ℕ} (hcap : 1024 ≤ D)
    (ha : 0 < p.a) (hC : 64 ≤ p.C) (he : 8 ≤ p.e) (M : ℕ) (hM : 4 ≤ M) (x : Word n)
    (hm : 0 < liftCount q p.J p.S x) (hV : liftVolume (q+1) p.J p.S x ≤ p.W) :
    (1/10000000:ℝ) ≤ prepEventMass (sampler A B F p hJ D) x
      (fun o => o.Valid q p.J p.S x ∧ EligibleLiftProgress q M p.J p.S x o) := by
  apply (sampler_central_probability A B F p hJ hcap ha hC he x hm hV).trans
  apply prepEventMass_mono
  exact fun o ho => ⟨ho.1,ho.progress p.J p.S x M hM o⟩

/-- No actual all-height successor path can emit EMPTY, even off promise. -/
theorem generalSuccessor_empty_probability (B : NativeBlockFamily q) (J : Window)
    (S : PublicMask) (hhi : J.hi ≤ n) (W t : ℕ) (e : SourceHull n) (x : Word n) :
    (generalSuccessor B J S hhi W t e).prob x .empty = 0 := by
  unfold generalSuccessor
  split_ifs
  · rw [Preparation.relabel_prob]
    apply Finset.sum_eq_zero
    intro o _
    simp [classifyEventOneSuccessor_ne_empty]
  · simp [Preparation.pure_prob]

/-- Only the initial original-mask NO history can produce final EMPTY. -/
theorem finishHistory_empty_probability (B : NativeBlockFamily q) (p : Parameters G Δ n)
    (N : ℕ) (x : Word n) (h : PivotOutput p N) :
    (finishHistory B p N h).prob x .empty = if h = some none then 1 else 0 := by
  rcases h with _ | (_ | ⟨i,σ,v⟩)
  · simp [finishHistory,Preparation.pure_prob]
  · simp [finishHistory,Preparation.pure_prob]
  · cases v <;> simp [finishHistory,finishPivot,Preparation.pure_prob,generalSuccessor_empty_probability]

/-- Fresh scale-selected isolation never invents an initial NO history. -/
theorem pivotContinuation_empty_probability (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (N : ℕ) (x : Word n) (i : Fin (N+1)) :
    (pivotContinuation B F p hJ N i).prob x (some none) = if i = 0 then 1 else 0 := by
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

/-- Exact EMPTY law for the actual raw sampler: its mass is precisely the
original factor-one detector's first-NO mass, with all later paths excluded. -/
theorem sampler_empty_probability (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (D : ℕ) (x : Word n) :
    (sampler A B F p hJ D).prob x .empty = (boundedScalePreparation A p D).prob x 0 := by
  rw [sampler,Preparation.bind_prob]
  simp only [finishHistory_empty_probability,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [pivotSampler,Preparation.bind_prob]
  simp only [pivotContinuation_empty_probability,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end MonoidProduct.FixedHeight.GeneralFinish
