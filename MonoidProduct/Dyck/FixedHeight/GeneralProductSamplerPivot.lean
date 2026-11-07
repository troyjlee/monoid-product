import MonoidProduct.Dyck.FixedHeight.GeneralProductSamplerProgress
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerPivot

set_option linter.style.header false
set_option linter.unusedSectionVars false

namespace MonoidProduct.FixedHeight.GeneralTerminal
open MonoidProduct.M2 CarrierBase CarrierThinning GeneralSamplerStage GeneralIsolation
open MonoidProduct.Infix.CappedQueryStopped
attribute [local instance] Classical.decEq Classical.propDecidable
variable {q G Δ : ℕ}

/-- Replace only the actual initial EMPTY output by the native bounded terminal.
A missing hull and schedule exhaustion both remain failure. -/
noncomputable def pivotProductFinish (hq : 0 < q) (L : NativeBlockFamily q)
    (D : LowerProductDual q) {n : ℕ} (M : ℕ) (p : Parameters G Δ n) (N : ℕ) :
    PivotOutput p N → Preparation (Fin n) LazyLetter (GeneralBoundary.HullOutput (q+1) n)
  | none => Preparation.pure none
  | some none => productTerminal hq L D M n
  | some (some h) => Preparation.pure (finalHullOutput q h.2.2)

/-- The actual scale-selected fresh pivot sampler, with exact terminal replacement.
The quantum bind retains both original scale/mask history and terminal history. -/
noncomputable def pivotProductSampler (hq : 0 < q) (D : LowerProductDual q)
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    {n : ℕ} (M : ℕ) (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (cap : ℕ) :
    Preparation (Fin n) LazyLetter (GeneralBoundary.HullOutput (q+1) n) :=
  (pivotSampler A B F p hJ cap).bind
    (pivotProductFinish hq (B q le_rfl) D M p (p.scaleDepth cap))

/-- Dense source eligibility counts precisely all physical events in the host. -/
theorem pivot_sources_dense {n : ℕ} (p : Parameters G Δ n)
    (hS : p.S.starts = p.J.positions) (x : Word n) :
    sources q p x = eventStarts (extendWord x) p.J q := by
  unfold sources eligibleEventStarts
  rw [hS]
  apply Finset.inter_eq_left.mpr
  intro i hi
  obtain ⟨e, he, hs, heJ⟩ := mem_eventStarts.mp hi
  exact mem_positions.mpr ⟨hs ▸ heJ.1, hs ▸ (event_start_le_finish he).trans_lt heJ.2⟩

/-- Every genuine central pivot history becomes a valid contracting singleton output. -/
theorem pivotProductFinish_good (hq : 0 < q) (L : NativeBlockFamily q)
    (D : LowerProductDual q) {n : ℕ} (M : ℕ) (p : Parameters G Δ n) (N : ℕ)
    (hhost : p.J = hostWindow n) (hS : p.S.starts = p.J.positions)
    (x : Word n) (o : PivotOutput p N) (ho : GoodHistory q p N x o) :
    (1:ℝ) ≤ prepEventMass (pivotProductFinish hq L D M p N o) x (productGood M x) := by
  rcases o with _ | (_ | h)
  · exact False.elim ho
  · exact False.elim ho
  · obtain ⟨_, _, e, he, hv, hc⟩ := ho
    have hgood : productGood M x (finalHullOutput q h.2.2) := by
      rw [he]
      apply productHull_central_good M x e hv.1
      change e.1.val ∈ EligibleOneIsolation.centralStarts (sources q p x) at hc
      rw [pivot_sources_dense p hS x, hhost] at hc
      exact hc
    change 1 ≤ prepEventMass (Preparation.pure (finalHullOutput q h.2.2)) x (productGood M x)
    have hh := prepEventMass_ge_label (Preparation.pure (finalHullOutput q h.2.2)) x
      (productGood M x) (finalHullOutput q h.2.2) hgood
    simpa only [Preparation.pure_prob, ite_true] using hh

/-- Raw good pivot mass is preserved by actual terminal replacement, with no
assumption on any incorrect pivot or terminal output. -/
theorem pivotProductSampler_good_mass (hq : 0 < q) (D : LowerProductDual q)
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    {n : ℕ} (M : ℕ) (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (cap : ℕ)
    (hhost : p.J = hostWindow n) (hS : p.S.starts = p.J.positions) (x : Word n) :
    prepEventMass (pivotSampler A B F p hJ cap) x (GoodHistory q p (p.scaleDepth cap) x) ≤
      prepEventMass (pivotProductSampler hq D A B F M p hJ cap) x (productGood M x) := by
  have h := prepEventMass_bind_lower_on (pivotSampler A B F p hJ cap)
    (pivotProductFinish hq (B q le_rfl) D M p (p.scaleDepth cap)) x
    (GoodHistory q p (p.scaleDepth cap) x) (productGood M x)
    (by norm_num : (0:ℝ) ≤ 1)
    (fun o ho => pivotProductFinish_good hq (B q le_rfl) D M p _ hhost hS x o ho)
  simpa only [one_mul, pivotProductSampler] using h

/-- Positive-count inputs receive the actual sampler's constant valid progress
mass under the explicit physical higher-volume bound. -/
theorem pivotProductSampler_good_positive (hq : 0 < q) (D : LowerProductDual q)
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    {n : ℕ} (M : ℕ) (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) {cap : ℕ}
    (hcap : 1024 ≤ cap) (ha : 0 < p.a) (hC : 64 ≤ p.C) (he : 8 ≤ p.e)
    (hhost : p.J = hostWindow n) (hS : p.S.starts = p.J.positions) (x : Word n)
    (hm : 0 < liftCount q p.J p.S x) (hV : liftVolume (q+1) p.J p.S x ≤ p.W) :
    (1/5000000:ℝ) ≤
      prepEventMass (pivotProductSampler hq D A B F M p hJ cap) x (productGood M x) :=
  (pivotSampler_good A B F p hJ hcap ha hC he x hm hV).trans
    (pivotProductSampler_good_mass hq D A B F M p hJ cap hhost hS x)

/-- The recorded EMPTY probability is exactly the actual first-NO probability;
neither exhausted schedules nor missing finder outputs contribute to it. -/
theorem pivotSampler_empty_prob
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    {n : ℕ} (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (cap : ℕ) (x : Word n) :
    (pivotSampler A B F p hJ cap).prob x (some none) =
      (boundedScalePreparation A p cap).prob x 0 := by
  rw [pivotSampler, Preparation.bind_prob]
  rw [Finset.sum_eq_single 0]
  · simp [pivotContinuation, Preparation.pure_prob]
  · intro i _ hi
    have hiv : i.val ≠ 0 := fun h => hi (Fin.ext h)
    rw [pivotContinuation, ite_eq_right hiv]
    split_ifs
    · simp [Preparation.relabel_prob]
    · simp [Preparation.pure_prob]
  · simp

/-- Terminal replacement preserves first-NO mass times the native 15/16
small-count guarantee, independently of all other recorded outcomes. -/
theorem pivotProductSampler_good_terminal (hq : 0 < q) (D : LowerProductDual q)
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    {n : ℕ} (M : ℕ) (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (cap : ℕ)
    (x : Word n) (hsmall : finiteEventCount q x < M) :
    (boundedScalePreparation A p cap).prob x 0 * (1-(1/16:ℝ)) ≤
      prepEventMass (pivotProductSampler hq D A B F M p hJ cap) x (productGood M x) := by
  rw [← pivotSampler_empty_prob A B F p hJ cap x]
  rw [pivotProductSampler, prepEventMass_bind]
  have h := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun o => (pivotSampler A B F p hJ cap).prob x o *
      prepEventMass (pivotProductFinish hq (B q le_rfl) D M p (p.scaleDepth cap) o) x (productGood M x))
    (fun o _ => mul_nonneg ((pivotSampler A B F p hJ cap).prob_nonneg x o)
      (prepEventMass_bounds _ _ _).1) (Finset.mem_univ (some none))
  apply le_trans ?_ h
  exact mul_le_mul_of_nonneg_left (productTerminal_good_mass hq (B q le_rfl) D M n x hsmall)
    ((pivotSampler A B F p hJ cap).prob_nonneg x (some none))

/-- Exact charge of the real recorded pivot sampler and terminal replacement.
This keeps the growing-height error powers inside the true EMPTY probability. -/
theorem pivotProductSampler_charge (hq : 0 < q) (D : LowerProductDual q)
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    {n : ℕ} (M : ℕ) (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi) (cap : ℕ)
    (x : Word n) :
    preparationCharge (pivotProductSampler hq D A B F M p hJ cap) x
      (finalValidityCost (B q le_rfl) D M) =
      2 * (pivotSampler A B F p hJ cap).cost x +
        ∑ o, (pivotSampler A B F p hJ cap).prob x o *
          preparationCharge (pivotProductFinish hq (B q le_rfl) D M p (p.scaleDepth cap) o) x
            (finalValidityCost (B q le_rfl) D M) := by
  exact preparationCharge_bind _ _ x _

/-- All nonterminal histories incur only their actual signed-hull span verifier,
even when the measured event claim is false. -/
theorem pivotProductFinish_hull_charge (hq : 0 < q) (L : NativeBlockFamily q)
    (D : LowerProductDual q) {n : ℕ} (M : ℕ) (p : Parameters G Δ n) (N : ℕ)
    (h : PivotHistory p N) (x : Word n) :
    preparationCharge (pivotProductFinish hq L D M p N (some (some h))) x
      (finalValidityCost L D M) =
      match h.2.2 with
      | none => 0
      | some e => eventValidityConstant D * Real.sqrt (eventHullWidth e.1 e.2.1:ℝ) := by
  change preparationCharge (Preparation.pure (finalHullOutput q h.2.2)) x _ = _
  change 2 * (0:ℝ) + MonoidProduct.ColoredInversion.prepExpectation
    (Preparation.pure (finalHullOutput q h.2.2)) x (finalValidityCost L D M) = _
  rw [MonoidProduct.ColoredInversion.prepExpectation_pure]
  cases he : h.2.2 <;> simp [finalHullOutput, finalHullLabel, finalValidityCost]


/-- Dense original eligibility identifies the actual global event count. -/
theorem finiteEventCount_eq_sources {n : ℕ} (p : Parameters G Δ n)
    (hhost : p.J = hostWindow n) (hS : p.S.starts = p.J.positions) (x : Word n) :
    finiteEventCount q x = liftCount q p.J p.S x := by
  change (eventStarts (extendWord x) (hostWindow n) q).card = (sources q p x).card
  rw [pivot_sources_dense p hS x, hhost]

/-- The actual product sampler has uniform valid progress mass on every input,
including zero source count, under its original explicit physical volume promise. -/
theorem pivotProductSampler_good (hq : 0 < q) (D : LowerProductDual q)
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    {n : ℕ} (M : ℕ) (hM : 0 < M) (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi)
    {cap : ℕ} (hcap : 1024 ≤ cap) (ha : 0 < p.a) (hC : 64 ≤ p.C) (he : 8 ≤ p.e)
    (hkW : 0 < p.k + p.W) (hhost : p.J = hostWindow n)
    (hS : p.S.starts = p.J.positions) (x : Word n)
    (hV : liftVolume (q+1) p.J p.S x ≤ p.W) :
    (1/5000000:ℝ) ≤
      prepEventMass (pivotProductSampler hq D A B F M p hJ cap) x (productGood M x) := by
  rcases Nat.eq_zero_or_pos (liftCount q p.J p.S x) with hz | hp
  · have hv := (GeneralFinder.liftVolume_mono_level (Nat.le_succ q) p.J p.S x).trans hV
    have hempty := boundedScalePreparation_empty A p cap ha (by omega) hkW x hz hv
    have hCR : (64:ℝ) ≤ p.C := by exact_mod_cast hC
    have hi : 1 / (p.C:ℝ) ≤ 1/64 := one_div_le_one_div_of_le (by norm_num) hCR
    have hpow : (1/2:ℝ)^p.e ≤ (1/2:ℝ)^8 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) he
    norm_num at hpow
    have hprob : (4/5:ℝ) ≤ (boundedScalePreparation A p cap).prob x 0 := by linarith
    have hsmall : finiteEventCount q x < M := by
      rw [finiteEventCount_eq_sources p hhost hS x, hz]
      exact hM
    have hterm := pivotProductSampler_good_terminal hq D A B F M p hJ cap x hsmall
    nlinarith
  · exact pivotProductSampler_good_positive hq D A B F M p hJ hcap ha hC he hhost hS x hp hV

end MonoidProduct.FixedHeight.GeneralTerminal
