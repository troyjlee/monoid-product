import MonoidProduct.Dyck.FixedHeight.GeneralSamplerIsolationProbability
import MonoidProduct.Dyck.FixedHeight.GeneralFinderConfidence
import MonoidProduct.Dyck.M2.IsolatedResetPreparation

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # The actual scale-selected fresh source-pivot sampler -/
namespace MonoidProduct.FixedHeight.GeneralIsolation
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped GeneralSamplerStage

attribute [local instance] Classical.propDecidable Classical.decEq

variable {q G Δ : ℕ}

/-- After a stop, sample a new mask 1024 times sparser and give its finder a
fixed enlarged public volume allowance. No previous mask is reused. -/
def stronger {n : ℕ} (p : Parameters G Δ n) (j : ℕ) : Parameters G Δ n :=
  { p with
    B := 1024 * 2 ^ j
    C := 1073741824
    thinning_pos := Nat.mul_pos (by decide) (Nat.two_pow_pos j) }

/-- A complete recorded isolation history includes the stopping scale, fresh
public mask, and actual measured physical pivot. -/
abbrev PivotHistory {n : ℕ} (p : Parameters G Δ n) (N : ℕ) :=
  Σ i : Fin N, (stronger p i.val).Seed × Option (SourceHull n)

/-- `none` is exhaustion; `some none` is the initial EMPTY branch; a doubly
present value records the real fresh isolation history. -/
abbrev PivotOutput {n : ℕ} (p : Parameters G Δ n) (N : ℕ) := Option (Option (PivotHistory p N))

/-- The finite operational continuation distinguishes initial EMPTY, actual
nonzero stop, and public-schedule exhaustion. -/
noncomputable def pivotContinuation (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4 * G) (Δ + 2)) {n : ℕ} (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi)
    (N : ℕ) (i : Fin (N + 1)) : Preparation (Fin n) LazyLetter (PivotOutput p N) :=
  if i.val = 0 then Preparation.pure (some none)
  else if hi : i.val < N then
    (preparation B F (stronger p i.val) hJ (GeneralFinder.finderRounds (Δ + 2) q)).relabel
      (fun o => some (some (⟨⟨i.val, hi⟩, o⟩ : PivotHistory p N)))
  else Preparation.pure none

/-- A real bounded scale detector followed by an independent stronger mask
and the concrete physical source finder. No input-specific parameter enters. -/
noncomputable def pivotSampler (A : DetectorFamily q (4 * G) (Δ + 2)) (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4 * G) (Δ + 2)) {n : ℕ} (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi)
    (D : ℕ) : Preparation (Fin n) LazyLetter (PivotOutput p (p.scaleDepth D)) :=
  (boundedScalePreparation A p D).bind (pivotContinuation B F p hJ (p.scaleDepth D))

/-- A useful pivot history retains its actual selected `U₂` allowance and a
middle-half rank pivot among the original unmodified source starts. -/
noncomputable def GoodHistory (q : ℕ) {n : ℕ} (p : Parameters G Δ n) (N : ℕ) (x : M2Word n) :
    PivotOutput p N → Prop
  | some (some h) => GoodPivot q (stronger p h.1.val) (EligibleOneIsolation.centralStarts (sources q p x)) x h.2
  | _ => False

/-- Good stop scales fall in the fixed fresh-isolation density range. -/
theorem stronger_density {n : ℕ} (p : Parameters G Δ n) {N : ℕ} (x : M2Word n)
    (i : Fin (N + 1)) (hi : GoodScale (liftCount q p.J p.S x) i) :
    (1 / 262144 : ℝ) ≤ (sources q (stronger p i.val) x).card / ((stronger p i.val).B : ℝ) ∧
      (sources q (stronger p i.val) x).card / ((stronger p i.val).B : ℝ) ≤ 1 / 2 := by
  have h := isolationBlock_density (Nat.two_pow_pos i.val) hi.2.1 hi.2.2
  simpa only [sources_card, stronger, isolationBlock] using h

/-- Every good nonzero stop has constant actual probability of a fresh central
pivot with the selected higher-volume allowance. -/
theorem pivotContinuation_good (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4 * G) (Δ + 2)) {n : ℕ} (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi)
    (N : ℕ) (x : M2Word n)
    (hm : 0 < liftCount q p.J p.S x)
    (hV : liftVolume (q + 1) p.J p.S x ≤ p.W)
    (i : Fin (N + 1))
    (hi : GoodScale (liftCount q p.J p.S x) i ∧ 0 < i.val) :
    (1 / 4000000 : ℝ) ≤ prepEventMass (pivotContinuation B F p hJ N i) x (GoodHistory q p N x) := by
  have hd := stronger_density p x i hi.1
  have hkW : 0 < (stronger p i.val).k + (stronger p i.val).W := by
    have hmk := liftCount_le_carrierSize (q := q) p.J p.S x
    change 0 < p.k + p.W
    change liftCount q p.J p.S x ≤ p.k at hmk
    omega
  have h := preparation_central_constant B F (stronger p i.val) hJ rfl
    (GeneralFinder.finderRounds (Δ + 2) q)
    ((GeneralFinder.finderRounds_error (Δ + 2) q).trans (by norm_num)) x hd.1 hd.2 hkW hV
  rw [pivotContinuation, ite_eq_right (by omega : ¬ i.val = 0), dite_eq_left hi.1.1,
    prepEventMass_relabel]
  exact h

/-- The actual combined scale and fresh isolation preparation has fixed good
history mass on `U₂≤W`; the guarantee includes a genuinely central physical source. -/
theorem pivotSampler_good (A : DetectorFamily q (4 * G) (Δ + 2)) (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4 * G) (Δ + 2)) {n : ℕ} (p : Parameters G Δ n) (hJ : p.J.lo ≤ p.J.hi)
    {D : ℕ} (hcap : 1024 ≤ D)
    (ha : 0 < p.a) (hC : 64 ≤ p.C) (he : 8 ≤ p.e) (x : M2Word n)
    (hm : 0 < liftCount q p.J p.S x)
    (hV : liftVolume (q + 1) p.J p.S x ≤ p.W) :
    (1 / 5000000 : ℝ) ≤ prepEventMass (pivotSampler A B F p hJ D) x
      (GoodHistory q p (p.scaleDepth D) x) := by
  have hbase : liftVolume q p.J p.S x ≤ liftVolume (q + 1) p.J p.S x :=
    GeneralFinder.liftVolume_mono_level (Nat.le_succ q) _ _ x
  have hscale := boundedScalePreparation_good_nonzero A p hcap ha hC he x hm
    (hbase.trans hV)
  have h := prepEventMass_bind_lower_on (boundedScalePreparation A p D)
    (pivotContinuation B F p hJ (p.scaleDepth D)) x
    (fun i => GoodScale (liftCount q p.J p.S x) i ∧ 0 < i.val)
    (GoodHistory q p (p.scaleDepth D) x) (by norm_num : (0 : ℝ) ≤ 1 / 4000000)
    (fun i hi => pivotContinuation_good B F p hJ _ x hm hV i hi)
  exact (show (1 / 5000000 : ℝ) ≤ (1 / 4000000) *
      prepEventMass (boundedScalePreparation A p D) x
        (fun i => GoodScale (liftCount q p.J p.S x) i ∧ 0 < i.val) by
    nlinarith).trans h

end MonoidProduct.FixedHeight.GeneralIsolation
