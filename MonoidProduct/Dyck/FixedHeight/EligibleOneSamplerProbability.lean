import MonoidProduct.Dyck.FixedHeight.EligibleOneIsolationCost
import MonoidProduct.Dyck.M2.IsolatedResetPreparation

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # The actual scale-selected fresh source-pivot sampler -/
namespace MonoidProduct.FixedHeight.EligibleOneIsolation
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped CarrierDetectorStage

/-- After a stop, sample a new mask 1024 times sparser and give its finder a
fixed enlarged public volume allowance. No previous mask is reused. -/
def stronger {n : ℕ} (p : Parameters n) (j : ℕ) : Parameters n :=
  { p with
    B := 1024 * 2 ^ j
    C := 1073741824
    thinning_pos := Nat.mul_pos (by decide) (Nat.two_pow_pos j) }

/-- A complete recorded isolation history includes the stopping scale, fresh
public mask, and actual measured physical pivot. -/
abbrev PivotHistory {n : ℕ} (p : Parameters n) (N : ℕ) :=
  Σ i : Fin N, (stronger p i.val).Seed × EligibleLabel n

/-- `none` is exhaustion; `some none` is the initial EMPTY branch; a doubly
present value records the real fresh isolation history. -/
abbrev PivotOutput {n : ℕ} (p : Parameters n) (N : ℕ) := Option (Option (PivotHistory p N))

/-- The finite operational continuation distinguishes initial EMPTY, actual
nonzero stop, and public-schedule exhaustion. -/
noncomputable def pivotContinuation {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (N : ℕ) (i : Fin (N + 1)) : Preparation (Fin n) LazyLetter (PivotOutput p N) :=
  if i.val = 0 then Preparation.pure (some none)
  else if hi : i.val < N then
    (preparation (stronger p i.val) hJ 20).relabel
      (fun o => some (some (⟨⟨i.val, hi⟩, o⟩ : PivotHistory p N)))
  else Preparation.pure none

/-- A real bounded scale detector followed by an independent stronger mask
and the concrete physical source finder. No input-specific parameter enters. -/
noncomputable def pivotSampler {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (D : ℕ) : Preparation (Fin n) LazyLetter (PivotOutput p (p.scaleDepth D)) :=
  (boundedScalePreparation concreteFamily p D).bind (pivotContinuation p hJ (p.scaleDepth D))

/-- A useful pivot history retains its actual selected `U₂` allowance and a
middle-half rank pivot among the original unmodified source starts. -/
noncomputable def GoodHistory {n : ℕ} (p : Parameters n) (N : ℕ) (x : M2Word n) :
    PivotOutput p N → Prop
  | some (some h) => GoodPivot (stronger p h.1.val) (centralStarts (sources p x)) x h.2
  | _ => False

/-- Good stop scales fall in the fixed fresh-isolation density range. -/
theorem stronger_density {n : ℕ} (p : Parameters n) {N : ℕ} (x : M2Word n)
    (i : Fin (N + 1)) (hi : GoodScale (CarrierBase.localResetCount x p.J p.S) i) :
    (1 / 262144 : ℝ) ≤ (sources (stronger p i.val) x).card / ((stronger p i.val).B : ℝ) ∧
      (sources (stronger p i.val) x).card / ((stronger p i.val).B : ℝ) ≤ 1 / 2 := by
  have h := isolationBlock_density (Nat.two_pow_pos i.val) hi.2.1 hi.2.2
  simpa only [sources_card, stronger, isolationBlock] using h

/-- Every good nonzero stop has constant actual probability of a fresh central
pivot with the selected higher-volume allowance. -/
theorem pivotContinuation_good {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (hD : CarrierDensity p.b p.J p.S) (N : ℕ) (x : M2Word n)
    (hm : 0 < CarrierBase.localResetCount x p.J p.S)
    (hV : lowerEventVolume (extendWord x) p.J p.S.starts 2 ≤ p.W)
    (i : Fin (N + 1))
    (hi : GoodScale (CarrierBase.localResetCount x p.J p.S) i ∧ 0 < i.val) :
    (1 / 4000000 : ℝ) ≤ prepEventMass (pivotContinuation p hJ N i) x (GoodHistory p N x) := by
  have hd := stronger_density p x i hi.1
  have hkW : 0 < (stronger p i.val).k + (stronger p i.val).W := by
    have hmk := CarrierBase.localResetCount_le_carrierSize x p.J p.S
    change 0 < p.k + p.W
    change CarrierBase.localResetCount x p.J p.S ≤ p.k at hmk
    omega
  have h := preparation_central_constant (stronger p i.val) hJ hD rfl x hd.1 hd.2 hkW hV
  rw [pivotContinuation, ite_eq_right (by omega : ¬ i.val = 0), dite_eq_left hi.1.1,
    prepEventMass_relabel]
  exact h

/-- The actual combined scale and fresh isolation preparation has fixed good
history mass on `U₂≤W`; the guarantee includes a genuinely central physical source. -/
theorem pivotSampler_good {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (hD : CarrierDensity p.b p.J p.S) {D : ℕ} (hcap : 1024 ≤ D)
    (ha : 0 < p.a) (hC : 64 ≤ p.C) (he : 8 ≤ p.e) (x : M2Word n)
    (hm : 0 < CarrierBase.localResetCount x p.J p.S)
    (hV : lowerEventVolume (extendWord x) p.J p.S.starts 2 ≤ p.W) :
    (1 / 5000000 : ℝ) ≤ prepEventMass (pivotSampler p hJ D) x
      (GoodHistory p (p.scaleDepth D) x) := by
  have hbase : localClosedVolume x p.J p.S ≤ lowerEventVolume (extendWord x) p.J p.S.starts 2 := by
    rw [show localClosedVolume x p.J p.S = eventVolume (extendWord x) p.J p.S.starts 0 from
      (eventVolume_zero _ _ _).symm]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by decide : 0 ∈ Finset.range 2)
  have hscale := boundedScalePreparation_good_nonzero concreteFamily p hcap ha hC he x hm
    (hbase.trans hV)
  have h := prepEventMass_bind_lower_on (boundedScalePreparation concreteFamily p D)
    (pivotContinuation p hJ (p.scaleDepth D)) x
    (fun i => GoodScale (CarrierBase.localResetCount x p.J p.S) i ∧ 0 < i.val)
    (GoodHistory p (p.scaleDepth D) x) (by norm_num : (0 : ℝ) ≤ 1 / 4000000)
    (fun i hi => pivotContinuation_good p hJ hD _ x hm hV i hi)
  exact (show (1 / 5000000 : ℝ) ≤ (1 / 4000000) *
      prepEventMass (boundedScalePreparation concreteFamily p D) x
        (fun i => GoodScale (CarrierBase.localResetCount x p.J p.S) i ∧ 0 < i.val) by
    nlinarith).trans h

end MonoidProduct.FixedHeight.EligibleOneIsolation
