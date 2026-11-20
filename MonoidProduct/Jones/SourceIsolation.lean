/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.Overlap
import MonoidProduct.Jones.SamplerPurification
import MonoidProduct.Infix.CappedQueryAdaptive
import MonoidProduct.Dyck.FixedHeight.CarrierThinningProbability

/-!
# Fresh public-mask isolation of physical Jones source hulls

The public mask is an actual query-free retained-history preparation. Sources
are a fixed finite family of physical hulls whose starts lie in the public
base. Their mathematical description never enters the random-mask algorithm.
We prove the exact unconditional outgoing-weight average and the probability
of uniquely isolating a source in a designated central subset while meeting a
volume allowance. Hulls may overlap and several starts may occupy one block.

The module also gives the exact all-output charge ledger and a success bound
for any supplied finite finder after the fresh mask. Constructing a Jones
finder and proving its conditional correctness remain separate obligations.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.SourceIsolation

open Finset MonoidProduct.M2 MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.Infix.CappedQueryStopped SamplerPurification
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- The original physical addresses of a finite source family. -/
def starts (R : Finset Hull) : Finset ℕ := R.image Hull.start

/-- A fixed eligible source family after public thinning. No hull is shortened. -/
noncomputable def selectedSources {P : Finset ℕ} {B : ℕ} (R : Finset Hull)
    (hB : 0 < B) (σ : Mask P B) : Finset Hull :=
  R.filter fun e => e.start ∈ selectedCarrier P hB σ

/-- Total fixed outgoing weight, or physical span, attached to source hulls. -/
noncomputable def sourceWeight (R : Finset Hull) (w : Hull → ℝ) : ℝ := ∑ e ∈ R, w e

/-- Distinct physical starts preserve the size of the source family. -/
theorem starts_card {R : Finset Hull}
    (hinj : ∀ e ∈ R, ∀ f ∈ R, e.start = f.start → e = f) :
    (starts R).card = R.card := by
  apply Finset.card_image_iff.mpr
  exact hinj

/-- Unique isolation of the physical start is unique isolation of the entire
source record, provided distinct sources have distinct starts. -/
theorem selectedSources_singleton_iff {P : Finset ℕ} {B : ℕ}
    (R C : Finset Hull) (hB : 0 < B) (σ : Mask P B)
    (hCR : C ⊆ R)
    (hinj : ∀ e ∈ R, ∀ f ∈ R, e.start = f.start → e = f) :
    (∃ e ∈ C, selectedSources R hB σ = {e}) ↔
      IsolatesIn hB σ (starts R) (starts C) := by
  classical
  constructor
  · rintro ⟨e, he, hsel⟩
    have heSel : e ∈ selectedSources R hB σ := hsel.symm ▸ mem_singleton_self e
    refine ⟨e.start, mem_image.mpr ⟨e, he, rfl⟩, (mem_filter.mp heSel).2, ?_⟩
    intro j hj hjσ
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hj
    have hfSel : f ∈ selectedSources R hB σ := mem_filter.mpr ⟨hf, hjσ⟩
    rw [hsel, mem_singleton] at hfSel
    exact congrArg Hull.start hfSel
  · rintro ⟨i, hi, hiσ, hiso⟩
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    refine ⟨e, he, ?_⟩
    ext f
    simp only [selectedSources, mem_filter, mem_singleton]
    constructor
    · rintro ⟨hf, hfσ⟩
      exact hinj f hf e (hCR he) (hiso f.start (mem_image.mpr ⟨f, hf, rfl⟩) hfσ)
    · rintro rfl
      exact ⟨hCR he, hiσ⟩

/-- Unconditional outgoing volume thins by exactly `1/B`, including padded
null slots. There is no conditioning on isolation or finder success. -/
theorem selected_sourceWeight_average {P : Finset ℕ} {B : ℕ}
    (R : Finset Hull) (hB : 0 < B) (w : Hull → ℝ)
    (hRP : ∀ e ∈ R, e.start ∈ P) :
    stratifiedAverage (fun σ : Mask P B => sourceWeight (selectedSources R hB σ) w) =
      sourceWeight R w / (B : ℝ) := by
  classical
  have he (σ : Mask P B) : sourceWeight (selectedSources R hB σ) w =
      ∑ e ∈ R, w e * (if e.start ∈ selectedCarrier P hB σ then 1 else 0) := by
    simp only [sourceWeight, selectedSources, sum_filter]
    apply sum_congr rfl
    intro e _
    split_ifs <;> simp
  simp_rw [he]
  rw [stratifiedAverage_sum]
  simp_rw [stratifiedAverage_mul]
  calc
    _ = ∑ e ∈ R, w e / (B : ℝ) := by
      apply sum_congr rfl
      intro e heR
      rw [selectedCarrier_probability hB (hRP e heR)]
      ring
    _ = _ := (sum_div R w (B : ℝ)).symm

/-- A fresh mask has one designated source and meets the outgoing allowance. -/
def GoodMask {P : Finset ℕ} {B : ℕ} (R C : Finset Hull) (hB : 0 < B)
    (w : Hull → ℝ) (W : ℝ) (σ : Mask P B) : Prop :=
  (∃ e ∈ C, selectedSources R hB σ = {e}) ∧ sourceWeight (selectedSources R hB σ) w ≤ W

/-- The genuine low-volume isolation probability subtracts an unconditional
Markov loss from the central-isolation lower bound. Starts need not occupy
different blocks, and hull interiors need not be disjoint. -/
theorem goodMask_probability_lower {P : Finset ℕ} {B : ℕ}
    (R C : Finset Hull) (hB : 0 < B) (w : Hull → ℝ) (W : ℝ)
    (hRP : ∀ e ∈ R, e.start ∈ P) (hCR : C ⊆ R)
    (hinj : ∀ e ∈ R, ∀ f ∈ R, e.start = f.start → e = f)
    (hw : ∀ e ∈ R, 0 ≤ w e) (hW : 0 < W) :
    ((C.card : ℝ) / B) * (1 - (R.card : ℝ) / B) - sourceWeight R w / B / W ≤
      stratifiedAverage (fun σ : Mask P B => if GoodMask R C hB w W σ then 1 else 0) := by
  classical
  have hstarts : starts R ⊆ P := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    exact hRP e he
  have hsubset : starts C ⊆ starts R := Finset.image_subset_image hCR
  have hi := isolation_probability_lower hB hstarts hsubset
  rw [starts_card hinj, starts_card (fun e he f hf => hinj e (hCR he) f (hCR hf))] at hi
  have hp := stratifiedAverage_mono (fun σ : Mask P B => show
      (if IsolatesIn hB σ (starts R) (starts C) then (1 : ℝ) else 0) -
        (1 / W) * sourceWeight (selectedSources R hB σ) w ≤
      (if GoodMask R C hB w W σ then (1 : ℝ) else 0) from by
    have hv : 0 ≤ sourceWeight (selectedSources R hB σ) w :=
      sum_nonneg (fun e he => hw e (mem_filter.mp he).1)
    have hv' : 0 ≤ (1 / W) * sourceWeight (selectedSources R hB σ) w := by positivity
    by_cases hiso : IsolatesIn hB σ (starts R) (starts C)
    · rw [ite_eq_left hiso]
      by_cases hvol : sourceWeight (selectedSources R hB σ) w ≤ W
      · have hg : GoodMask R C hB w W σ :=
          ⟨(selectedSources_singleton_iff R C hB σ hCR hinj).mpr hiso, hvol⟩
        rw [ite_eq_left hg]
        linarith
      · have hn : ¬ GoodMask R C hB w W σ := fun h => hvol h.2
        rw [ite_eq_right hn]
        have hd : 1 ≤ (1 / W) * sourceWeight (selectedSources R hB σ) w := by
          simpa only [one_div_mul_eq_div] using (one_le_div hW).mpr (le_of_not_ge hvol)
        linarith
    · rw [ite_eq_right hiso]
      split_ifs <;> linarith)
  rw [stratifiedAverage_sub, stratifiedAverage_mul, selected_sourceWeight_average R hB w hRP] at hp
  have he : (1 / W) * (sourceWeight R w / (B : ℝ)) = sourceWeight R w / B / W := by ring
  rw [he] at hp
  linarith

variable {I S O : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O]

private theorem uniform_sum (P : Finset ℕ) {B : ℕ} (hB : 0 < B) :
    (∑ _ : Mask P B, (Fintype.card (Mask P B) : ℝ)⁻¹) = 1 := by
  let : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  have hc : (Fintype.card (Mask P B) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hc

/-- Actual zero-query preparation of a fresh padded public mask. Its algorithm
uses only the public base and block size, not the source locations or volume. -/
noncomputable def freshMask (P : Finset ℕ) {B : ℕ} (hB : 0 < B) :
    Preparation I S (Mask P B) :=
  Preparation.classicalSeed (fun _ => (Fintype.card (Mask P B) : ℝ)⁻¹)
    (fun _ => by positivity) (uniform_sum P hB)

/-- Sampling the public mask makes no physical input queries. -/
theorem freshMask_cost (P : Finset ℕ) {B : ℕ} (hB : 0 < B) (x : I → S) :
    (freshMask P hB).cost x = 0 := rfl

/-- The retained seed is exactly uniform over all independent block choices. -/
theorem freshMask_prob (P : Finset ℕ) {B : ℕ} (hB : 0 < B) (x : I → S) (σ : Mask P B) :
    (freshMask P hB).prob x σ = (Fintype.card (Mask P B) : ℝ)⁻¹ :=
  Preparation.classicalSeed_prob _ _ _ x σ

/-- The actual fresh-mask event law is the unconditional finite mask average. -/
theorem freshMask_event (P : Finset ℕ) {B : ℕ} (hB : 0 < B)
    (event : Mask P B → (I → S) → Bool) (x : I → S) :
    eventMass (freshMask P hB) event x =
      stratifiedAverage (fun σ : Mask P B => if event σ x = true then 1 else 0) := by
  unfold eventMass stratifiedAverage
  rw [Fintype.expect_eq_sum_div_card, sum_div]
  apply sum_congr rfl
  intro σ _
  rw [freshMask_prob]
  split_ifs <;> simp

/-- Bind a fresh public mask to a supplied finite physical finder. Mask
histories are retained by `Preparation.bind`; incorrect outputs are not erased. -/
noncomputable def afterMask (P : Finset ℕ) {B : ℕ} (hB : 0 < B)
    (finder : Mask P B → Preparation I S O) : Preparation I S O :=
  (freshMask P hB).bind finder

/-- Every finder output, including a failure or invalid record, obeys the
unconditional fresh-mask mixture law. -/
theorem afterMask_prob (P : Finset ℕ) {B : ℕ} (hB : 0 < B)
    (finder : Mask P B → Preparation I S O) (x : I → S) (o : O) :
    (afterMask P hB finder).prob x o = stratifiedAverage (fun σ => (finder σ).prob x o) := by
  rw [afterMask, Preparation.bind_prob]
  simp_rw [freshMask_prob]
  rw [stratifiedAverage, Fintype.expect_eq_sum_div_card, ← mul_sum]
  ring

/-- Expected finder work averages over all masks, not just successful masks. -/
theorem afterMask_cost (P : Finset ℕ) {B : ℕ} (hB : 0 < B)
    (finder : Mask P B → Preparation I S O) (x : I → S) :
    (afterMask P hB finder).cost x = stratifiedAverage (fun σ => (finder σ).cost x) := by
  rw [afterMask, Preparation.bind_cost, freshMask_cost, zero_add]
  simp_rw [freshMask_prob]
  rw [stratifiedAverage, Fintype.expect_eq_sum_div_card, ← mul_sum]
  ring

/-- The entire preparation-plus-validity ledger averages exactly. In particular
no validity charge from a false label disappears when a mask or finder fails. -/
theorem afterMask_rawCharge (P : Finset ℕ) {B : ℕ} (hB : 0 < B)
    (finder : Mask P B → Preparation I S O) (cost : O → (I → S) → ℝ) (x : I → S) :
    rawCharge (afterMask P hB finder) cost x =
      stratifiedAverage (fun σ => rawCharge (finder σ) cost x) := by
  unfold rawCharge
  rw [afterMask_cost, stratifiedAverage_add, stratifiedAverage_mul, stratifiedAverage_sum]
  congr 1
  apply sum_congr rfl
  intro o _
  rw [afterMask_prob]
  simpa only [mul_comm] using
    (stratifiedAverage_mul (cost o x) (fun σ => (finder σ).prob x o)).symm

/-- Useful probability obeys the same all-mask average as work and verification. -/
theorem afterMask_event (P : Finset ℕ) {B : ℕ} (hB : 0 < B)
    (finder : Mask P B → Preparation I S O) (good : O → (I → S) → Bool) (x : I → S) :
    eventMass (afterMask P hB finder) good x =
      stratifiedAverage (fun σ => eventMass (finder σ) good x) := by
  unfold eventMass
  rw [stratifiedAverage_sum]
  apply sum_congr rfl
  intro o _
  by_cases hg : good o x = true
  · simp only [ite_eq_left hg, afterMask_prob]
  · simp only [ite_eq_right hg, stratifiedAverage_const hB]

/-- A supplied finder succeeds on good isolation masks with error at most ε.
Averaging loses that error once; the volume loss remains unconditional and no
independence between isolation, volume, and finder success is assumed. -/
theorem afterMask_good_probability {P : Finset ℕ} {B : ℕ}
    (R C : Finset Hull) (hB : 0 < B) (w : Hull → ℝ) (W ε : ℝ)
    (hRP : ∀ e ∈ R, e.start ∈ P) (hCR : C ⊆ R)
    (hinj : ∀ e ∈ R, ∀ f ∈ R, e.start = f.start → e = f)
    (hw : ∀ e ∈ R, 0 ≤ w e) (hW : 0 < W) (hε : 0 ≤ ε)
    (finder : Mask P B → Preparation I S O) (good : O → (I → S) → Bool) (x : I → S)
    (hfinder : ∀ σ, GoodMask R C hB w W σ → 1 - ε ≤ eventMass (finder σ) good x) :
    ((C.card : ℝ) / B) * (1 - (R.card : ℝ) / B) - sourceWeight R w / B / W - ε ≤
      eventMass (afterMask P hB finder) good x := by
  classical
  have hi := goodMask_probability_lower R C hB w W hRP hCR hinj hw hW
  have hm := stratifiedAverage_mono (fun σ : Mask P B => show
      (if GoodMask R C hB w W σ then (1 : ℝ) else 0) - ε ≤
        eventMass (finder σ) good x from by
    by_cases hg : GoodMask R C hB w W σ
    · simpa only [ite_eq_left hg] using hfinder σ hg
    · simp only [ite_eq_right hg]
      linarith [eventMass_nonneg (finder σ) good x])
  rw [stratifiedAverage_sub, stratifiedAverage_const hB] at hm
  rw [afterMask_event]
  linarith

/-- A successful isolation always has a nonempty selected public base, so the
empty-base guard cannot remove a good isolation mask. -/
theorem GoodMask.selected_nonempty {P : Finset ℕ} {B : ℕ}
    {R C : Finset Hull} {hB : 0 < B} {w : Hull → ℝ} {W : ℝ} {σ : Mask P B}
    (h : GoodMask R C hB w W σ) : selectedCarrier P hB σ ≠ ∅ := by
  obtain ⟨⟨e, _, he⟩, _⟩ := h
  have hm : e ∈ selectedSources R hB σ := he.symm ▸ mem_singleton_self e
  exact Finset.nonempty_iff_ne_empty.mp ⟨e.start, (mem_filter.mp hm).2⟩

/-- Return failure immediately on an empty selected base, without invoking the
finder. This implements the padded-null-slot guard in the source sampler. -/
noncomputable def guardedFinder (P : Finset ℕ) {B : ℕ} (hB : 0 < B) (failure : O)
    (finder : Mask P B → Preparation I S O) (σ : Mask P B) : Preparation I S O :=
  if selectedCarrier P hB σ = ∅ then Preparation.pure failure else finder σ

/-- An empty selected base incurs no finder queries. -/
theorem guardedFinder_empty_cost (P : Finset ℕ) {B : ℕ} (hB : 0 < B) (failure : O)
    (finder : Mask P B → Preparation I S O) (σ : Mask P B) (x : I → S)
    (he : selectedCarrier P hB σ = ∅) : (guardedFinder P hB failure finder σ).cost x = 0 := by
  simp [guardedFinder, he, Preparation.pure]

/-- The empty-base guard contributes only the failure label's verification
cost. For an identically false FAIL predicate this may be chosen to be zero. -/
theorem guardedFinder_empty_charge (P : Finset ℕ) {B : ℕ} (hB : 0 < B) (failure : O)
    (finder : Mask P B → Preparation I S O) (cost : O → (I → S) → ℝ)
    (σ : Mask P B) (x : I → S) (he : selectedCarrier P hB σ = ∅) :
    rawCharge (guardedFinder P hB failure finder σ) cost x = cost failure x := by
  rw [guardedFinder, ite_eq_left he]
  change 2 * 0 + (∑ o, (Preparation.pure failure : Preparation I S O).prob x o * cost o x) = _
  simp [Preparation.pure_prob]

/-- The concrete empty-base guard preserves the source-isolation success
bound and never calls a finder on a selected base of cardinality zero. -/
theorem guarded_afterMask_good_probability {P : Finset ℕ} {B : ℕ}
    (R C : Finset Hull) (hB : 0 < B) (w : Hull → ℝ) (W ε : ℝ)
    (hRP : ∀ e ∈ R, e.start ∈ P) (hCR : C ⊆ R)
    (hinj : ∀ e ∈ R, ∀ f ∈ R, e.start = f.start → e = f)
    (hw : ∀ e ∈ R, 0 ≤ w e) (hW : 0 < W) (hε : 0 ≤ ε)
    (failure : O) (finder : Mask P B → Preparation I S O)
    (good : O → (I → S) → Bool) (x : I → S)
    (hfinder : ∀ σ, GoodMask R C hB w W σ → 1 - ε ≤ eventMass (finder σ) good x) :
    ((C.card : ℝ) / B) * (1 - (R.card : ℝ) / B) - sourceWeight R w / B / W - ε ≤
      eventMass (afterMask P hB (guardedFinder P hB failure finder)) good x := by
  apply afterMask_good_probability R C hB w W ε hRP hCR hinj hw hW hε
  intro σ hσ
  simpa only [guardedFinder, ite_eq_right hσ.selected_nonempty] using hfinder σ hσ

/-! ### Ranks of sources -/

/-- The rank of a hull in a family: the number of members starting at or before it. -/
def startRank (R : Finset Hull) (e : Hull) : ℕ := (R.filter fun f => f.start ≤ e.start).card

/-- Ranks of members with distinct starts are distinct. -/
theorem startRank_injOn (R : Finset Hull)
    (hinj : ∀ e ∈ R, ∀ f ∈ R, e.start = f.start → e = f) : Set.InjOn (startRank R) R := by
  have hlt : ∀ e ∈ R, ∀ f ∈ R, e.start < f.start → startRank R e < startRank R f := by
    intro e _ f hf hef
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨f, Finset.mem_filter.mpr ⟨hf, le_rfl⟩,
        fun h => absurd (Finset.mem_filter.mp h).2 (by omega)⟩
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      exact ⟨hg.1, by omega⟩
  intro e he f hf h
  rcases lt_trichotomy e.start f.start with hef | hef | hef
  · exact absurd h (hlt e he f hf hef).ne
  · exact hinj e he f hf hef
  · exact absurd h (hlt f hf e he hef).ne'

/-- **Central ranks**: among `m ≥ 4` members with distinct starts, at least half have rank in
`[m/8, 7m/8]` (the central fraction `1/8` of `js:one-guess`). -/
theorem card_le_two_mul_central (R : Finset Hull)
    (hinj : ∀ e ∈ R, ∀ f ∈ R, e.start = f.start → e = f) (hm : 4 ≤ R.card) :
    R.card ≤
      2 * (R.filter fun e => R.card ≤ 8 * startRank R e ∧ 8 * startRank R e ≤ 7 * R.card).card := by
  set m := R.card with hmdef
  have hinjR := startRank_injOn R hinj
  have himage : R.image (startRank R) = Finset.Icc 1 m := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_Icc]
      constructor
      · exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, le_rfl⟩⟩
      · exact Finset.card_le_card (Finset.filter_subset _ _)
    · rw [Nat.card_Icc, Finset.card_image_of_injOn hinjR]
      omega
  have hcard : (R.filter fun e => m ≤ 8 * startRank R e ∧ 8 * startRank R e ≤ 7 * m).card =
      ((Finset.Icc 1 m).filter fun j => m ≤ 8 * j ∧ 8 * j ≤ 7 * m).card := by
    rw [← himage, Finset.filter_image, Finset.card_image_of_injOn
      (hinjR.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  rw [hcard]
  have hsub : Finset.Icc ((m + 7) / 8) (7 * m / 8) ⊆
      (Finset.Icc 1 m).filter fun j => m ≤ 8 * j ∧ 8 * j ≤ 7 * m := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    omega
  have := Finset.card_le_card hsub
  rw [Nat.card_Icc] at this
  omega

end MonoidProduct.Jones.SourceIsolation
