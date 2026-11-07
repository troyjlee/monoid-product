import MonoidProduct.Dyck.FixedHeight.CarrierThinning

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual finite-mask moments and central isolation for public carrier thinning -/

namespace MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.M2 CarrierBase

/-- A mathematical marked subset expressed in the fixed public carrier slots.
This is used only in probability analysis, never to define the random mask. -/
noncomputable def markedSites (P : Finset ℕ) {B : ℕ} (hB : 0 < B)
    (R : Finset ℕ) : Finset (StratifiedSite (blockCount P B) B) := R.image (site P hB)

/-- Translating a carrier subset to its public slots preserves its size exactly. -/
theorem markedSites_card {P R : Finset ℕ} {B : ℕ} (hB : 0 < B) (hRP : R ⊆ P) :
    (markedSites P hB R).card = R.card := by
  classical
  apply Finset.card_image_iff.mpr
  intro i hi j hj heq
  exact site_injective hB (hRP hi) (hRP hj) heq

/-- Marked-subset inclusion is preserved by public slot encoding. -/
theorem markedSites_mono {P C R : Finset ℕ} {B : ℕ} (hB : 0 < B) (hCR : C ⊆ R) :
    markedSites P hB C ⊆ markedSites P hB R := Finset.image_subset_image hCR

/-- The actual physical selected count is exactly the generic stratified site count. -/
theorem selected_card_eq_resetCount {P R : Finset ℕ} {B : ℕ} (hB : 0 < B)
    (hRP : R ⊆ P) (σ : Mask P B) :
    (R ∩ selectedCarrier P hB σ).card = stratifiedResetCount (markedSites P hB R) σ := by
  classical
  have hset : markedSites P hB (R ∩ selectedCarrier P hB σ) =
      (markedSites P hB R).filter (fun e => σ.Selects e) := by
    ext e
    simp only [markedSites, Finset.mem_image, Finset.mem_inter, mem_selectedCarrier,
      Finset.mem_filter]
    constructor
    · rintro ⟨i, ⟨hiR, hiP, hiσ⟩, rfl⟩
      exact ⟨⟨i, hiR, rfl⟩, hiσ⟩
    · rintro ⟨⟨i, hiR, rfl⟩, hiσ⟩
      exact ⟨i, ⟨hiR, hRP hiR, hiσ⟩, rfl⟩
  rw [← markedSites_card hB (Finset.inter_subset_left.trans hRP), hset]
  rfl

/-- The selected marked count has variance at most its exact mean `|R|/B`. -/
theorem selected_card_variance {P R : Finset ℕ} {B : ℕ} (hB : 0 < B) (hRP : R ⊆ P) :
    stratifiedAverage (fun σ : Mask P B =>
      (((R ∩ selectedCarrier P hB σ).card : ℝ) - R.card / (B : ℝ)) ^ 2) ≤
        (R.card : ℝ) / B := by
  simp_rw [selected_card_eq_resetCount hB hRP]
  simpa only [markedSites_card hB hRP] using stratified_reset_variance hB (markedSites P hB R)

/-- The same second moment gives an unconditional lower-tail bound for the
actual selected physical marked count. -/
theorem selected_card_lower_tail {P R : Finset ℕ} {B : ℕ} (hB : 0 < B)
    (hRP : R ⊆ P) (hR : 0 < R.card) :
    stratifiedAverage (fun σ : Mask P B => if ((R ∩ selectedCarrier P hB σ).card : ℝ) <
      ((R.card : ℝ) / B) / 2 then 1 else 0) ≤ 4 / ((R.card : ℝ) / B) := by
  simp_rw [selected_card_eq_resetCount hB hRP]
  simpa only [markedSites_card hB hRP] using
    stratified_reset_lower_tail hB (markedSites P hB R)
      (by simpa [markedSites_card hB hRP] using hR)

/-- Physical unique-isolation within a distinguished subset of marked addresses. -/
noncomputable def IsolatesIn {P : Finset ℕ} {B : ℕ} (hB : 0 < B)
    (σ : Mask P B) (R C : Finset ℕ) : Prop :=
  ∃ i ∈ C, i ∈ selectedCarrier P hB σ ∧
    ∀ j ∈ R, j ∈ selectedCarrier P hB σ → j = i

noncomputable instance {P : Finset ℕ} {B : ℕ} (hB : 0 < B)
    (σ : Mask P B) (R C : Finset ℕ) : Decidable (IsolatesIn hB σ R C) :=
  Classical.propDecidable _

/-- Physical unique-isolation is exactly generic site isolation under the
fixed injective public encoding. -/
theorem isolatesIn_iff {P R C : Finset ℕ} {B : ℕ} (hB : 0 < B)
    (hRP : R ⊆ P) (hCR : C ⊆ R) (σ : Mask P B) :
    IsolatesIn hB σ R C ↔ σ.IsolatesIn (markedSites P hB R) (markedSites P hB C) := by
  classical
  constructor
  · rintro ⟨i, hiC, hiσ, hiso⟩
    refine ⟨site P hB i, Finset.mem_image.mpr ⟨i, hiC, rfl⟩,
      (mem_selectedCarrier.mp hiσ).2, ?_⟩
    intro f hf hfσ
    obtain ⟨j, hjR, rfl⟩ := Finset.mem_image.mp hf
    have hji := hiso j hjR (mem_selectedCarrier.mpr ⟨hRP hjR, hfσ⟩)
    rw [hji]
  · rintro ⟨e, heC, heσ, hiso⟩
    obtain ⟨i, hiC, rfl⟩ := Finset.mem_image.mp heC
    refine ⟨i, hiC, mem_selectedCarrier.mpr ⟨hRP (hCR hiC), heσ⟩, ?_⟩
    intro j hjR hjσ
    apply site_injective hB (hRP hjR) (hRP (hCR hiC))
    exact hiso (site P hB j) (Finset.mem_image.mpr ⟨j, hjR, rfl⟩)
      (mem_selectedCarrier.mp hjσ).2

/-- An isolated physical mark is the unique selected member of the full marked set. -/
theorem isolatesIn_card_eq_one {P R C : Finset ℕ} {B : ℕ} {hB : 0 < B}
    {σ : Mask P B} (hCR : C ⊆ R) (h : IsolatesIn hB σ R C) :
    (R ∩ selectedCarrier P hB σ).card = 1 := by
  obtain ⟨i, hiC, hiσ, hiso⟩ := h
  apply Finset.card_eq_one.mpr
  refine ⟨i, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_inter.mpr ⟨hCR hiC, hiσ⟩, ?_⟩⟩
  intro j hj
  exact hiso j (Finset.mem_inter.mp hj).1 (Finset.mem_inter.mp hj).2

/-- Any distinguished marked subset has the exact generic unique-isolation
lower bound, even when several marks share one public group. -/
theorem isolation_probability_lower {P R C : Finset ℕ} {B : ℕ} (hB : 0 < B)
    (hRP : R ⊆ P) (hCR : C ⊆ R) :
    ((C.card : ℝ) / B) * (1 - (R.card : ℝ) / B) ≤
      stratifiedAverage (fun σ : Mask P B => if IsolatesIn hB σ R C then 1 else 0) := by
  classical
  simp_rw [isolatesIn_iff hB hRP hCR]
  simpa only [markedSites_card hB hRP, markedSites_card hB (hCR.trans hRP)] using
    stratified_isolatesIn_probability_lower hB (markedSites P hB R) (markedSites P hB C)
      (markedSites_mono hB hCR)

/-- A central subset containing at least one third of the marks is uniquely
isolated with probability at least `c/6` whenever `c ≤ |R|/B ≤ 1/2`. -/
theorem central_isolation_probability {P R C : Finset ℕ} {B : ℕ} (hB : 0 < B)
    (hRP : R ⊆ P) (hCR : C ⊆ R) (hcentral : R.card ≤ 3 * C.card)
    (c : ℝ) (hc : c ≤ (R.card : ℝ) / B) (hmu : (R.card : ℝ) / B ≤ 1 / 2) :
    c / 6 ≤ stratifiedAverage (fun σ : Mask P B => if IsolatesIn hB σ R C then 1 else 0) := by
  classical
  simp_rw [isolatesIn_iff hB hRP hCR]
  exact stratified_central_isolation hB _ _ (markedSites_mono hB hCR)
    (by simpa only [markedSites_card hB hRP, markedSites_card hB (hCR.trans hRP)] using hcentral) c
    (by simpa only [markedSites_card hB hRP] using hc)
    (by simpa only [markedSites_card hB hRP] using hmu)

/-- The actual selected target-event count inherits the variance bound directly. -/
theorem eventCount_variance (x : ℕ → M2.LazyLetter) (J : Window) (S : PublicMask)
    {B : ℕ} (hB : 0 < B) (q : ℕ) :
    stratifiedAverage (fun σ : Mask S.carrier B =>
      ((eventCount x J (thin S hB σ).starts q : ℝ) - eventCount x J S.starts q / (B : ℝ)) ^ 2) ≤
        eventCount x J S.starts q / (B : ℝ) := by
  simp only [eventCount, eligibleEventStarts_thin]
  exact selected_card_variance hB (fun i hi => S.subset (Finset.mem_inter.mp hi).2)

/-- After removing a volume-tail event and a finder-error event, central
unique-isolation retains mass `c/6 - 2ε`. The volume premise is unconditional. -/
theorem central_low_volume {P R C : Finset ℕ} {B : ℕ} (hB : 0 < B)
    (hRP : R ⊆ P) (hCR : C ⊆ R) (hcentral : R.card ≤ 3 * C.card)
    (c : ℝ) (hc : c ≤ (R.card : ℝ) / B) (hmu : (R.card : ℝ) / B ≤ 1 / 2)
    (V : Mask P B → ℝ) (hV : ∀ σ, 0 ≤ V σ) (W ε : ℝ) (hW : 0 < W)
    (hmean : stratifiedAverage V / W ≤ ε)
    (F : Mask P B → Prop) [DecidablePred F]
    (herror : stratifiedAverage (fun σ => if F σ then (1 : ℝ) else 0) ≤ ε) :
    c / 6 - 2 * ε ≤ stratifiedAverage
      (fun σ : Mask P B => if IsolatesIn hB σ R C ∧ V σ ≤ W ∧ ¬ F σ then 1 else 0) := by
  classical
  simp_rw [isolatesIn_iff hB hRP hCR]
  exact stratified_central_low_volume hB _ _ (markedSites_mono hB hCR)
    (by simpa only [markedSites_card hB hRP, markedSites_card hB (hCR.trans hRP)] using hcentral)
    c (by simpa only [markedSites_card hB hRP] using hc)
    (by simpa only [markedSites_card hB hRP] using hmu) V hV W ε hW hmean F herror

/-- The source's lower-level potential may be used directly in the low-volume
isolation theorem, through its exact unconditional average `U_t/B`. -/
theorem event_central_low_volume (x : ℕ → M2.LazyLetter) (J : Window) (S : PublicMask)
    {B : ℕ} (hB : 0 < B) (q t : ℕ) (C : Finset ℕ)
    (hCR : C ⊆ eligibleEventStarts x J S.starts q)
    (hcentral : eventCount x J S.starts q ≤ 3 * C.card)
    (c : ℝ) (hc : c ≤ (eventCount x J S.starts q : ℝ) / B)
    (hmu : (eventCount x J S.starts q : ℝ) / B ≤ 1 / 2)
    (W ε : ℝ) (hW : 0 < W) (hmean : ((lowerEventVolume x J S.starts t : ℝ) / B) / W ≤ ε)
    (F : Mask S.carrier B → Prop) [DecidablePred F]
    (herror : stratifiedAverage (fun σ => if F σ then (1 : ℝ) else 0) ≤ ε) :
    c / 6 - 2 * ε ≤ stratifiedAverage (fun σ : Mask S.carrier B =>
      if IsolatesIn hB σ (eligibleEventStarts x J S.starts q) C ∧
        (lowerEventVolume x J (thin S hB σ).starts t : ℝ) ≤ W ∧ ¬ F σ then 1 else 0) := by
  apply central_low_volume hB (fun i hi => S.subset (Finset.mem_inter.mp hi).2)
    hCR hcentral c hc hmu _ (fun _ => by positivity) W ε hW _ F herror
  rwa [lowerEventVolume_average]

end MonoidProduct.FixedHeight.CarrierThinning
