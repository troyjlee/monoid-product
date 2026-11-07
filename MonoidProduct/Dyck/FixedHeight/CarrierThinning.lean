import MonoidProduct.Dyck.FixedHeight.EventVolume
import MonoidProduct.Dyck.FixedHeight.EligibleBaseGeometry
import MonoidProduct.Dyck.M2.StratifiedMaskConcentration
import Mathlib.Data.Finset.Sort

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Stratified thinning of an arbitrary public carrier list

The original carrier is sorted in physical order. Consecutive groups of `B`
public addresses independently choose one of `B` slots. The last group is
padded with null slots (and when the length is a multiple of `B`, an additional
all-null group is harmless). Eligibility is intersected with the selected
carrier; the physical letter oracle and all blockers are unchanged.
-/

namespace MonoidProduct.FixedHeight.CarrierThinning
open MonoidProduct.M2 CarrierBase

/-- Public sorted-list rank, with an irrelevant zero value outside the carrier. -/
noncomputable def rank (P : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i ∈ P then ((P.orderIsoOfFin rfl).symm ⟨i, h⟩).val else 0

/-- The public number of padded groups. The possible final all-null group
simplifies the empty-carrier case and never adds a selected address. -/
def blockCount (P : Finset ℕ) (B : ℕ) : ℕ := P.card / B + 1

/-- The independent public seed: one uniform offset for each carrier-list group. -/
abbrev Mask (P : Finset ℕ) (B : ℕ) := StratifiedMask (blockCount P B) B

/-- A carrier address's public rank is strictly below the list length. -/
theorem rank_lt {P : Finset ℕ} {i : ℕ} (hi : i ∈ P) : rank P i < P.card := by
  simp only [rank, dite_eq_left hi]
  exact Fin.isLt _

/-- The fallback rank outside the carrier is still bounded by the list length. -/
theorem rank_le (P : Finset ℕ) (i : ℕ) : rank P i ≤ P.card := by
  by_cases hi : i ∈ P
  · exact (rank_lt hi).le
  · simp [rank, hi]

/-- Sorted-list ranks uniquely identify original carrier addresses. -/
theorem rank_injective {P : Finset ℕ} {i j : ℕ} (hi : i ∈ P) (hj : j ∈ P)
    (h : rank P i = rank P j) : i = j := by
  simp only [rank, dite_eq_left hi, dite_eq_left hj] at h
  exact congrArg Subtype.val ((P.orderIsoOfFin rfl).symm.injective (Fin.ext h))

/-- The exact public slot corresponding to an original physical address. -/
noncomputable def site (P : Finset ℕ) {B : ℕ} (hB : 0 < B) (i : ℕ) :
    StratifiedSite (blockCount P B) B :=
  (⟨rank P i / B, by
      have := Nat.div_le_div_right (c := B) (rank_le P i)
      dsimp [blockCount]
      omega⟩, ⟨rank P i % B, Nat.mod_lt _ hB⟩)

/-- Different carrier addresses occupy different slots, even within one group. -/
theorem site_injective {P : Finset ℕ} {B : ℕ} (hB : 0 < B) {i j : ℕ}
    (hi : i ∈ P) (hj : j ∈ P) (h : site P hB i = site P hB j) : i = j := by
  apply rank_injective hi hj
  have hq := congrArg (fun e => e.1.val) h
  have hr := congrArg (fun e => e.2.val) h
  dsimp [site] at hq hr
  have hi' := Nat.mod_add_div (rank P i) B
  have hj' := Nat.mod_add_div (rank P j) B
  rw [hq, hr] at hi'
  exact hi'.symm.trans hj'

/-- The actual selected physical carrier. Only public carrier ranks enter its definition. -/
noncomputable def selectedCarrier (P : Finset ℕ) {B : ℕ} (hB : 0 < B)
    (σ : Mask P B) : Finset ℕ := by
  classical
  exact P.filter fun i => σ.Selects (site P hB i)

/-- Selected eligibility retains precisely the original eligible starts in
the selected carrier, leaving the original physical word untouched. -/
noncomputable def thin (S : PublicMask) {B : ℕ} (hB : 0 < B) (σ : Mask S.carrier B) :
    PublicMask :=
  ⟨selectedCarrier S.carrier hB σ, S.starts ∩ selectedCarrier S.carrier hB σ,
    Finset.inter_subset_right⟩

/-- Selected addresses are precisely original carrier members whose public slot wins. -/
@[simp] theorem mem_selectedCarrier {P : Finset ℕ} {B : ℕ} {hB : 0 < B}
    {σ : Mask P B} {i : ℕ} :
    i ∈ selectedCarrier P hB σ ↔ i ∈ P ∧ σ.Selects (site P hB i) := by
  classical
  simp [selectedCarrier]

/-- Thinning never introduces a new physical carrier address. -/
theorem selectedCarrier_subset (P : Finset ℕ) {B : ℕ} (hB : 0 < B) (σ : Mask P B) :
    selectedCarrier P hB σ ⊆ P := fun _ h => (mem_selectedCarrier.mp h).1

/-- Eligibility deletion is independent of the random carrier selection. -/
@[simp] theorem mem_thin_starts {S : PublicMask} {B : ℕ} {hB : 0 < B}
    {σ : Mask S.carrier B} {i : ℕ} :
    i ∈ (thin S hB σ).starts ↔ i ∈ S.starts ∧ σ.Selects (site S.carrier hB i) := by
  change i ∈ S.starts ∩ selectedCarrier S.carrier hB σ ↔ _
  rw [Finset.mem_inter, mem_selectedCarrier]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, S.subset h.1, h.2⟩⟩

/-- No two selected addresses can occupy the same public group. -/
theorem selected_group_injective {P : Finset ℕ} {B : ℕ} {hB : 0 < B}
    {σ : Mask P B} {i j : ℕ} (hi : i ∈ selectedCarrier P hB σ)
    (hj : j ∈ selectedCarrier P hB σ) (h : (site P hB i).1 = (site P hB j).1) : i = j := by
  obtain ⟨hiP, hiσ⟩ := mem_selectedCarrier.mp hi
  obtain ⟨hjP, hjσ⟩ := mem_selectedCarrier.mp hj
  apply site_injective hB hiP hjP
  apply Prod.ext h
  exact hiσ.symm.trans ((congrArg σ h).trans hjσ)

/-- Every mask has at most one output address per public padded group. -/
theorem selectedCarrier_card_le (P : Finset ℕ) {B : ℕ} (hB : 0 < B) (σ : Mask P B) :
    (selectedCarrier P hB σ).card ≤ P.card / B + 1 := by
  classical
  calc
    _ = ((selectedCarrier P hB σ).image fun i => (site P hB i).1).card :=
      (Finset.card_image_iff.mpr (fun i hi j hj h => selected_group_injective hi hj h)).symm
    _ ≤ (Finset.univ : Finset (Fin (blockCount P B))).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = _ := by
      change Fintype.card (Fin (blockCount P B)) = P.card / B + 1
      exact Fintype.card_fin _

/-- Every original carrier address is retained with probability exactly `1/B`,
including addresses in the last partially filled group. -/
theorem selectedCarrier_probability {P : Finset ℕ} {B : ℕ} (hB : 0 < B)
    {i : ℕ} (hi : i ∈ P) :
    stratifiedAverage (fun σ : Mask P B => if i ∈ selectedCarrier P hB σ then 1 else 0) =
      1 / (B : ℝ) := by
  simp only [mem_selectedCarrier, hi, true_and]
  exact stratified_select_probability hB (site P hB i)

/-- Arbitrary fixed weights on a carrier subset average exactly by `1/B`.
No conditioning on isolation or algorithmic success is involved. -/
theorem selected_sum_average {P R : Finset ℕ} {B : ℕ} (hB : 0 < B) (hRP : R ⊆ P)
    (w : ℕ → ℝ) :
    stratifiedAverage (fun σ : Mask P B => ∑ i ∈ R ∩ selectedCarrier P hB σ, w i) =
      (∑ i ∈ R, w i) / (B : ℝ) := by
  classical
  have he (σ : Mask P B) : (∑ i ∈ R ∩ selectedCarrier P hB σ, w i) =
      ∑ i ∈ R, w i * (if i ∈ selectedCarrier P hB σ then 1 else 0) := by
    have hinter : R ∩ selectedCarrier P hB σ = R.filter (fun i => i ∈ selectedCarrier P hB σ) := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_filter]
    rw [hinter]
    simp [Finset.sum_filter]
  simp_rw [he]
  rw [stratifiedAverage_sum]
  simp_rw [stratifiedAverage_mul]
  have hterm (i : ℕ) (hi : i ∈ R) :
      w i * stratifiedAverage (fun σ : Mask P B =>
        if i ∈ selectedCarrier P hB σ then 1 else 0) = w i / (B : ℝ) := by
    rw [selectedCarrier_probability hB (hRP hi)]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_div]

/-- Counts are a special case of the exact unconditional weighted average. -/
theorem selected_card_average {P R : Finset ℕ} {B : ℕ} (hB : 0 < B) (hRP : R ⊆ P) :
    stratifiedAverage (fun σ : Mask P B => ((R ∩ selectedCarrier P hB σ).card : ℝ)) =
      R.card / (B : ℝ) := by
  simpa using selected_sum_average hB hRP (fun _ => 1)

/-- Thinning changes only event eligibility, never the event hierarchy itself. -/
theorem eligibleEventStarts_thin (x : ℕ → M2.LazyLetter) (J : Window) (S : PublicMask)
    {B : ℕ} (hB : 0 < B) (σ : Mask S.carrier B) (q : ℕ) :
    eligibleEventStarts x J (thin S hB σ).starts q =
      eligibleEventStarts x J S.starts q ∩ selectedCarrier S.carrier hB σ := by
  ext i
  simp only [eligibleEventStarts, thin, Finset.mem_inter]
  tauto

/-- Eligible event counts have exact unconditional mean `r_q/B`. -/
theorem eventCount_average (x : ℕ → M2.LazyLetter) (J : Window) (S : PublicMask)
    {B : ℕ} (hB : 0 < B) (q : ℕ) :
    stratifiedAverage (fun σ : Mask S.carrier B =>
      (eventCount x J (thin S hB σ).starts q : ℝ)) = eventCount x J S.starts q / (B : ℝ) := by
  simp only [eventCount, eligibleEventStarts_thin]
  apply selected_card_average hB
  exact fun i hi => S.subset (Finset.mem_inter.mp hi).2

/-- Every level's physical outgoing volume has exact unconditional mean `V_q/B`. -/
theorem eventVolume_average (x : ℕ → M2.LazyLetter) (J : Window) (S : PublicMask)
    {B : ℕ} (hB : 0 < B) (q : ℕ) :
    stratifiedAverage (fun σ : Mask S.carrier B =>
      (eventVolume x J (thin S hB σ).starts q : ℝ)) = eventVolume x J S.starts q / (B : ℝ) := by
  simp only [eventVolume, eligibleEventStarts_thin, Nat.cast_sum]
  apply selected_sum_average hB
  exact fun i hi => S.subset (Finset.mem_inter.mp hi).2

/-- The complete lower-level physical potential has exact unconditional mean `U_t/B`. -/
theorem lowerEventVolume_average (x : ℕ → M2.LazyLetter) (J : Window) (S : PublicMask)
    {B : ℕ} (hB : 0 < B) (t : ℕ) :
    stratifiedAverage (fun σ : Mask S.carrier B =>
      (lowerEventVolume x J (thin S hB σ).starts t : ℝ)) =
        lowerEventVolume x J S.starts t / (B : ℝ) := by
  simp only [lowerEventVolume, Nat.cast_sum]
  rw [stratifiedAverage_sum]
  simp_rw [eventVolume_average]
  rw [Finset.sum_div]

/-- The thinned carrier inside a physical host is the original local carrier
intersected with the selected public list; outside-host addresses do not enter the count. -/
theorem eligible_thin_carrier (S : PublicMask) {B : ℕ} (hB : 0 < B)
    (σ : Mask S.carrier B) (J : Window) :
    eligible J (thin S hB σ).carrier = eligible J S.carrier ∩ selectedCarrier S.carrier hB σ := by
  ext i
  simp only [eligible, thin, Finset.mem_inter, mem_selectedCarrier]
  tauto

/-- The local public carrier count has exact mean `k/B`, even when the full
carrier list also contains addresses outside the current physical host. -/
theorem carrierSize_average (S : PublicMask) {B : ℕ} (hB : 0 < B) (J : Window) :
    stratifiedAverage (fun σ : Mask S.carrier B => (carrierSize J (thin S hB σ) : ℝ)) =
      carrierSize J S / (B : ℝ) := by
  simp only [carrierSize, eligibleSize, eligible_thin_carrier]
  exact selected_card_average hB Finset.inter_subset_left

/-- The unconditional mean of the complete negative-input budget is the
original local `k+U_t` divided by the public thinning factor. -/
theorem carrierSize_add_lowerEventVolume_average (x : ℕ → M2.LazyLetter)
    (J : Window) (S : PublicMask) {B : ℕ} (hB : 0 < B) (t : ℕ) :
    stratifiedAverage (fun σ : Mask S.carrier B =>
      ((carrierSize J (thin S hB σ) + lowerEventVolume x J (thin S hB σ).starts t : ℕ) : ℝ)) =
        (carrierSize J S + lowerEventVolume x J S.starts t : ℕ) / (B : ℝ) := by
  simp only [Nat.cast_add]
  rw [stratifiedAverage_add, carrierSize_average, lowerEventVolume_average]
  ring

end MonoidProduct.FixedHeight.CarrierThinning
