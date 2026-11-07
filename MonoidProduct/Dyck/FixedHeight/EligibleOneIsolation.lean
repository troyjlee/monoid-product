import MonoidProduct.Dyck.FixedHeight.CarrierScalePreparationAccuracy
import MonoidProduct.Dyck.FixedHeight.EligibleBaseFinderComplete
import MonoidProduct.Dyck.FixedHeight.EventSuccessorWindow
import MonoidProduct.Dyck.M2.StratifiedPreparation
import MonoidProduct.Infix.SeparatorRanks

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual fresh public-carrier isolation and capped source-event finding -/
namespace MonoidProduct.FixedHeight.EligibleOneIsolation
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
open CarrierDetectorStage

/-- The allowance includes the deterministic selected carrier cap and the positive
volume ceiling. It is independent of the input and of the sampled mask. -/
def allowance {n : ℕ} (p : Parameters n) : ℕ := p.sizeCap + p.volumeBudget

/-- Every isolation allowance is strictly positive. -/
theorem allowance_pos {n : ℕ} (p : Parameters n) : 0 < allowance p := by
  have := p.volumeBudget_pos
  unfold allowance
  omega

/-- Every selected host carrier fits the public finder allowance. -/
theorem selected_size_le_allowance {n : ℕ} (p : Parameters n) (σ : p.Seed) :
    carrierSize p.J (p.selected σ) ≤ allowance p :=
  (p.selected_size_le σ).trans (Nat.le_add_right _ _)

/-- Thinning the original two-sided carrier gives the actual finder's upper constant 48. -/
theorem selected_upper {n : ℕ} (p : Parameters n) (hD : CarrierDensity p.b p.J p.S)
    (σ : p.Seed) : FinderUpperDensity 48 p.scale p.J (p.selected σ) :=
  ⟨by norm_num, fun _ hH => upper_density_thin hD p.thinning_pos σ hH⟩

/-- A real finite capped finder on one public mask, retaining every noneligible blocker. -/
noncomputable def branch {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (t : ℕ) (σ : p.Seed) : Preparation (Fin n) LazyLetter (EligibleLabel n) :=
  cappedFinder p.scale (allowance p) p.J (p.selected σ) hJ p.hi_le
    (p.selected_density σ) t

/-- Fresh mask isolation retains the sampled public mask alongside the measured
physical pivot, so the next whole-window successor can use exactly that history. -/
noncomputable def preparation {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (t : ℕ) : Preparation (Fin n) LazyLetter (p.Seed × EligibleLabel n) :=
  stratifiedPreparation p.thinning_pos (fun σ => (branch p hJ t σ).relabel (fun v => (σ, v)))

/-- Every measured output event obeys the exact unconditional fresh-mask law. -/
theorem preparation_event {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (t : ℕ) (x : M2Word n) (E : p.Seed × EligibleLabel n → Prop) :
    prepEventMass (preparation p hJ t) x E = stratifiedAverage
      (fun σ => prepEventMass (branch p hJ t σ) x (fun v => E (σ, v))) := by
  rw [preparation, stratifiedPreparation_event]
  simp_rw [prepEventMass_relabel]

/-- Actual expected work includes every mask, not only isolated or low-volume masks. -/
theorem preparation_cost {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (t : ℕ) (x : M2Word n) :
    (preparation p hJ t).cost x = stratifiedAverage (fun σ => (branch p hJ t σ).cost x) := by
  rw [preparation, stratifiedPreparation_cost]
  rfl

/-- Every original public address has the exact uniform survival marginal. -/
theorem carrier_marginal {n : ℕ} (p : Parameters n) {i : ℕ} (hi : i ∈ p.S.carrier) :
    stratifiedAverage (fun σ : p.Seed => if i ∈ (p.selected σ).carrier then (1 : ℝ) else 0) =
      1 / (p.B : ℝ) := selectedCarrier_probability p.thinning_pos hi

/-- The mathematical middle-half set of any physically ordered marked addresses.
It is used only in analysis, never to define a query or choose a random mask. -/
noncomputable def centralStarts (R : Finset ℕ) : Finset ℕ :=
  (SeparatorRanks.centralRanks R.card).image (address R)

/-- Every central address is an original marked address. -/
theorem centralStarts_subset (R : Finset ℕ) : centralStarts R ⊆ R := by
  intro i hi
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
  exact address_mem R r

/-- Exact middle-half cardinality, including all small-count rounding. -/
theorem centralStarts_card (R : Finset ℕ) :
    (centralStarts R).card = R.card - 2 * (R.card / 4) := by
  unfold centralStarts
  rw [Finset.card_image_of_injective]
  exact SeparatorRanks.centralRanks_card _
  intro i j h
  apply Fin.ext
  have hr := congrArg (rank R) h
  simpa only [rank_address] using hr

/-- At least half of all marks have central physical rank. -/
theorem centralStarts_half (R : Finset ℕ) : R.card ≤ 2 * (centralStarts R).card := by
  rw [centralStarts_card]
  omega

/-- A central address has its true sorted physical rank in the middle-half interval. -/
theorem centralStarts_rank {R : Finset ℕ} {i : ℕ} (hi : i ∈ centralStarts R) :
    R.card / 4 ≤ rank R i ∧ rank R i < R.card - R.card / 4 := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
  rw [rank_address]
  exact (Finset.mem_filter.mp hr).2

/-- The original source starts are defined from the unmodified physical word. -/
noncomputable def sources {n : ℕ} (p : Parameters n) (x : M2Word n) : Finset ℕ :=
  eligibleEventStarts (extendWord x) p.J p.S.starts 1

/-- Every marked source start belongs to the original public carrier. -/
theorem sources_subset {n : ℕ} (p : Parameters n) (x : M2Word n) :
    sources p x ⊆ p.S.carrier := fun _ h => p.S.subset (Finset.mem_inter.mp h).2

/-- The original physical source count agrees with the concrete base count. -/
theorem sources_card {n : ℕ} (p : Parameters n) (x : M2Word n) :
    (sources p x).card = CarrierBase.localResetCount x p.J p.S := eventCount_one _ _ _

/-- The selected count is exactly the selected subset of the original physical sources. -/
theorem selected_source_count {n : ℕ} (p : Parameters n) (σ : p.Seed) (x : M2Word n) :
    CarrierBase.localResetCount x p.J (p.selected σ) =
      (sources p x ∩ selectedCarrier p.S.carrier p.thinning_pos σ).card := by
  unfold CarrierBase.localResetCount
  rw [← eventCount_one]
  unfold eventCount
  rw [Parameters.selected, eligibleEventStarts_thin]
  rfl

/-- A successful source finder returns an actual signed physical reset in a
specified distinguished original subset. The predicate checks no sampled word. -/
noncomputable def PivotIn {n : ℕ} (J : Window) (E C : Finset ℕ) (x : M2Word n) :
    EligibleLabel n → Prop
  | .pair i j b => i.val ∈ C ∧ (EligibleLabel.pair i j b).LocalValid J E 0 x
  | _ => False

/-- On unique isolation, every true finder pair has its pivot in the distinguished set. -/
theorem isolated_pair_in {n : ℕ} (p : Parameters n) (σ : p.Seed) (x : M2Word n)
    (C : Finset ℕ) (hCR : C ⊆ sources p x)
    (hiso : IsolatesIn p.thinning_pos σ (sources p x) C)
    (v : EligibleLabel n) (hv : v.isPair = true ∧ v.LocalValid p.J (p.selected σ).starts 0 x) :
    PivotIn p.J (p.selected σ).starts C x v := by
  cases v <;> simp only [EligibleLabel.isPair, Bool.false_eq_true, false_and] at hv
  rename_i i j b
  obtain ⟨_, hv⟩ := hv
  obtain ⟨a, haC, _, hiso⟩ := hiso
  have hiE := (mem_eligible.mp hv.1).1
  have hiThin := Finset.mem_inter.mp hiE
  have he : IsEvent (extendWord x) 1 ⟨i.val, j.val, b⟩ :=
    isEvent_one_iff.mpr ⟨hv.2.2.1, by simpa only [extendWord_fin] using hv.2.2.2.1,
      by simpa only [extendWord_fin] using hv.2.2.2.2⟩
  have hiR : i.val ∈ sources p x := mem_eligibleEventStarts.mpr
    ⟨hiThin.1, ⟨i.val,j.val,b⟩, he, rfl,
      (mem_eligible.mp hv.1).2.1, (mem_positions.mp hv.2.1).2⟩
  exact ⟨by simpa only [hiso i.val hiR hiThin.2] using haC, hv⟩

/-- The selected `U₂` allowance pays the concrete finder's exact closed `V₀` promise. -/
theorem selected_base_volume_le {n : ℕ} (p : Parameters n) (σ : p.Seed) (x : M2Word n) :
    localClosedVolume x p.J (p.selected σ) ≤
      lowerEventVolume (extendWord x) p.J (p.selected σ).starts 2 := by
  rw [show localClosedVolume x p.J (p.selected σ) =
    eventVolume (extendWord x) p.J (p.selected σ).starts 0 from (eventVolume_zero _ _ _).symm]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by decide : 0 ∈ Finset.range 2)

/-- Good measured history retains the unique isolated source and its unconditional
`U₂` allowance, ready for the actual next-source search from the pivot START. -/
noncomputable def GoodPivot {n : ℕ} (p : Parameters n) (C : Finset ℕ) (x : M2Word n)
    (o : p.Seed × EligibleLabel n) : Prop :=
  IsolatesIn p.thinning_pos o.1 (sources p x) C ∧
    lowerEventVolume (extendWord x) p.J (p.selected o.1).starts 2 ≤ allowance p ∧
      PivotIn p.J (p.selected o.1).starts C x o.2

/-- The actual finder succeeds on every isolated low-volume seed, independently
of how its internal witness selection is distributed. -/
theorem branch_good {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (hD : CarrierDensity p.b p.J p.S) (t : ℕ) (σ : p.Seed) (x : M2Word n)
    (C : Finset ℕ) (hCR : C ⊆ sources p x)
    (hiso : IsolatesIn p.thinning_pos σ (sources p x) C)
    (hV : lowerEventVolume (extendWord x) p.J (p.selected σ).starts 2 ≤ allowance p) :
    1 - cappedFinderError 48 t ≤
      prepEventMass (branch p hJ t σ) x (fun v => GoodPivot p C x (σ, v)) := by
  have hr : 0 < CarrierBase.localResetCount x p.J (p.selected σ) := by
    rw [selected_source_count, isolatesIn_card_eq_one hCR hiso]
    decide
  have h := cappedFinder_valid_pair_mass p.scale (allowance p) p.J (p.selected σ)
    hJ p.hi_le (p.selected_density σ) 48 (selected_upper p hD σ) t x
    ((selected_base_volume_le p σ x).trans hV) hr
  apply h.trans
  apply prepEventMass_mono
  intro v hv
  exact ⟨hiso, hV, isolated_pair_in p σ x C hCR hiso v hv⟩

/-- The actual fresh preparation has a uniform all-input fourth-root query cap. -/
theorem preparation_cost_cap {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (hD : CarrierDensity p.b p.J p.S) (t : ℕ) (x : M2Word n) :
    (preparation p hJ t).cost x ≤
      16 * cappedFinderLocalConstant 48 * ((t : ℝ) + 32) * finderRoot p.J.length (allowance p) := by
  rw [preparation_cost]
  exact (stratifiedAverage_mono (fun σ => cappedFinder_cost p.scale (allowance p) p.J
    (p.selected σ) hJ p.hi_le (p.selected_density σ) 48 (selected_upper p hD σ)
    (selected_size_le_allowance p σ) t x)).trans_eq (stratifiedAverage_const p.thinning_pos _)

end MonoidProduct.FixedHeight.EligibleOneIsolation
