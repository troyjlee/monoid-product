import MonoidProduct.Dyck.FixedHeight.EventGeometry
import MonoidProduct.Dyck.FixedHeight.EventCrossing

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Physical outgoing-span volumes for the event hierarchy

An outgoing span starts at the current event's start and includes the next
event's finish. For the last event it runs up to the host's right sentinel.
The universal endpoint formulation below is equivalent to this successor
rule and makes physical restriction monotonicity direct.
-/

namespace MonoidProduct.FixedHeight

/-- Physical cells from a start through its successor's finish, or to the
host sentinel when no complete successor is present. -/
noncomputable def eventOutgoingCells (x : ℕ → M2.LazyLetter) (J : M2.Window)
    (q i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico i J.hi).filter fun t =>
    ∀ f, IsEvent x q f → i < f.start → t ≤ f.finish

/-- The source's outgoing-span volume `V_q(J,E)`, retaining the full carrier. -/
noncomputable def eventVolume (x : ℕ → M2.LazyLetter) (J : M2.Window)
    (E : Finset ℕ) (q : ℕ) : ℕ :=
  ∑ i ∈ eligibleEventStarts x J E q, (eventOutgoingCells x J q i).card

/-- Sum of all lower-level outgoing-span volumes, the potential `U_t`. -/
noncomputable def lowerEventVolume (x : ℕ → M2.LazyLetter) (J : M2.Window)
    (E : Finset ℕ) (t : ℕ) : ℕ := ∑ q ∈ Finset.range t, eventVolume x J E q

/-- An outgoing cell has no later event whose finish precedes that cell. -/
@[simp] theorem mem_eventOutgoingCells {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {q i t : ℕ} : t ∈ eventOutgoingCells x J q i ↔
      i ≤ t ∧ t < J.hi ∧ ∀ f, IsEvent x q f → i < f.start → t ≤ f.finish := by
  classical
  simp only [eventOutgoingCells, Finset.mem_filter, Finset.mem_Ico]
  tauto

/-- A genuine consecutive successor gives exactly the source's closed span. -/
theorem eventOutgoingCells_of_consecutive {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {q : ℕ} {e f : SignedEvent} (h : ConsecutiveEvent x q e f) (hf : f.finish < J.hi) :
    eventOutgoingCells x J q e.start = Finset.Icc e.start f.finish := by
  ext t
  rw [mem_eventOutgoingCells, Finset.mem_Icc]
  constructor
  · rintro ⟨het, ht, hall⟩
    exact ⟨het, hall f h.2.1 h.2.2.1⟩
  · rintro ⟨het, htf⟩
    refine ⟨het, htf.trans_lt hf, ?_⟩
    intro g hg heg
    exact htf.trans (event_finish_mono h.2.1 hg (h.no_between hg heg))

/-- If no complete event follows this start in the host, its outgoing span
ends immediately before the sentinel. -/
theorem eventOutgoingCells_to_sentinel {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {q i : ℕ} (h : ∀ f, IsEvent x q f → i < f.start → J.hi ≤ f.finish) :
    eventOutgoingCells x J q i = Finset.Ico i J.hi := by
  ext t
  rw [mem_eventOutgoingCells, Finset.mem_Ico]
  exact ⟨fun ht => ⟨ht.1, ht.2.1⟩,
    fun ht => ⟨ht.1, ht.2, fun f hf hif => ht.2.le.trans (h f hf hif)⟩⟩

/-- Shortening the physical host only shortens each retained outgoing span. -/
theorem eventOutgoingCells_restrict {x : ℕ → M2.LazyLetter} {H J : M2.Window}
    (h : H.Within J) (q i : ℕ) :
    eventOutgoingCells x H q i ⊆ eventOutgoingCells x J q i := by
  intro t ht
  obtain ⟨hit, ht, hall⟩ := mem_eventOutgoingCells.mp ht
  exact mem_eventOutgoingCells.mpr ⟨hit, ht.trans_le h.2, hall⟩

/-- Removing eligible starts never changes the carrier or increases its volume. -/
theorem eventVolume_mono_eligible {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {E F : Finset ℕ} (h : E ⊆ F) (q : ℕ) : eventVolume x J E q ≤ eventVolume x J F q := by
  classical
  apply Finset.sum_le_sum_of_subset
  intro i hi
  obtain ⟨hiE, he⟩ := mem_eligibleEventStarts.mp hi
  exact mem_eligibleEventStarts.mpr ⟨h hiE, he⟩

/-- Restricting the physical host decreases its outgoing-span volume. -/
theorem eventVolume_restrict {x : ℕ → M2.LazyLetter} {H J : M2.Window}
    {E : Finset ℕ} (h : H.Within J) (q : ℕ) : eventVolume x H E q ≤ eventVolume x J E q := by
  classical
  calc
    _ ≤ ∑ i ∈ eligibleEventStarts x H E q, (eventOutgoingCells x J q i).card :=
      Finset.sum_le_sum fun i _ => Finset.card_le_card (eventOutgoingCells_restrict h q i)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset
      intro i hi
      exact Finset.mem_inter.mpr ⟨eventStarts_restrict h q (Finset.mem_inter.mp hi).1,
        (Finset.mem_inter.mp hi).2⟩

/-- At any site, at most one charged span starts at an event ending strictly
before the site; all other charged events themselves cover the site. -/
theorem eventOutgoing_noncovering_card_le_one (x : ℕ → M2.LazyLetter)
    (J : M2.Window) (E : Finset ℕ) (q t : ℕ) :
    (((eligibleEventStarts x J E q).filter fun i => t ∈ eventOutgoingCells x J q i) \
      coveringStarts x q t).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi, hni⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨hj, hnj⟩ := Finset.mem_sdiff.mp hj
  obtain ⟨hi, hit⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj, hjt⟩ := Finset.mem_filter.mp hj
  obtain ⟨hiE, e, he, hei, heJ⟩ := mem_eligibleEventStarts.mp hi
  obtain ⟨hjE, f, hf, hfj, hfJ⟩ := mem_eligibleEventStarts.mp hj
  obtain ⟨hit, ht, hiout⟩ := mem_eventOutgoingCells.mp hit
  obtain ⟨hjt, ht', hjout⟩ := mem_eventOutgoingCells.mp hjt
  have het : e.finish < t := by
    by_contra hn
    apply hni
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), e, he, hei, by omega⟩
  have hft : f.finish < t := by
    by_contra hn
    apply hnj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), f, hf, hfj, by omega⟩
  rcases lt_trichotomy i j with hij | hij | hji
  · have := hiout f hf (by omega)
    omega
  · exact hij
  · have := hjout e he (by omega)
    omega

/-- Every physical coordinate is charged by at most `q+2` outgoing spans. -/
theorem eventOutgoing_multiplicity_le (x : ℕ → M2.LazyLetter) (J : M2.Window)
    (E : Finset ℕ) (q t : ℕ) :
    ((eligibleEventStarts x J E q).filter fun i => t ∈ eventOutgoingCells x J q i).card ≤
      q + 2 := by
  classical
  have hnew := eventOutgoing_noncovering_card_le_one x J E q t
  have hpart := Finset.card_sdiff_add_card_inter
    ((eligibleEventStarts x J E q).filter fun i => t ∈ eventOutgoingCells x J q i)
    (coveringStarts x q t)
  have hold : (((eligibleEventStarts x J E q).filter fun i =>
      t ∈ eventOutgoingCells x J q i) ∩ coveringStarts x q t).card ≤ q + 1 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (coveringStarts_card_le x q t)
  omega

/-- Every cell charged to a contained event lies in its physical host. -/
theorem eventOutgoingCells_subset_positions {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {E : Finset ℕ} {q i : ℕ} (hi : i ∈ eligibleEventStarts x J E q) :
    eventOutgoingCells x J q i ⊆ J.positions := by
  obtain ⟨hiE, e, he, hei, heJ⟩ := mem_eligibleEventStarts.mp hi
  intro t ht
  obtain ⟨hit, ht, hall⟩ := mem_eventOutgoingCells.mp ht
  exact M2.mem_positions.mpr ⟨(hei ▸ heJ.1).trans hit, ht⟩

/-- Exact incidence counting rewrites the volume as the sum of cell multiplicities. -/
theorem eventVolume_eq_sum_multiplicity (x : ℕ → M2.LazyLetter) (J : M2.Window)
    (E : Finset ℕ) (q : ℕ) :
    eventVolume x J E q = ∑ t ∈ J.positions,
      ((eligibleEventStarts x J E q).filter fun i => t ∈ eventOutgoingCells x J q i).card := by
  classical
  unfold eventVolume
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hinner : ∀ i ∈ eligibleEventStarts x J E q,
      (∑ t ∈ eventOutgoingCells x J q i, 1) =
        ∑ t ∈ J.positions, if t ∈ eventOutgoingCells x J q i then 1 else 0 := by
    intro i hi
    rw [← Finset.sum_filter]
    congr 1
    ext t
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨eventOutgoingCells_subset_positions hi h, h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]

/-- The all-height outgoing-volume bound, with the source's exact `q+2` constant. -/
theorem eventVolume_le_length (x : ℕ → M2.LazyLetter) (J : M2.Window)
    (E : Finset ℕ) (q : ℕ) : eventVolume x J E q ≤ (q + 2) * J.length := by
  rw [eventVolume_eq_sum_multiplicity]
  calc
    _ ≤ ∑ _t ∈ J.positions, (q + 2) :=
      Finset.sum_le_sum fun t _ => eventOutgoing_multiplicity_le x J E q t
    _ = (q + 2) * J.length := by
      simp [M2.Window.positions, M2.Window.length, Nat.mul_comm]

/-- Disjoint physical child hosts give disjoint retained starts, even when
both inherit the same public eligibility set. -/
theorem eligibleEventStarts_disjoint {x : ℕ → M2.LazyLetter} {H K : M2.Window}
    {E F : Finset ℕ} (h : H.hi ≤ K.lo) (q : ℕ) :
    Disjoint (eligibleEventStarts x H E q) (eligibleEventStarts x K F q) := by
  apply Finset.disjoint_left.mpr
  intro i hi hi'
  obtain ⟨_, e, he, hei, heJ⟩ := mem_eligibleEventStarts.mp hi
  obtain ⟨_, f, hf, hfi, hfJ⟩ := mem_eligibleEventStarts.mp hi'
  have := event_start_le_finish he
  have hlo := hfJ.1
  have hhi := heJ.2
  omega

/-- Two disjoint physical children, with only deleted eligible starts, jointly
use at most their parent's level-`q` outgoing-span volume. -/
theorem eventVolume_children_le {x : ℕ → M2.LazyLetter} {H K J : M2.Window}
    {E F G : Finset ℕ} (hH : H.Within J) (hK : K.Within J)
    (hHK : H.hi ≤ K.lo) (hE : E ⊆ G) (hF : F ⊆ G) (q : ℕ) :
    eventVolume x H E q + eventVolume x K F q ≤ eventVolume x J G q := by
  classical
  have hsubH : eligibleEventStarts x H E q ⊆ eligibleEventStarts x J G q := by
    intro i hi
    obtain ⟨hiE, e, he, hs, hlo, hhi⟩ := mem_eligibleEventStarts.mp hi
    exact mem_eligibleEventStarts.mpr ⟨hE hiE, e, he, hs, hH.1.trans hlo, hhi.trans_le hH.2⟩
  have hsubK : eligibleEventStarts x K F q ⊆ eligibleEventStarts x J G q := by
    intro i hi
    obtain ⟨hiF, e, he, hs, hlo, hhi⟩ := mem_eligibleEventStarts.mp hi
    exact mem_eligibleEventStarts.mpr ⟨hF hiF, e, he, hs, hK.1.trans hlo, hhi.trans_le hK.2⟩
  calc
    _ ≤ (∑ i ∈ eligibleEventStarts x H E q, (eventOutgoingCells x J q i).card) +
        ∑ i ∈ eligibleEventStarts x K F q, (eventOutgoingCells x J q i).card :=
      Nat.add_le_add
        (Finset.sum_le_sum fun i _ => Finset.card_le_card (eventOutgoingCells_restrict hH q i))
        (Finset.sum_le_sum fun i _ => Finset.card_le_card (eventOutgoingCells_restrict hK q i))
    _ = ∑ i ∈ eligibleEventStarts x H E q ∪ eligibleEventStarts x K F q,
        (eventOutgoingCells x J q i).card :=
      (Finset.sum_union (eligibleEventStarts_disjoint hHK q)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.union_subset hsubH hsubK)

/-- The full lower-level potential is also subadditive under disjoint physical
children and eligibility deletion; no new carrier restriction is required. -/
theorem lowerEventVolume_children_le {x : ℕ → M2.LazyLetter} {H K J : M2.Window}
    {E F G : Finset ℕ} (hH : H.Within J) (hK : K.Within J)
    (hHK : H.hi ≤ K.lo) (hE : E ⊆ G) (hF : F ⊆ G) (t : ℕ) :
    lowerEventVolume x H E t + lowerEventVolume x K F t ≤ lowerEventVolume x J G t := by
  unfold lowerEventVolume
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun q _ => eventVolume_children_le hH hK hHK hE hF q

/-- The potential decreases under physical restriction and eligibility deletion. -/
theorem lowerEventVolume_restrict {x : ℕ → M2.LazyLetter} {H J : M2.Window}
    {E F : Finset ℕ} (hH : H.Within J) (hE : E ⊆ F) (t : ℕ) :
    lowerEventVolume x H E t ≤ lowerEventVolume x J F t := by
  apply Finset.sum_le_sum
  intro q hq
  exact (eventVolume_restrict hH q).trans (eventVolume_mono_eligible hE q)

/-- An outgoing span always includes its own physical start. -/
theorem self_mem_eventOutgoingCells {x : ℕ → M2.LazyLetter} {J : M2.Window}
    {q i : ℕ} (hi : i < J.hi) : i ∈ eventOutgoingCells x J q i := by
  exact mem_eventOutgoingCells.mpr ⟨le_rfl, hi, fun f hf hif =>
    hif.le.trans (event_start_le_finish hf)⟩

/-- Every eligible event contributes at least one unit to its outgoing volume. -/
theorem eventCount_le_eventVolume (x : ℕ → M2.LazyLetter) (J : M2.Window)
    (E : Finset ℕ) (q : ℕ) : eventCount x J E q ≤ eventVolume x J E q := by
  classical
  change (eligibleEventStarts x J E q).card ≤ _
  calc
    _ = ∑ _i ∈ eligibleEventStarts x J E q, 1 := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hiE, e, he, hei, heJ⟩ := mem_eligibleEventStarts.mp hi
      exact Finset.one_le_card.mpr ⟨i, self_mem_eventOutgoingCells
        (hei ▸ (event_start_le_finish he).trans_lt heJ.2)⟩

end MonoidProduct.FixedHeight
