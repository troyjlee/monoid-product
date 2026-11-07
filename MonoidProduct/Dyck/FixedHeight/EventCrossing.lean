import MonoidProduct.Dyck.FixedHeight.Events

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# At most `q` level-`q` events cross a physical cut

The cut `c` lies between coordinates `c-1` and `c`. Crossing means
`start < c ≤ finish`, so level-zero singleton events never cross a cut.
The proof charges each new crossing to an old crossing, with at most one
additional successor pair straddling the cut.
-/

namespace MonoidProduct.FixedHeight

/-- Starts of all level-`q` events crossing the cut immediately before `c`. -/
noncomputable def crossingStarts (x : ℕ → M2.LazyLetter) (q c : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range c).filter fun i => ∃ e, IsEvent x q e ∧ e.start = i ∧ c ≤ e.finish

/-- Crossing-set membership records the exact two endpoint inequalities. -/
@[simp] theorem mem_crossingStarts {x : ℕ → M2.LazyLetter} {q c i : ℕ} :
    i ∈ crossingStarts x q c ↔
      i < c ∧ ∃ e, IsEvent x q e ∧ e.start = i ∧ c ≤ e.finish := by
  classical
  simp [crossingStarts]

/-- Weak endpoint monotonicity follows from strict ordering and start uniqueness. -/
theorem event_finish_mono {x : ℕ → M2.LazyLetter} {q : ℕ} {e f : SignedEvent}
    (he : IsEvent x q e) (hf : IsEvent x q f) (h : e.start ≤ f.start) :
    e.finish ≤ f.finish := by
  rcases lt_or_eq_of_le h with h | h
  · exact (event_finish_strictMono he hf h).le
  · exact le_of_eq (congrArg SignedEvent.finish (event_start_injective he hf h))

/-- At one hierarchy step there is at most one new crossing start. -/
theorem crossingStarts_new_card_le_one (x : ℕ → M2.LazyLetter) (q c : ℕ) :
    (crossingStarts x (q + 1) c \ crossingStarts x q c).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi, hni⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨hj, hnj⟩ := Finset.mem_sdiff.mp hj
  obtain ⟨hic, e, he, hei, hce⟩ := mem_crossingStarts.mp hi
  obtain ⟨hjc, f, hf, hfj, hcf⟩ := mem_crossingStarts.mp hj
  obtain ⟨a, b, hab, hs, rfl⟩ := he
  obtain ⟨d, v, hdv, ht, rfl⟩ := hf
  change a.start = i at hei
  change d.start = j at hfj
  change c ≤ b.finish at hce
  change c ≤ v.finish at hcf
  have hac : a.finish < c := by
    by_contra hn
    exact hni (mem_crossingStarts.mpr ⟨hic, a, hab.1, hei, by omega⟩)
  have hdc : d.finish < c := by
    by_contra hn
    exact hnj (mem_crossingStarts.mpr ⟨hjc, d, hdv.1, hfj, by omega⟩)
  rcases lt_trichotomy i j with hij | hij | hji
  · have hbd := hab.no_between hdv.1 (by omega)
    have hbf := event_finish_mono hab.2.1 hdv.1 hbd
    omega
  · exact hij
  · have hva := hdv.no_between hab.1 (by omega)
    have hvf := event_finish_mono hdv.2.1 hab.1 hva
    omega

/-- Level-zero events cannot cross any physical cut. -/
@[simp] theorem crossingStarts_zero (x : ℕ → M2.LazyLetter) (c : ℕ) :
    crossingStarts x 0 c = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hic, e, he, hei, hce⟩ := mem_crossingStarts.mp hi
  have hef := he.1
  omega

/-- Exact all-height crossing bound: at most `q` level-`q` hulls cross a cut. -/
theorem crossingStarts_card_le (x : ℕ → M2.LazyLetter) (q c : ℕ) :
    (crossingStarts x q c).card ≤ q := by
  classical
  induction q with
  | zero => simp
  | succ q ih =>
      have hnew := crossingStarts_new_card_le_one x q c
      have hpart := Finset.card_sdiff_add_card_inter
        (crossingStarts x (q + 1) c) (crossingStarts x q c)
      have hold : ((crossingStarts x (q + 1) c) ∩ (crossingStarts x q c)).card ≤ q :=
        (Finset.card_le_card Finset.inter_subset_right).trans ih
      omega

/-- Starts of events whose closed hull contains one specified physical site. -/
noncomputable def coveringStarts (x : ℕ → M2.LazyLetter) (q c : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (c + 1)).filter fun i =>
    ∃ e, IsEvent x q e ∧ e.start = i ∧ c ≤ e.finish

/-- An event covering `c` either crosses the cut before `c` or starts at `c`. -/
theorem coveringStarts_subset (x : ℕ → M2.LazyLetter) (q c : ℕ) :
    coveringStarts x q c ⊆ insert c (crossingStarts x q c) := by
  classical
  intro i hi
  obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
  have hic := Finset.mem_range.mp hi
  rcases lt_or_eq_of_le (show i ≤ c by omega) with h | h
  · exact Finset.mem_insert_of_mem (mem_crossingStarts.mpr ⟨h, he⟩)
  · subst i
    exact Finset.mem_insert_self _ _

/-- At most `q+1` level-`q` closed hulls cover any physical coordinate. -/
theorem coveringStarts_card_le (x : ℕ → M2.LazyLetter) (q c : ℕ) :
    (coveringStarts x q c).card ≤ q + 1 := by
  classical
  calc
    _ ≤ (insert c (crossingStarts x q c)).card :=
      Finset.card_le_card (coveringStarts_subset x q c)
    _ ≤ (crossingStarts x q c).card + 1 := Finset.card_insert_le _ _
    _ ≤ q + 1 := Nat.add_le_add_right (crossingStarts_card_le x q c) 1

end MonoidProduct.FixedHeight
