import MonoidProduct.Dyck.M2.EligibleListGeometry

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact reset multiplicity in an injective physical eligible list -/
namespace MonoidProduct.M2

/-- The true reset starts in a public eligible coordinate list. -/
noncomputable def listResetStarts {n k : ℕ} (e : Fin k → Fin n) (x : Fin n → LazyLetter) :
    Finset (Fin k) := Finset.univ.filter fun i => resetAt x (e i) = true

/-- List-coordinate reset starts map exactly to the physical eligible reset set. -/
theorem listResetStarts_image {n k : ℕ} (e : Fin k → Fin n) (x : Fin n → LazyLetter) :
    (listResetStarts e x).image (fun i => (e i).val) =
      eligibleResets (extendWord x) (hostWindow n) (listMask e) := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j, hp, he⟩ := (resetAt_true_iff x (e a)).mp (Finset.mem_filter.mp ha).2
    refine mem_eligibleResets.mpr ⟨?_, j.val, ?_, hp, ?_⟩
    · exact mem_eligible.mpr ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩,
        Nat.zero_le _, (e a).isLt⟩
    · exact mem_positions.mpr ⟨Nat.zero_le _, j.isLt⟩
    · simpa using he
  · intro ht
    obtain ⟨ht, j, hj, hp, he⟩ := mem_eligibleResets.mp ht
    obtain ⟨a, _, hta⟩ := Finset.mem_image.mp (mem_eligible.mp ht).1
    have hjn : j < n := (mem_positions.mp hj).2
    let jf : Fin n := ⟨j, hjn⟩
    refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hta⟩
    apply (resetAt_true_iff x (e a)).mpr
    refine ⟨jf, ?_, ?_⟩
    · simpa only [jf, hta] using hp
    · rw [← hta] at he
      simpa only [extendWord, dif_pos hjn, dif_pos (e a).isLt, jf] using he

/-- An injective physical eligible list preserves reset multiplicity exactly. -/
theorem listResetStarts_card {n k : ℕ} (e : Fin k → Fin n) (he : Function.Injective e)
    (x : Fin n → LazyLetter) :
    (listResetStarts e x).card = eligibleResetCount (extendWord x) (hostWindow n) (listMask e) := by
  rw [eligibleResetCount, ← listResetStarts_image,
    Finset.card_image_of_injective _ (fun i j h => he (Fin.ext h))]

/-- Exact real-valued indicator-sum form of the physical eligible reset count. -/
theorem eligibleResetCount_list_sum {n k : ℕ} (e : Fin k → Fin n) (he : Function.Injective e)
    (x : Fin n → LazyLetter) :
    (eligibleResetCount (extendWord x) (hostWindow n) (listMask e) : ℝ) =
      ∑ i, if resetAt x (e i) = true then (1 : ℝ) else 0 := by
  rw [← listResetStarts_card e he]
  simp only [listResetStarts, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

end MonoidProduct.M2
