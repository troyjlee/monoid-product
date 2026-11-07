import MonoidProduct.Dyck.M2.EligibleLowCost

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Public eligible-list and physical-window semantic bridge

The actual query routines use a finite list of eligible source coordinates;
the geometric induction uses a public finite mask of physical natural indices.
This file identifies their counts, outgoing volumes, and ZERO predicates.
-/
namespace MonoidProduct.M2
open QuantumQueryComplexity MonoidProduct.Infix
open scoped BigOperators

/-- The public physical mask represented by an eligible coordinate list. -/
def listMask {n k : ℕ} (e : Fin k → Fin n) : Finset ℕ :=
  Finset.univ.image (fun i => (e i).val)

/-- Endpoint classification reports a pair exactly for increasing, equal,
nonidentity source endpoints. -/
theorem classifyEligible_isPair {n : ℕ} (i j : Fin n) (a b : LazyLetter) :
    (classifyEligible i j a b).isPair = true ↔ i < j ∧ a ≠ none ∧ a = b := by
  by_cases hij : i < j
  · cases a <;> cases b <;> simp [classifyEligible, hij, EligibleLabel.isPair]
    split_ifs <;> simp_all [EligibleLabel.isPair]
  · simp [classifyEligible, hij, EligibleLabel.isPair]

/-- Every genuine consecutive physical pair has the canonical next coordinate. -/
theorem consecutive_nextCoordinate {n : ℕ} (x : Fin n → LazyLetter) (i j : Fin n)
    (h : ConsecutiveActive (extendWord x) i.val j.val) : nextCoordinate x i = j.val := by
  have hle : nextCoordinate x i ≤ j.val :=
    Nat.find_min' (exists_next x i) ⟨h.1, Or.inr ⟨j.isLt, h.2.2.1⟩⟩
  have hs := nextCoordinate_spec x i
  by_contra he
  have hlt : nextCoordinate x i < j.val := by omega
  exact (hs.2.2 (hlt.trans j.isLt)) (h.2.2.2 _ hs.1 hlt)

/-- Reset-at-coordinate truth is exactly the physical consecutive-active,
equal-sign condition, with all idle positions preserved. -/
theorem resetAt_true_iff {n : ℕ} (x : Fin n → LazyLetter) (i : Fin n) :
    resetAt x i = true ↔ ∃ j : Fin n,
      ConsecutiveActive (extendWord x) i.val j.val ∧ x i = x j := by
  have hs := nextCoordinate_spec x i
  constructor
  · intro ht
    unfold resetAt at ht
    split_ifs at ht with hn
    · let j : Fin n := ⟨nextCoordinate x i, hn⟩
      obtain ⟨hij, hi, he⟩ := (classifyEligible_isPair i j (x i) (x j)).mp ht
      refine ⟨j, ⟨hij, by simpa using hi, ?_, ?_⟩, he⟩
      · simpa [j] using hs.2.2 hn
      · intro t hit htj
        exact nextCoordinate_gap x i t hit htj
  · rintro ⟨j, hpair, he⟩
    have hn := consecutive_nextCoordinate x i j hpair
    have hlt : nextCoordinate x i < n := by rw [hn]; exact j.isLt
    unfold resetAt
    rw [dif_pos hlt]
    apply (classifyEligible_isPair _ _ _ _).mpr
    have hj : (⟨nextCoordinate x i, hlt⟩ : Fin n) = j := Fin.ext hn
    rw [hj]
    exact ⟨hpair.1, by simpa using hpair.2.1, he⟩

/-- Active list entries map exactly onto the physical eligible-active set. -/
theorem activeListSet_image {n k : ℕ} (e : Fin k → Fin n) (x : Fin n → LazyLetter) :
    (activeListSet e x).image (fun i => (e i).val) =
      eligibleActive (extendWord x) (hostWindow n) (listMask e) := by
  ext t
  simp only [Finset.mem_image, mem_eligibleActive, mem_eligible, hostWindow]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have ha := (Finset.mem_filter.mp hi).2
    exact ⟨⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, Nat.zero_le _, (e i).isLt⟩,
      by simpa using ha⟩
  · rintro ⟨⟨ht, _, _⟩, ha⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ha⟩, rfl⟩

/-- Injective public lists give the exact physical active-eligible count. -/
theorem activeListCount_eq_geometry {n k : ℕ} (e : Fin k → Fin n) (he : Function.Injective e)
    (x : Fin n → LazyLetter) :
    activeListCount e x = activeEligibleCount (extendWord x) (hostWindow n) (listMask e) := by
  rw [← activeListSet_card, activeEligibleCount, ← activeListSet_image]
  exact (Finset.card_image_of_injective _ (fun i j h => he (Fin.ext h))).symm

/-- The public list cardinality is the eligible-mask size when no coordinate
is duplicated. -/
theorem listMask_size {n k : ℕ} (e : Fin k → Fin n) (he : Function.Injective e) :
    eligibleSize (hostWindow n) (listMask e) = k := by
  have hsub : listMask e ⊆ (hostWindow n).positions := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact mem_positions.mpr ⟨Nat.zero_le _, (e i).isLt⟩
  rw [eligibleSize, eligible, Finset.inter_eq_left.mpr hsub, listMask,
    Finset.card_image_of_injective _ (fun i j h => he (Fin.ext h))]
  simp

/-- The actual routine's list volume is exactly the geometric sum of disjoint
physical outgoing gaps, including the sentinel gap. -/
theorem activeListVolume_eq_geometry {n k : ℕ} (e : Fin k → Fin n) (he : Function.Injective e)
    (x : Fin n → LazyLetter) :
    activeListVolume e x = eligibleVolume (extendWord x) (hostWindow n) (listMask e) := by
  rw [eligibleVolume_eq_sum, ← activeListSet_image]
  rw [Finset.sum_image]
  · simp_rw [← successorDistance_eq_card]
    simp [activeListVolume, activeListSet, Finset.sum_filter]
  · intro i _ j _ hij
    exact he (Fin.ext hij)

/-- The actual Boolean eligible-reset test is true exactly when the physical
eligible reset set is nonempty. -/
theorem anyEligibleReset_true_iff {n k : ℕ} (e : Fin k → Fin n) (x : Fin n → LazyLetter) :
    anyEligibleReset e x = true ↔
      0 < eligibleResetCount (extendWord x) (hostWindow n) (listMask e) := by
  rw [eligibleResetCount, Finset.card_pos]
  simp only [anyEligibleReset, List.any_eq_true, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, ⟨a, rfl⟩, hr⟩
    obtain ⟨j, hp, he⟩ := (resetAt_true_iff x (e a)).mp hr
    refine ⟨(e a).val, mem_eligibleResets.mpr ⟨?_, j.val, ?_, hp, ?_⟩⟩
    · exact mem_eligible.mpr ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩,
        Nat.zero_le _, (e a).isLt⟩
    · exact mem_positions.mpr ⟨Nat.zero_le _, j.isLt⟩
    · simpa using he
  · rintro ⟨t, ht⟩
    obtain ⟨ht, j, hj, hp, he⟩ := mem_eligibleResets.mp ht
    obtain ⟨a, _, hta⟩ := Finset.mem_image.mp (mem_eligible.mp ht).1
    let jf : Fin n := ⟨j, (mem_positions.mp hj).2⟩
    refine ⟨e a, ⟨a, rfl⟩, (resetAt_true_iff x (e a)).mpr ⟨jf, ?_, ?_⟩⟩
    · simpa only [jf, hta] using hp
    · have h := he
      rw [← hta] at h
      have hjn : j < n := (mem_positions.mp hj).2
      simpa only [extendWord_fin, extendWord, dif_pos hjn, dif_pos (e a).isLt, jf] using h

/-- The concrete total low-list verifier computes exactly the paper's ZERO
validity predicate, with no promise restriction. -/
theorem lowListZero_eq_geometry {n k : ℕ} (M : ℕ) (e : Fin k → Fin n)
    (he : Function.Injective e) (x : Fin n → LazyLetter) :
    lowListZero M e x = decide (activeEligibleCount (extendWord x) (hostWindow n) (listMask e) < M ∧
      eligibleResetCount (extendWord x) (hostWindow n) (listMask e) = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [lowListZero, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  rw [activeListCount_eq_geometry e he]
  have hr := anyEligibleReset_true_iff e x
  have hz : anyEligibleReset e x = false ↔
      eligibleResetCount (extendWord x) (hostWindow n) (listMask e) = 0 := by
    constructor
    · intro hf
      have hn : ¬ 0 < eligibleResetCount (extendWord x) (hostWindow n) (listMask e) := by
        intro hp
        have := hr.mpr hp
        simp [hf] at this
      omega
    · intro hz
      by_contra hf
      have ht : anyEligibleReset e x = true := Bool.eq_true_of_not_eq_false hf
      have := hr.mp ht
      omega
  rw [hz]

end MonoidProduct.M2
