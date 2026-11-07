import MonoidProduct.Dyck.M2.StratifiedPhysicalResets
import MonoidProduct.Dyck.M2.BoundaryRecursion
import MonoidProduct.Infix.SeparatorRanks

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Central physical resets as a mathematical isolation event -/
namespace MonoidProduct.M2
open MonoidProduct.Infix MonoidProduct.Infix.SeparatorRanks

/-- A specification-only marker word for actual physical reset starts.
This word is never supplied as a free query oracle to the algorithm. -/
noncomputable def resetMarkerWord {n : ℕ} (x : M2Word n) : Word n :=
  fun i => if resetAt x i = true then 2 else 0

/-- The marker positions are exactly the physical reset starts. -/
theorem resetMarker_marks {n : ℕ} (x : M2Word n) :
    marks (resetMarkerWord x) = listResetStarts id x := by
  classical
  ext i
  by_cases h : resetAt x i = true
  · simp [marks, resetMarkerWord, listResetStarts, h]
  · simp [marks, resetMarkerWord, listResetStarts, h]

/-- The specification marker count is exactly the actual physical reset count. -/
theorem resetMarker_count {n : ℕ} (x : M2Word n) : twoCount (resetMarkerWord x) = resetCount x := by
  rw [← marks_card, resetMarker_marks, listResetStarts_card id Function.injective_id, listMask_id]
  rfl

/-- Ordering the marker positions agrees with ordering the actual physical resets. -/
theorem resetMarker_rank {n : ℕ} (x : M2Word n) (i : Fin n) :
    rank (resetMarkerWord x) i = resetPrefixRank (extendWord x) (hostWindow n) (Finset.range n) i.val := by
  classical
  have himg := listResetStarts_image (id : Fin n → Fin n) x
  rw [listMask_id] at himg
  have he : ((marks (resetMarkerWord x)).filter (fun j => j < i)).image Fin.val =
      (eligibleResets (extendWord x) (hostWindow n) (Finset.range n)).filter (fun j => j < i.val) := by
    rw [resetMarker_marks, ← himg]
    ext t
    constructor
    · intro ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨j, (Finset.mem_filter.mp hj).1, rfl⟩, (Finset.mem_filter.mp hj).2⟩
    · intro ht
      obtain ⟨ht, hti⟩ := Finset.mem_filter.mp ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hti⟩, rfl⟩
  unfold rank resetPrefixRank
  rw [← he, Finset.card_image_of_injective _ Fin.val_injective]

/-- The distinguished site set consists of the central half of physical reset starts. -/
noncomputable def centralPhysicalResetSites {k b : ℕ} (x : M2Word (k * b)) :
    Finset (StratifiedSite k b) := (centralMarks (resetMarkerWord x)).image finProdFinEquiv.symm

/-- Every distinguished site really is a physical reset. -/
theorem centralPhysicalResetSites_subset {k b : ℕ} (x : M2Word (k * b)) :
    centralPhysicalResetSites x ⊆ physicalResetSites x := by
  classical
  intro q hq
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
  have hm := (centralMarks_spec hi).1
  have hr : resetAt x i = true := by
    by_contra hn
    simp [resetMarkerWord, hn] at hm
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [Equiv.apply_symm_apply]
  exact hr

/-- At least half of all reset starts belong to the distinguished isolation set. -/
theorem centralPhysicalResetSites_half {k b : ℕ} (x : M2Word (k * b)) :
    (physicalResetSites x).card ≤ 2 * (centralPhysicalResetSites x).card := by
  rw [physicalResetSites_card, centralPhysicalResetSites,
    Finset.card_image_of_injective _ finProdFinEquiv.symm.injective]
  simpa only [resetMarker_count] using centralMarks_half (resetMarkerWord x)

/-- A valid reset whose start is in the central marker set gives the precise
three-quarter contraction of both strict physical child reset counts. -/
theorem central_reset_label_progress {n M : ℕ} (x : M2Word n) (p : ResetLabel n)
    (hp : resetLabelValid x p) (hi : p.1 ∈ centralMarks (resetMarkerWord x)) :
    ResetProgress M x (some (.inl p)) := by
  by_cases hm : resetCount x < M
  · exact resetProgress_small x _ hm hp
  · have hc := centralMarks_spec hi
    rw [resetMarker_count, resetMarker_rank] at hc
    have hr : p.1.val ∈ eligibleResets (extendWord x) (hostWindow n) (Finset.range n) := by
      apply signed_pair_mem_resets
        (mem_positions.mpr ⟨Nat.zero_le _, p.1.isLt⟩)
        (mem_positions.mpr ⟨Nat.zero_le _, p.2.1.isLt⟩)
        (Finset.mem_range.mpr p.1.isLt) hp.1
      · simpa using hp.2.1
      · simpa using hp.2.2
    have hcount : eligibleResetCount (extendWord x) (hostWindow n) (Finset.range n) =
        resetCount x := rfl
    have hbal := central_half_reset_children
      (mem_positions.mpr ⟨Nat.zero_le _, p.1.isLt⟩ : p.1.val ∈ (hostWindow n).positions)
      (mem_positions.mpr ⟨Nat.zero_le _, p.2.1.isLt⟩) hp.1.1 hr
      (by rw [hcount]; omega) (by rw [hcount]; omega)
    apply resetProgress_large x p (by omega)
    · simpa only [resetCount_leftWord, hcount] using hbal.1
    · simpa only [resetCount_rightWord, hcount] using hbal.2

end MonoidProduct.M2
