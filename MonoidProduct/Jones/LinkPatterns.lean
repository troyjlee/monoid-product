/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.Aperiodic

/-!
# Link patterns and the reconstruction of a rank layer

`square-root-products-and-optimization.tex`, Section `jt:actions-section`.  The *upper link
pattern* of a Jones diagram records, for every upper endpoint, its upper partner, or that it lies
on a through string; the *lower link pattern* records the same for the lower row.

* `eq_of_patterns`: the two link patterns determine the diagram, because planarity makes the
  through strings join the through endpoints of the two rows in order (`eq_of_cups_subset`).
  `upperPattern_eq_some_iff`, `lowerPattern_eq_some_iff` read the patterns from the partner map.
* `upperPattern_mul_of_rank_eq`, `lowerPattern_mul_of_rank_eq`: a product that keeps the rank of
  its left factor keeps that factor's upper pattern, and one that keeps the rank of its right
  factor keeps that factor's lower pattern ("right multiplication preserving rank `p` cannot change
  the upper link pattern", proof of `jt:recover-layer`).
* `patternGlue a b`: the diagram with the upper pattern of `a` and the lower pattern of `b`, when
  one exists.  **`patternGlue_of_factors`**: if `x = a * y = z * b` and `a`, `b` have the rank of
  `x`, then `x = patternGlue a b`.  This is the reconstruction step of `jt:recover-layer` (from
  the first prefix and the latest suffix entering `I_p`), and, at the minimum rank, of
  `jt:rectangular-lift` for `J_n`.  The two crossing intervals may overlap: their boundary
  patterns are combined, their products are never multiplied.
-/

namespace MonoidProduct.Jones.Diagram

variable {n : ℕ}

/-- The upper link pattern: the upper partner of every upper endpoint, `none` on a through
string. -/
def upperPattern (d : Diagram n) (i : Fin n) : Option (Fin n) :=
  if h : (d.mate (upper i)).val < n then some ⟨(d.mate (upper i)).val, h⟩ else none

/-- The lower link pattern: the column of the lower partner of every lower endpoint, `none` on a
through string. -/
def lowerPattern (d : Diagram n) (j : Fin n) : Option (Fin n) :=
  if h : n ≤ (d.mate (lower j)).val then
    some ⟨2 * n - 1 - (d.mate (lower j)).val, by have := (d.mate (lower j)).isLt; omega⟩
  else none

/-- An upper endpoint has no upper partner exactly when it lies on a through string. -/
theorem upperPattern_eq_none_iff (d : Diagram n) (i : Fin n) :
    d.upperPattern i = none ↔ i ∈ d.upperThrough := by
  simp [upperPattern, upperThrough]

/-- A lower endpoint has no lower partner exactly when it lies on a through string. -/
theorem lowerPattern_eq_none_iff (d : Diagram n) (j : Fin n) :
    d.lowerPattern j = none ↔ j ∈ d.lowerThrough := by
  simp [lowerPattern, lowerThrough]

/-- A boundary position before the lower row is an upper position. -/
private theorem exists_upper_of_lt (v : Fin (2 * n)) (h : v.val < n) : ∃ i, v = upper i :=
  ⟨⟨v.val, h⟩, Fin.ext rfl⟩

/-- A boundary position in the lower row is a lower position. -/
private theorem exists_lower_of_ge (v : Fin (2 * n)) (h : n ≤ v.val) : ∃ k, v = lower k :=
  ⟨⟨2 * n - 1 - v.val, by omega⟩, Fin.ext (by simp only [lower_val]; omega)⟩

/-- The upper pattern reads the upper partner. -/
theorem upperPattern_eq_some_iff (d : Diagram n) (i j : Fin n) :
    d.upperPattern i = some j ↔ d.mate (upper i) = upper j := by
  unfold upperPattern
  split_ifs with h
  · simp [Fin.ext_iff]
  · simp only [false_iff]
    intro h'
    exact h (h' ▸ j.isLt)

/-- The lower pattern reads the column of the lower partner. -/
theorem lowerPattern_eq_some_iff (d : Diagram n) (j k : Fin n) :
    d.lowerPattern j = some k ↔ d.mate (lower j) = lower k := by
  unfold lowerPattern
  split_ifs with h
  · simp only [Option.some.injEq, Fin.ext_iff, lower_val]
    have := (d.mate (lower j)).isLt
    have := k.isLt
    omega
  · simp only [false_iff]
    intro h'
    exact h (h' ▸ lower_ge k)

/-- **The two link patterns determine the diagram**: the cups agree, and so do the through
endpoints, which planarity joins in order (`eq_of_cups_subset`). -/
theorem eq_of_patterns {d e : Diagram n} (hu : d.upperPattern = e.upperPattern)
    (hl : d.lowerPattern = e.lowerPattern) : d = e := by
  apply eq_of_cups_subset
  · intro i j h
    have h' := (upperPattern_eq_some_iff d i j).2 h
    rw [hu] at h'
    exact (upperPattern_eq_some_iff e i j).1 h'
  · intro i j h
    have h' := (lowerPattern_eq_some_iff d i j).2 h
    rw [hl] at h'
    exact (lowerPattern_eq_some_iff e i j).1 h'
  · have hT : d.upperThrough = e.upperThrough := by
      ext i
      rw [← upperPattern_eq_none_iff, ← upperPattern_eq_none_iff, hu]
    exact (congrArg Finset.card hT).le

/-- A product that keeps the rank of its left factor keeps that factor's upper pattern. -/
theorem upperPattern_mul_of_rank_eq {a z : Diagram n} (h : (a * z).rank = a.rank) :
    (a * z).upperPattern = a.upperPattern := by
  have hT : (a * z).upperThrough = a.upperThrough :=
    Finset.eq_of_subset_of_card_le (upperThrough_mul_subset a z) h.ge
  funext i
  by_cases hi : i ∈ a.upperThrough
  · rw [(upperPattern_eq_none_iff _ _).2 hi, (upperPattern_eq_none_iff _ _).2 (hT ▸ hi)]
  · obtain ⟨j, hj⟩ := exists_upper_of_lt _ (by simpa [upperThrough] using hi)
    rw [(upperPattern_eq_some_iff a i j).2 hj,
      (upperPattern_eq_some_iff (a * z) i j).2 (paired_upper_mul a z hj)]

/-- A product that keeps the rank of its right factor keeps that factor's lower pattern. -/
theorem lowerPattern_mul_of_rank_eq {z b : Diagram n} (h : (z * b).rank = b.rank) :
    (z * b).lowerPattern = b.lowerPattern := by
  have hL : (z * b).lowerThrough = b.lowerThrough :=
    Finset.eq_of_subset_of_card_le (lowerThrough_mul_subset z b)
      (by rw [lowerThrough_card_eq_rank, lowerThrough_card_eq_rank, h])
  funext j
  by_cases hj : j ∈ b.lowerThrough
  · rw [(lowerPattern_eq_none_iff _ _).2 hj, (lowerPattern_eq_none_iff _ _).2 (hL ▸ hj)]
  · obtain ⟨k, hk⟩ := exists_lower_of_ge _ (by simpa [lowerThrough] using hj)
    rw [(lowerPattern_eq_some_iff b j k).2 hk,
      (lowerPattern_eq_some_iff (z * b) j k).2 (paired_lower_mul z b hk)]

open Classical in
/-- The diagram with the upper pattern of `a` and the lower pattern of `b`, when one exists
(`a` otherwise). -/
noncomputable def patternGlue (a b : Diagram n) : Diagram n :=
  if h : ∃ d : Diagram n, d.upperPattern = a.upperPattern ∧ d.lowerPattern = b.lowerPattern then
    h.choose
  else a

/-- `patternGlue a b` is the diagram with the upper pattern of `a` and the lower pattern
of `b`. -/
theorem patternGlue_eq {a b d : Diagram n} (hu : d.upperPattern = a.upperPattern)
    (hl : d.lowerPattern = b.lowerPattern) : patternGlue a b = d := by
  unfold patternGlue
  split_ifs with h
  · exact eq_of_patterns (h.choose_spec.1.trans hu.symm) (h.choose_spec.2.trans hl.symm)
  · exact absurd ⟨d, hu, hl⟩ h

/-- **Reconstruction from the two crossing products** (`jt:recover-layer`, and
`jt:rectangular-lift` for `J_n`): if `x = a * y = z * b` and both `a` and `b` have the rank of
`x`, then `x` is the diagram with the upper pattern of `a` and the lower pattern of `b`. -/
theorem patternGlue_of_factors {a b x y z : Diagram n} (hay : a * y = x) (hzb : z * b = x)
    (ha : a.rank = x.rank) (hb : b.rank = x.rank) : patternGlue a b = x := by
  apply patternGlue_eq
  · rw [← hay]
    exact upperPattern_mul_of_rank_eq (by rw [hay, ha])
  · rw [← hzb]
    exact lowerPattern_mul_of_rank_eq (by rw [hzb, hb])

end MonoidProduct.Jones.Diagram
