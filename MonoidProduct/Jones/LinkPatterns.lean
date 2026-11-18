/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.Rank

/-!
# Link patterns and the reconstruction of a rank layer

`square-root-products-and-optimization.tex`, Section `jt:actions-section`.  The *upper link
pattern* of a Jones diagram records, for every upper endpoint, its upper partner, or that it lies
on a through string; the *lower link pattern* records the same for the lower row.

* `eq_of_patterns`: the two link patterns determine the diagram, because planarity makes the
  through strings join the through endpoints of the two rows in order (`through_order`).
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
private theorem upperPattern_eq_some_iff (d : Diagram n) (i j : Fin n) :
    d.upperPattern i = some j ↔ d.mate (upper i) = upper j := by
  unfold upperPattern
  split_ifs with h
  · simp [Fin.ext_iff]
  · simp only [false_iff]
    intro h'
    exact h (h' ▸ j.isLt)

/-- The lower pattern reads the column of the lower partner. -/
private theorem lowerPattern_eq_some_iff (d : Diagram n) (j k : Fin n) :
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

/-- If `d` and `e` have the same through endpoints and the same through strings left of `i`,
then `e` does not send `i` further right than `d` does: the lower endpoint `k` of `d`'s string
would start in `e` left of `i` (`through_order`), where the two diagrams agree. -/
private theorem not_lt_of_through {d e : Diagram n} (hT : d.upperThrough = e.upperThrough)
    (hL : d.lowerThrough = e.lowerThrough) {i k l : Fin n}
    (ih : ∀ i' < i, i' ∈ d.upperThrough → d.mate (upper i') = e.mate (upper i'))
    (hk : d.mate (upper i) = lower k) (hl : e.mate (upper i) = lower l) : ¬ k < l := by
  intro hkl
  have hkL : k ∈ e.lowerThrough := by rw [← hL]; exact d.mem_lowerThrough_of_paired hk
  obtain ⟨i', hi'⟩ := exists_upper_of_lt _ (Finset.mem_filter.mp hkL).2
  have he : e.mate (upper i') = lower k := (e.mate_eq_iff _ _).1 hi'
  have hii : i' < i := by
    rcases lt_trichotomy i' i with h | rfl | h
    · exact h
    · exact absurd (lower_injective (he.symm.trans hl)) hkl.ne
    · exact absurd (e.through_order hl he h) (lt_asymm hkl)
  have hmem : i' ∈ d.upperThrough := by rw [hT]; exact e.mem_upperThrough_of_paired he
  have hd := ih i' hii hmem
  rw [he, ← hk] at hd
  exact hii.ne (Fin.ext (by simpa using congrArg Fin.val (d.mate_injective hd)))

/-- Two diagrams with the same upper and the same lower through endpoints have the same through
strings: both join these endpoints in order. -/
private theorem mate_upper_eq_of_through {d e : Diagram n}
    (hT : d.upperThrough = e.upperThrough) (hL : d.lowerThrough = e.lowerThrough) :
    ∀ i ∈ d.upperThrough, d.mate (upper i) = e.mate (upper i) := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi
    have hi' : i ∈ e.upperThrough := by rw [← hT]; exact hi
    have hk := d.mate_upper_throughTarget i hi
    have hl := e.mate_upper_throughTarget i hi'
    rcases lt_trichotomy (d.throughTarget i hi) (e.throughTarget i hi') with h | h | h
    · exact absurd h (not_lt_of_through hT hL ih hk hl)
    · rw [hk, hl, h]
    · exact absurd h (not_lt_of_through hT.symm hL.symm
        (fun i' h' hm => (ih i' h' (by rw [hT]; exact hm)).symm) hl hk)

/-- **The two link patterns determine the diagram.** -/
theorem eq_of_patterns {d e : Diagram n} (hu : d.upperPattern = e.upperPattern)
    (hl : d.lowerPattern = e.lowerPattern) : d = e := by
  have hT : d.upperThrough = e.upperThrough := by
    ext i
    rw [← upperPattern_eq_none_iff, ← upperPattern_eq_none_iff, hu]
  have hL : d.lowerThrough = e.lowerThrough := by
    ext j
    rw [← lowerPattern_eq_none_iff, ← lowerPattern_eq_none_iff, hl]
  have hup (i : Fin n) : d.mate (upper i) = e.mate (upper i) := by
    by_cases hi : i ∈ d.upperThrough
    · exact mate_upper_eq_of_through hT hL i hi
    · obtain ⟨j, hj⟩ := exists_upper_of_lt _ (by simpa [upperThrough] using hi)
      have he := (upperPattern_eq_some_iff d i j).2 hj
      rw [hu, upperPattern_eq_some_iff] at he
      rw [hj, he]
  have hlow (j : Fin n) : d.mate (lower j) = e.mate (lower j) := by
    by_cases hj : j ∈ d.lowerThrough
    · obtain ⟨i, hi⟩ := exists_upper_of_lt _ (Finset.mem_filter.mp hj).2
      exact hi.trans ((e.mate_eq_iff _ _).1
        ((hup i).symm.trans ((d.mate_eq_iff _ _).1 hi))).symm
    · obtain ⟨k, hk⟩ := exists_lower_of_ge _ (by simpa [lowerThrough] using hj)
      have he := (lowerPattern_eq_some_iff d j k).2 hk
      rw [hl, lowerPattern_eq_some_iff] at he
      rw [hk, he]
  apply Diagram.ext
  funext v
  obtain ⟨u, rfl⟩ := boundary_surjective v
  cases u with
  | inl i => exact hup i
  | inr j => exact hlow j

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
