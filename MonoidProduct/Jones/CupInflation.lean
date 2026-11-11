/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.CupRemoval
import MonoidProduct.Jones.Rank

/-! # Inserting an upper cup and a lower cup

Two concrete boundary insertions realize the row-preserving operation
`A_a d B_b` on a diagram of two fewer strands. This operation retains every
old string and preserves rank. Its specialization to the identity gives
asymmetric one-cup diagrams with independently chosen cup positions.
-/

namespace MonoidProduct.Jones.Diagram

open CupIndex

variable {n : ℕ}

/-- Embed physical columns after inserting two adjacent columns at `a`. -/
def columnSkip (a : Fin (n + 1)) (i : Fin n) : Fin (n + 2) :=
  ⟨skipVal a.val i.val, by
    have hi := i.isLt
    unfold skipVal
    split_ifs <;> omega⟩

/-- The first physical column of an inserted cup. -/
def columnLeft (a : Fin (n + 1)) : Fin (n + 2) := ⟨a.val, by omega⟩

/-- The second physical column of an inserted cup. -/
def columnRight (a : Fin (n + 1)) : Fin (n + 2) := ⟨a.val + 1, by omega⟩

/-- The surviving physical columns are embedded injectively. -/
theorem columnSkip_injective (a : Fin (n + 1)) : Function.Injective (columnSkip a) := by
  apply StrictMono.injective
  intro i j hij
  exact (skipVal_lt_iff a.val i.val j.val).2 hij

/-- Every enlarged column is one of the new cup endpoints or an old column. -/
theorem column_cases (a : Fin (n + 1)) (j : Fin (n + 2)) :
    j = columnLeft a ∨ j = columnRight a ∨ ∃ i, j = columnSkip a i := by
  by_cases h₀ : j.val = a.val
  · exact Or.inl (Fin.ext h₀)
  by_cases h₁ : j.val = a.val + 1
  · exact Or.inr (Or.inl (Fin.ext h₁))
  let i : Fin n := ⟨unskipVal a.val j.val, by
    have ha := a.isLt
    have hj := j.isLt
    unfold unskipVal
    split_ifs <;> omega⟩
  exact Or.inr (Or.inr ⟨i, (Fin.ext (skipVal_unskipVal a.val j.val h₀ h₁)).symm⟩)

/-- The boundary gap for inserting the upper cup first. -/
def upperCupGap (a : Fin (n + 1)) : Fin (2 * n + 1) := ⟨a.val, by omega⟩

/-- The boundary gap for inserting the lower cup after the upper insertion. -/
def lowerCupGap (b : Fin (n + 1)) : Fin (2 * (n + 1) + 1) :=
  ⟨2 * (n + 1) - b.val, by omega⟩

/-- Embed an old full boundary past independently chosen upper and lower cups. -/
def inflationBoundary (a b : Fin (n + 1)) (i : Fin (2 * n)) : Fin (2 * (n + 2)) :=
  cupSkip (lowerCupGap b) (cupSkip (upperCupGap a) i)

/-- The boundary embedding agrees with insertion of physical upper columns. -/
@[simp] theorem inflationBoundary_upper (a b : Fin (n + 1)) (i : Fin n) :
    inflationBoundary a b (upper i) = upper (columnSkip a i) := by
  apply Fin.ext
  change skipVal (2 * (n + 1) - b.val) (skipVal a.val i.val) = skipVal a.val i.val
  have hi := i.isLt
  have hb := b.isLt
  unfold skipVal
  split_ifs <;> omega

/-- The boundary embedding agrees with insertion of physical lower columns. -/
@[simp] theorem inflationBoundary_lower (a b : Fin (n + 1)) (i : Fin n) :
    inflationBoundary a b (lower i) = lower (columnSkip b i) := by
  apply Fin.ext
  change skipVal (2 * (n + 1) - b.val) (skipVal a.val (2 * n - 1 - i.val)) =
    2 * (n + 2) - 1 - skipVal b.val i.val
  have hi := i.isLt
  have ha := a.isLt
  have hb := b.isLt
  unfold skipVal
  split_ifs <;> omega

/-- The upper cup's left endpoint is unaffected by the later lower insertion. -/
@[simp] theorem cupSkip_upperCupGap_left (a b : Fin (n + 1)) :
    cupSkip (lowerCupGap b) (cupLeft (upperCupGap a)) = upper (columnLeft a) := by
  apply Fin.ext
  change skipVal (2 * (n + 1) - b.val) a.val = a.val
  have ha := a.isLt
  have hb := b.isLt
  unfold skipVal
  split_ifs <;> omega

/-- The upper cup's right endpoint is unaffected by the later lower insertion. -/
@[simp] theorem cupSkip_upperCupGap_right (a b : Fin (n + 1)) :
    cupSkip (lowerCupGap b) (cupRight (upperCupGap a)) = upper (columnRight a) := by
  apply Fin.ext
  change skipVal (2 * (n + 1) - b.val) (a.val + 1) = a.val + 1
  have ha := a.isLt
  have hb := b.isLt
  unfold skipVal
  split_ifs <;> omega

/-- Reversed lower boundary order puts the left boundary endpoint at the right
physical column of the new lower cup. -/
@[simp] theorem cupLeft_lowerCupGap (b : Fin (n + 1)) :
    cupLeft (lowerCupGap b) = lower (columnRight b) := by
  apply Fin.ext
  simp only [cupLeft, lowerCupGap, lower_val, columnRight]
  have hb := b.isLt
  omega

/-- The right boundary endpoint is the left physical lower column. -/
@[simp] theorem cupRight_lowerCupGap (b : Fin (n + 1)) :
    cupRight (lowerCupGap b) = lower (columnLeft b) := by
  apply Fin.ext
  simp only [cupRight, lowerCupGap, lower_val, columnLeft]
  have hb := b.isLt
  omega

/-- Insert an upper cup at `a,a+1` and a lower cup at `b,b+1`, retaining the
entire input diagram between the two insertion operations. -/
def inflateCups (d : Diagram n) (a b : Fin (n + 1)) : Diagram (n + 2) :=
  (d.insertCup (upperCupGap a)).insertCup (lowerCupGap b)

/-- Every old connection is preserved by the two cup insertions. -/
@[simp] theorem inflateCups_mate_boundary (d : Diagram n) (a b : Fin (n + 1))
    (i : Fin (2 * n)) :
    (d.inflateCups a b).mate (inflationBoundary a b i) = inflationBoundary a b (d.mate i) := by
  exact (insertCup_mate_skip _ _ _).trans (congrArg (cupSkip (lowerCupGap b))
    (insertCup_mate_skip d (upperCupGap a) i))

/-- The new upper cup has the specified physical endpoints. -/
theorem inflateCups_upper_cup (d : Diagram n) (a b : Fin (n + 1)) :
    (d.inflateCups a b).Paired (.inl (columnLeft a)) (.inl (columnRight a)) := by
  change (d.inflateCups a b).mate (upper (columnLeft a)) = upper (columnRight a)
  rw [← cupSkip_upperCupGap_left a b, ← cupSkip_upperCupGap_right a b]
  exact (insertCup_mate_skip _ _ _).trans (congrArg (cupSkip (lowerCupGap b))
    (insertCup_mate_left d (upperCupGap a)))

/-- The new lower cup has independently specified physical endpoints. -/
theorem inflateCups_lower_cup (d : Diagram n) (a b : Fin (n + 1)) :
    (d.inflateCups a b).Paired (.inr (columnLeft b)) (.inr (columnRight b)) := by
  change (d.inflateCups a b).mate (lower (columnLeft b)) = lower (columnRight b)
  rw [← cupRight_lowerCupGap b, ← cupLeft_lowerCupGap b]
  exact insertCup_mate_right _ _

/-- Through connections of the smaller diagram extend to through connections
with both physical columns shifted past their respective cups. -/
theorem inflateCups_through (d : Diagram n) (a b : Fin (n + 1)) {i j : Fin n}
    (h : d.Paired (.inl i) (.inr j)) :
    (d.inflateCups a b).Paired (.inl (columnSkip a i)) (.inr (columnSkip b j)) := by
  change d.mate (upper i) = lower j at h
  change (d.inflateCups a b).mate (upper (columnSkip a i)) = lower (columnSkip b j)
  rw [← inflationBoundary_upper a b, inflateCups_mate_boundary, h, inflationBoundary_lower]

/-- An old upper endpoint remains through exactly when it was through before
inserting the two cups. -/
theorem mem_upperThrough_inflateCups (d : Diagram n) (a b : Fin (n + 1)) (i : Fin n) :
    columnSkip a i ∈ (d.inflateCups a b).upperThrough ↔ i ∈ d.upperThrough := by
  simp only [upperThrough, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← inflationBoundary_upper a b, inflateCups_mate_boundary]
  obtain ⟨u, hu⟩ := boundary_surjective (d.mate (upper i))
  rw [← hu]
  cases u with
  | inl j =>
    change n + 2 ≤ (inflationBoundary a b (upper j)).val ↔ n ≤ (upper j).val
    rw [inflationBoundary_upper]
    have hi := (columnSkip a j).isLt
    have hj := j.isLt
    simp only [upper_val]
    omega
  | inr j =>
    change n + 2 ≤ (inflationBoundary a b (lower j)).val ↔ n ≤ (lower j).val
    rw [inflationBoundary_lower]
    exact iff_of_true (lower_ge _) (lower_ge _)

/-- Outer cup insertion preserves the exact number of through strings. -/
@[simp] theorem rank_inflateCups (d : Diagram n) (a b : Fin (n + 1)) :
    (d.inflateCups a b).rank = d.rank := by
  symm
  apply Finset.card_bij (fun i _ => columnSkip a i)
  · intro i hi
    exact (mem_upperThrough_inflateCups d a b i).2 hi
  · intro i _ j _ hij
    exact columnSkip_injective a hij
  · intro j hj
    rcases column_cases a j with rfl | rfl | ⟨i, rfl⟩
    · have hp := d.inflateCups_upper_cup a b
      change (d.inflateCups a b).mate (upper (columnLeft a)) = upper (columnRight a) at hp
      have hh := (Finset.mem_filter.mp hj).2
      rw [hp] at hh
      exact False.elim (not_le_of_gt (columnRight a).isLt hh)
    · have hp := (d.inflateCups a b).paired_symm (d.inflateCups_upper_cup a b)
      change (d.inflateCups a b).mate (upper (columnRight a)) = upper (columnLeft a) at hp
      have hh := (Finset.mem_filter.mp hj).2
      rw [hp] at hh
      exact False.elim (not_le_of_gt (columnLeft a).isLt hh)
    · exact ⟨i, (mem_upperThrough_inflateCups d a b i).1 hj, rfl⟩

/-- Inserting the same specified outer cups is injective on the middle diagram. -/
theorem inflateCups_injective (a b : Fin (n + 1)) :
    Function.Injective (fun d : Diagram n => d.inflateCups a b) := by
  intro d e h
  exact insertCup_injective (upperCupGap a) (insertCup_injective (lowerCupGap b) h)

/-- Extend a row-labelled endpoint past the chosen upper or lower cup. -/
def inflationEndpoint (a b : Fin (n + 1)) : Endpoint n → Endpoint (n + 2) :=
  Sum.map (columnSkip a) (columnSkip b)

/-- Row labels and cyclic boundary insertion describe the same old endpoints. -/
@[simp] theorem boundary_inflationEndpoint (a b : Fin (n + 1)) (u : Endpoint n) :
    boundary (inflationEndpoint a b u) = inflationBoundary a b (boundary u) := by
  cases u with
  | inl i => exact (inflationBoundary_upper a b i).symm
  | inr i => exact (inflationBoundary_lower a b i).symm

/-- Two surviving endpoints are paired after insertion exactly when they
were paired before insertion. -/
theorem inflateCups_paired_iff (d : Diagram n) (a b : Fin (n + 1)) (u v : Endpoint n) :
    (d.inflateCups a b).Paired (inflationEndpoint a b u) (inflationEndpoint a b v) ↔
      d.Paired u v := by
  unfold Paired
  rw [boundary_inflationEndpoint, boundary_inflationEndpoint, inflateCups_mate_boundary]
  constructor
  · intro h
    exact cupSkip_injective (upperCupGap a) (cupSkip_injective (lowerCupGap b) h)
  · exact congrArg (inflationBoundary a b)

/-- The concrete one-cup diagram with independently chosen upper and lower
cup positions, all remaining strings passing through in order. -/
def oneCup (a b : Fin (n + 1)) : Diagram (n + 2) := (identity n).inflateCups a b

/-- A one-cup diagram on `n+2` strands has exactly `n` through strings. -/
@[simp] theorem rank_oneCup (a b : Fin (n + 1)) : (oneCup a b).rank = n := by
  rw [oneCup, rank_inflateCups, rank_identity]

/-- Every surviving column is carried to the corresponding surviving column
of a one-cup diagram. -/
theorem oneCup_through (a b : Fin (n + 1)) (i : Fin n) :
    (oneCup a b).Paired (.inl (columnSkip a i)) (.inr (columnSkip b i)) :=
  inflateCups_through (identity n) a b (identity_upper i)

end MonoidProduct.Jones.Diagram
