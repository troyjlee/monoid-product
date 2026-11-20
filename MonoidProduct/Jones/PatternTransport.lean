/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.LinkPatterns
import MonoidProduct.Jones.Labelled.Stack

/-!
# The lower pattern of a product depends only on the lower pattern of the left factor

`square-root-products-and-optimization.tex`, Section `jt:actions-section`: "The middle
connectivity depends only on the original lower pattern and `x`, so the choice of upper pattern
does not matter."  This is what makes the partial-constant action `jt:action` well defined.

* `Labelled.Path.transport` (generic): a path of a graph `(s, t)` transfers to the graph
  `(s', t)` when, at every vertex where a string may start, the two string maps agree or both end
  at an external vertex of a prescribed kind `Q`.  The transferred path ends at the same vertex,
  or both ends are of kind `Q`.
* `Diagram.lowerPattern_mul_congr`: if `d` and `e` have the same lower pattern, then so have
  `d * y` and `e * y`, for every `y`.  The walk from a lower endpoint of the stack uses the strings
  of `y`, the lower cups of the upper factor, and at most one through string of the upper factor,
  which ends the walk at the top in both stacks.
* `Diagram.rank_eq_of_lowerPattern`: the lower pattern determines the rank; hence
  `rank_mul_congr`.
-/

namespace MonoidProduct.Jones

namespace Labelled

/-- **Transport of a path** to a second string map that agrees with the first at every vertex
where a string may start, except on final strings that end, in both graphs, at external vertices
of kind `Q`. -/
theorem Path.transport {α S : Type*} [Monoid S] {s s' t : α → α} {ℓ : α → S} {P Q : α → Prop}
    (hP : ∀ b, t b ≠ b → P (t b))
    (hs : ∀ v, P v → s v = s' v ∨ (t (s v) = s v ∧ t (s' v) = s' v ∧ Q (s v) ∧ Q (s' v)))
    {a c : α} {w : S} (ha : P a) (h : Path s t ℓ a w c) :
    ∃ (c' : α) (w' : S), Path s' t ℓ a w' c' ∧ (c' = c ∨ (Q c ∧ Q c')) := by
  induction h with
  | one a =>
    rcases hs a ha with h | ⟨-, -, hQ, hQ'⟩
    · exact ⟨s' a, ℓ a, .one a, Or.inl h.symm⟩
    · exact ⟨s' a, ℓ a, .one a, Or.inr ⟨hQ, hQ'⟩⟩
  | cons a hne _ ih =>
    rcases hs a ha with h | ⟨hfix, -⟩
    · obtain ⟨c', w', hp, hc⟩ := ih (hP _ hne)
      rw [h] at hne hp
      exact ⟨c', ℓ a * w', .cons a hne hp, hc⟩
    · exact absurd hfix hne

end Labelled

namespace Diagram

variable {n : ℕ}

/-- The lower pattern reads the lower partner off the row-labelled mate: `none` when the mate is
an upper endpoint. -/
private theorem lowerPattern_eq_getRight (d : Diagram n) (j : Fin n) :
    d.lowerPattern j = (d.rowMate (.inr j)).getRight? := by
  rcases hr : d.rowMate (.inr j) with i | k
  · cases hp : d.lowerPattern j with
    | none => rfl
    | some k =>
      have hk := (d.rowMate_eq_iff_paired (.inr j) (.inr k)).2
        ((lowerPattern_eq_some_iff d j k).1 hp)
      rw [hr] at hk
      cases hk
  · exact (lowerPattern_eq_some_iff d j k).2 ((d.rowMate_eq_iff_paired _ _).1 hr)

/-- An outer vertex of the stack in the top copy comes from an upper endpoint. -/
private theorem exists_inl_of_outer {u : Endpoint n} {i : Fin n}
    (h : Labelled.outer u = .inl (.inl i)) : ∃ a, u = .inl a := by
  rcases u with a | a
  · exact ⟨a, rfl⟩
  · cases h

/-- **For each fixed right factor `y`, the lower pattern of `d * y` depends on `d` only through
the lower pattern of `d`.** -/
theorem lowerPattern_mul_congr {d e : Diagram n} (h : d.lowerPattern = e.lowerPattern)
    (y : Diagram n) : (d * y).lowerPattern = (e * y).lowerPattern := by
  funext j
  rw [lowerPattern_eq_getRight, lowerPattern_eq_getRight, Labelled.rowMate_mul,
    Labelled.rowMate_mul]
  have hlow : ∀ k, (d.rowMate (.inr k)).getRight? = (e.rowMate (.inr k)).getRight? := by
    intro k
    rw [← lowerPattern_eq_getRight, ← lowerPattern_eq_getRight, h]
  have hP : ∀ b : Labelled.Doubled n, Labelled.glue b ≠ b →
      ∀ i, Labelled.glue b ≠ .inl (.inl i) := by
    rintro ((i | i) | (i | i)) hb k hk <;> first | exact hb rfl | cases hk
  have hs : ∀ v : Labelled.Doubled n, (∀ i, v ≠ .inl (.inl i)) →
      Labelled.strings d y v = Labelled.strings e y v ∨
        (Labelled.glue (Labelled.strings d y v) = Labelled.strings d y v ∧
          Labelled.glue (Labelled.strings e y v) = Labelled.strings e y v ∧
          (∃ i, Labelled.strings d y v = .inl (.inl i)) ∧
          (∃ i, Labelled.strings e y v = .inl (.inl i))) := by
    rintro ((i | k) | u) hv
    · exact absurd rfl (hv i)
    · have hk := hlow k
      simp only [Labelled.strings]
      rcases hd : d.rowMate (.inr k) with i | k' <;> rcases he : e.rowMate (.inr k) with i' | k''
        <;> rw [hd, he] at hk <;> cases hk
      · exact Or.inr ⟨rfl, rfl, ⟨i, rfl⟩, ⟨i', rfl⟩⟩
      · exact Or.inl rfl
    · exact Or.inl rfl
  obtain ⟨w, hw⟩ := Labelled.exists_walk_outer d y (fun _ => ()) (.inr j)
  obtain ⟨c', w', hp, hc⟩ := Labelled.Path.transport (P := fun v => ∀ i, v ≠ .inl (.inl i))
    (Q := fun v => ∃ i, v = .inl (.inl i)) hP hs (fun i hi => by cases hi) hw.1
  have hfix : Labelled.glue c' = c' := by
    rcases hc with rfl | ⟨-, i, rfl⟩
    · exact hw.2
    · rfl
  have he := Labelled.walk_outer_target e y _ ⟨hp, hfix⟩
  rcases hc with hc | ⟨⟨i, hi⟩, ⟨i', rfl⟩⟩
  · rw [Labelled.outer_injective (he.symm.trans hc)]
  · obtain ⟨a, ha⟩ := exists_inl_of_outer hi
    obtain ⟨b, hb⟩ := exists_inl_of_outer he.symm
    rw [ha, hb]
    rfl

/-- The lower pattern determines the rank. -/
theorem rank_eq_of_lowerPattern {d e : Diagram n} (h : d.lowerPattern = e.lowerPattern) :
    d.rank = e.rank := by
  rw [← lowerThrough_card_eq_rank, ← lowerThrough_card_eq_rank]
  congr 1
  ext j
  rw [← lowerPattern_eq_none_iff, ← lowerPattern_eq_none_iff, h]

/-- The rank of a product depends only on the lower pattern of the left factor. -/
theorem rank_mul_congr {d e : Diagram n} (h : d.lowerPattern = e.lowerPattern) (y : Diagram n) :
    (d * y).rank = (e * y).rank :=
  rank_eq_of_lowerPattern (lowerPattern_mul_congr h y)

end Diagram

end MonoidProduct.Jones
