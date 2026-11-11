/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.Rank
import Mathlib.Algebra.Group.Ideal
import Mathlib.GroupTheory.Congruence.Hom

/-!
# Concrete rank ideals and their collapse congruences

The diagrams of rank at most `p` form a two-sided ideal, proved from actual
stacking rank monotonicity. Mathlib's `SemigroupIdeal` records left absorption;
right absorption is proved separately. The associated congruence identifies
exactly the ideal elements and leaves every outside diagram distinct.

The quotient is constructed for every threshold, including an empty ideal.
An absorbing class is proved whenever an actual ideal member is supplied.
No unsupported nonemptiness or properness assumption is built into the model.
-/

namespace MonoidProduct.Jones.Diagram

variable {n : ℕ}

/-- The rank-at-most-`p` ideal, with its proved left absorption law. -/
def rankIdeal (p : ℕ) : SemigroupIdeal (Diagram n) where
  carrier := {d | d.rank ≤ p}
  smul_mem' a d hd := (rank_mul_le_right a d).trans hd

/-- Ideal membership is exactly the concrete through-string rank threshold. -/
@[simp] theorem mem_rankIdeal (p : ℕ) (d : Diagram n) : d ∈ rankIdeal p ↔ d.rank ≤ p := Iff.rfl

instance (p : ℕ) (d : Diagram n) : Decidable (d ∈ rankIdeal p) :=
  inferInstanceAs (Decidable (d.rank ≤ p))

/-- Right absorption makes the rank ideal two-sided. -/
theorem rankIdeal_mul_mem_right (p : ℕ) {d : Diagram n} (hd : d ∈ rankIdeal p)
    (a : Diagram n) : d * a ∈ rankIdeal p := (rank_mul_le_left d a).trans hd

/-- Left absorption is the other half of the concrete two-sided ideal law. -/
theorem rankIdeal_mul_mem_left (p : ℕ) {d : Diagram n} (hd : d ∈ rankIdeal p)
    (a : Diagram n) : a * d ∈ rankIdeal p := (rank_mul_le_right a d).trans hd

/-- A product lies in the ideal if either factor already lies in it. -/
theorem rankIdeal_mul_mem_of_or (p : ℕ) {a b : Diagram n}
    (h : a ∈ rankIdeal p ∨ b ∈ rankIdeal p) : a * b ∈ rankIdeal p := by
  rcases h with h | h
  · exact rankIdeal_mul_mem_right p h b
  · exact rankIdeal_mul_mem_left p h a

/-- Arbitrary physical contexts preserve membership in a rank ideal. -/
theorem rankIdeal_sandwich_mem (p : ℕ) {d : Diagram n} (hd : d ∈ rankIdeal p)
    (a b : Diagram n) : a * d * b ∈ rankIdeal p := (rank_sandwich_le a d b).trans hd

/-- Rank thresholds give an increasing chain of concrete ideals. -/
theorem rankIdeal_mono {p q : ℕ} (hpq : p ≤ q) :
    (rankIdeal p : SemigroupIdeal (Diagram n)) ≤ rankIdeal q :=
  fun _ h => h.trans hpq

/-- The ideal is the entire monoid exactly when its threshold reaches the width. -/
theorem rankIdeal_eq_top_iff (p : ℕ) :
    (rankIdeal p : SemigroupIdeal (Diagram n)) = ⊤ ↔ n ≤ p := by
  constructor
  · intro h
    have hm : (1 : Diagram n) ∈ rankIdeal p := by rw [h]; trivial
    simpa only [mem_rankIdeal, rank_one] using hm
  · intro h
    apply le_antisymm le_top
    intro d _
    exact d.rank_le.trans h

/-- A threshold strictly below the width gives a proper rank ideal. -/
theorem rankIdeal_proper_iff (p : ℕ) :
    (rankIdeal p : SemigroupIdeal (Diagram n)) ≠ ⊤ ↔ p < n := by
  rw [ne_eq, rankIdeal_eq_top_iff, not_le]

/-- A proper rank ideal does not contain the vertical identity. -/
theorem one_not_mem_rankIdeal {p : ℕ} (hp : p < n) : (1 : Diagram n) ∉ rankIdeal p := by
  simpa only [mem_rankIdeal, rank_one, not_le] using hp

/-- Any letter in the rank ideal forces the whole word product into that ideal. -/
theorem rankIdeal_prod_mem_of_mem (p : ℕ) {xs : List (Diagram n)} {d : Diagram n}
    (hx : d ∈ xs) (hd : d ∈ rankIdeal p) : xs.prod ∈ rankIdeal p :=
  (rank_prod_le_of_mem hx).trans hd

/-- The actual rank-ideal collapse congruence: all low-rank diagrams are
identified with one another, and no other distinct diagrams are identified. -/
def rankCongruence (p : ℕ) : Con (Diagram n) where
  r d e := d = e ∨ d.rank ≤ p ∧ e.rank ≤ p
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · intro d e h
      rcases h with h | ⟨hd, he⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨he, hd⟩
    · intro d e f hde hef
      rcases hde with rfl | ⟨hd, he⟩
      · exact hef
      rcases hef with rfl | ⟨he', hf⟩
      · exact Or.inr ⟨hd, he⟩
      · exact Or.inr ⟨hd, hf⟩
  mul' := by
    intro a b c d hab hcd
    rcases hab with rfl | ⟨ha, hb⟩ <;> rcases hcd with rfl | ⟨hc, hd⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨(rank_mul_le_right a c).trans hc, (rank_mul_le_right a d).trans hd⟩
    · exact Or.inr ⟨(rank_mul_le_left a c).trans ha, (rank_mul_le_left b c).trans hb⟩
    · exact Or.inr ⟨(rank_mul_le_left a c).trans ha, (rank_mul_le_left b d).trans hb⟩

/-- Rank-collapse congruences increase with the rank threshold. -/
theorem rankCongruence_mono {p q : ℕ} (hpq : p ≤ q) :
    (rankCongruence p : Con (Diagram n)) ≤ rankCongruence q := by
  intro d e h
  rcases h with h | ⟨hd, he⟩
  · exact Or.inl h
  · exact Or.inr ⟨hd.trans hpq, he.trans hpq⟩

/-- The concrete quotient monoid obtained by collapsing the rank ideal. -/
abbrev RankQuotient (n p : ℕ) := (rankCongruence (n := n) p).Quotient

/-- The actual surjective monoid map into the rank-collapse quotient. -/
noncomputable def rankProjection (p : ℕ) : Diagram n →* RankQuotient n p := (rankCongruence p).mk'

/-- Every quotient element is represented by a concrete planar diagram. -/
theorem rankProjection_surjective (p : ℕ) : Function.Surjective (rankProjection (n := n) p) :=
  (rankCongruence p).mk'_surjective

/-- The concrete quotient is finite at fixed width. -/
instance (p : ℕ) : Finite (RankQuotient n p) :=
  Finite.of_surjective (rankProjection p) (rankProjection_surjective p)

/-- Quotient equality has the exact intended rank-ideal semantics. -/
theorem rankProjection_eq_iff (p : ℕ) (d e : Diagram n) :
    rankProjection p d = rankProjection p e ↔ d = e ∨ d.rank ≤ p ∧ e.rank ≤ p :=
  (rankCongruence p).eq

/-- Every outside-ideal diagram is retained distinctly in the quotient. -/
theorem rankProjection_eq_iff_of_rank_gt {p : ℕ} {d e : Diagram n} (hd : p < d.rank) :
    rankProjection p d = rankProjection p e ↔ d = e := by
  rw [rankProjection_eq_iff]
  exact or_iff_left (fun h => (not_le_of_gt hd) h.1)

/-- Any two actual ideal members have the same quotient class. -/
theorem rankProjection_eq_of_mem {p : ℕ} {d e : Diagram n}
    (hd : d ∈ rankIdeal p) (he : e ∈ rankIdeal p) : rankProjection p d = rankProjection p e :=
  (rankProjection_eq_iff p d e).2 (Or.inr ⟨hd, he⟩)

/-- The class of any actual ideal member absorbs multiplication on both sides. -/
theorem rankProjection_absorbing {p : ℕ} {d : Diagram n} (hd : d ∈ rankIdeal p)
    (q : RankQuotient n p) :
    q * rankProjection p d = rankProjection p d ∧
      rankProjection p d * q = rankProjection p d := by
  obtain ⟨a, rfl⟩ := rankProjection_surjective p q
  constructor
  · rw [← map_mul]
    exact rankProjection_eq_of_mem (rankIdeal_mul_mem_left p hd a) hd
  · rw [← map_mul]
    exact rankProjection_eq_of_mem (rankIdeal_mul_mem_right p hd a) hd

/-- In a proper rank quotient the absorbing ideal class is distinct from one. -/
theorem rankProjection_ne_one_of_mem {p : ℕ} (hp : p < n) {d : Diagram n}
    (hd : d ∈ rankIdeal p) : rankProjection p d ≠ 1 := by
  intro h
  have heq : rankProjection p d = rankProjection p 1 := by simpa only [map_one] using h
  rcases (rankProjection_eq_iff p d 1).1 heq with rfl | ⟨_, h1⟩
  · exact one_not_mem_rankIdeal hp hd
  · rw [rank_one] at h1
    exact (not_le_of_gt hp) h1

/-- A proper rank ideal with an actual member gives a nontrivial quotient.
Nonemptiness is explicit because some rank thresholds can have empty ideals. -/
theorem rankQuotient_nontrivial {p : ℕ} (hp : p < n)
    (hmem : ∃ d : Diagram n, d ∈ rankIdeal p) : Nontrivial (RankQuotient n p) := by
  obtain ⟨d, hd⟩ := hmem
  exact ⟨⟨rankProjection p d, 1, rankProjection_ne_one_of_mem hp hd⟩⟩

end MonoidProduct.Jones.Diagram
