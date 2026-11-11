/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.CupBlocks
import MonoidProduct.Jones.RankIdeals

/-! # The canonical zero of nonempty rank quotients

The explicit minimum-rank cup block determines an absorbing quotient class.
A zero is installed exactly when the threshold reaches the minimum possible
rank, avoiding an incorrect zero instance for empty ideals in odd width.
-/

namespace MonoidProduct.Jones.Diagram

/-- A fixed concrete diagram of minimum rank: nested cups followed by at most
one vertical strand. -/
def minimalRankDiagram (n : ℕ) : Diagram n := cupBlock n 0 (n / 2) (by omega)

/-- The canonical minimum-rank diagram realizes the width parity. -/
@[simp] theorem rank_minimalRankDiagram (n : ℕ) : (minimalRankDiagram n).rank = n % 2 := by
  rw [minimalRankDiagram, rank_cupBlock]
  omega

/-- A concrete rank ideal is nonempty exactly when its threshold reaches the
minimum rank permitted by parity. -/
theorem rankIdeal_nonempty_iff (n p : ℕ) :
    (∃ d : Diagram n, d ∈ rankIdeal p) ↔ n % 2 ≤ p := by
  constructor
  · rintro ⟨d, hd⟩
    exact d.mod_two_le_rank.trans hd
  · intro hp
    exact ⟨minimalRankDiagram n, by simpa only [mem_rankIdeal, rank_minimalRankDiagram]⟩

/-- The minimum-rank diagram belongs to every nonempty rank ideal. -/
theorem minimalRankDiagram_mem {n p : ℕ} (hp : n % 2 ≤ p) :
    minimalRankDiagram n ∈ rankIdeal p := by
  simpa only [mem_rankIdeal, rank_minimalRankDiagram] using hp

/-- A nonempty rank quotient has its canonical absorbing class as zero.
The inherited multiplication and identity are the existing quotient monoid. -/
noncomputable instance instRankQuotientMonoidWithZero
    {n p : ℕ} [Fact (n % 2 ≤ p)] : MonoidWithZero (RankQuotient n p) where
  toMonoid := inferInstance
  zero := rankProjection p (minimalRankDiagram n)
  zero_mul q := (rankProjection_absorbing (minimalRankDiagram_mem Fact.out) q).2
  mul_zero q := (rankProjection_absorbing (minimalRankDiagram_mem Fact.out) q).1

/-- Zero is the class of the explicitly defined minimum-rank diagram. -/
theorem rankQuotient_zero_def {n p : ℕ} [Fact (n % 2 ≤ p)] :
    (0 : RankQuotient n p) = rankProjection p (minimalRankDiagram n) := rfl

/-- Projecting an actual diagram gives zero precisely at the rank threshold. -/
@[simp] theorem rankProjection_eq_zero_iff {n p : ℕ} [Fact (n % 2 ≤ p)] (d : Diagram n) :
    rankProjection p d = 0 ↔ d.rank ≤ p := by
  rw [rankQuotient_zero_def, rankProjection_eq_iff]
  have hm : (minimalRankDiagram n).rank ≤ p := minimalRankDiagram_mem Fact.out
  constructor
  · rintro (rfl | ⟨hd, _⟩)
    · exact hm
    · exact hd
  · intro hd
    exact Or.inr ⟨hd, hm⟩

/-- Proper nonempty rank quotients are nontrivial monoids with zero. -/
instance instRankQuotientNontrivial
    {n p : ℕ} [Fact (n % 2 ≤ p)] [Fact (p < n)] : Nontrivial (RankQuotient n p) :=
  rankQuotient_nontrivial Fact.out ((rankIdeal_nonempty_iff n p).2 Fact.out)

/-- A projected word is zero exactly when its actual stacked product has rank
at most the threshold. -/
theorem rankProjection_prod_eq_zero_iff {n p : ℕ} [Fact (n % 2 ≤ p)]
    (xs : List (Diagram n)) :
    (xs.map (rankProjection p)).prod = 0 ↔ xs.prod.rank ≤ p := by
  rw [← map_list_prod, rankProjection_eq_zero_iff]

end MonoidProduct.Jones.Diagram
