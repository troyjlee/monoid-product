/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.Flip
import MonoidProduct.Jones.HookGeneration

/-!
# Every admissible rank below `rank x` is reached in the left ideal of `x`

`square-root-products-and-optimization.tex`, proof of `jt:action`: "It remains to show
nonemptiness whenever `q = rank(x) ≥ p`."  The manuscript builds the representative from the
upper cup pattern of `x`.  Here it is obtained from hook generation and reflection instead.

* `rank_flip`: reflection keeps the rank.  `rank_flip_mul_self`: `rank (flip d * d) = rank d`;
  the reflected copy closes the upper cups of `d` into loops and continues its through strings.
* `rank_le_hookLetter_mul`: a hook on the left lowers the rank by at most two (the through
  strings away from its two cup columns survive).
* `exists_rank_mul_eq`: for `p ≤ rank x` with `p ≡ n (mod 2)`, some `g` has `rank (g * x) = p`.
  Write a diagram of minimum rank as a hook word and multiply its letters onto `x` one at a time:
  the rank falls by `0` or `2` at each step, from `rank x` to the minimum.
* **`exists_rank_mul_rank_eq`**: for such `p` some `d` of rank `p` has `rank (d * x) = p`
  (`d = flip (g x) * g`).
-/

namespace MonoidProduct.Jones.Diagram

variable {n : ℕ}

/-- Reflection keeps the rank. -/
theorem rank_flip (d : Diagram n) : d.flip.rank = d.rank := by
  rw [← d.lowerThrough_card_eq_rank]
  unfold rank
  congr 1
  ext i
  simp only [upperThrough, lowerThrough, Finset.mem_filter, Finset.mem_univ, true_and]
  change n ≤ 2 * n - 1 - (d.mate (lower i)).val ↔ _
  have := (d.mate (lower i)).isLt
  omega

/-- The reflection of `d` stacked above `d` has the rank of `d`. -/
theorem rank_flip_mul_self (d : Diagram n) : (d.flip * d).rank = d.rank := by
  refine le_antisymm (rank_mul_le_right _ _) ?_
  rw [← d.lowerThrough_card_eq_rank]
  apply Finset.card_le_card
  intro j hj
  have hlt := (Finset.mem_filter.mp hj).2
  let i : Fin n := ⟨(d.mate (lower j)).val, hlt⟩
  have hpair : d.Paired (.inl i) (.inr j) := by
    change d.mate (upper i) = lower j
    have hi : upper i = d.mate (lower j) := Fin.ext rfl
    rw [hi, d.involutive]
  have hf : d.flip.Paired (.inl j) (.inr i) := (flip_paired_iff d _ _).2 (d.paired_symm hpair)
  have hc := (stack_connected_iff d.flip d (.inl j) (.inr j)).2 (stacked_through _ _ hf hpair)
  exact mem_upperThrough_of_paired _ (hc.resolve_left (by intro h; cases h))

/-- A hook (or the identity) on the left lowers the rank by at most two. -/
theorem rank_le_hookLetter_mul (o : Option (Fin (n - 1))) (x : Diagram n) :
    x.rank ≤ (hookLetter n o * x).rank + 2 := by
  cases o with
  | none =>
    change x.rank ≤ (1 * x).rank + 2
    rw [one_mul]
    omega
  | some a =>
    have ha : a.val + 2 * 1 ≤ n := by have := a.isLt; omega
    let c₀ : Fin n := ⟨a.val, by omega⟩
    let c₁ : Fin n := ⟨a.val + 1, by omega⟩
    have hsub : x.upperThrough \ {c₀, c₁} ⊆ (hookLetter n (some a) * x).upperThrough := by
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hi
      obtain ⟨hi, hne⟩ := hi
      have hp : x.Paired (.inl i) (.inr (x.throughTarget i hi)) :=
        x.mate_upper_throughTarget i hi
      have hh : (hookLetter n (some a)).Paired (.inl i) (.inr i) := by
        refine (cupBlock_through_iff ha i i).2 ⟨rfl, ?_⟩
        rintro ⟨h₁, h₂⟩
        apply hne
        by_cases h₃ : i.val = a.val
        · exact Or.inl (Fin.ext h₃)
        · exact Or.inr (Fin.ext (by simp only [c₁]; omega))
      have hc := (stack_connected_iff _ x (.inl i) (.inr _)).2 (stacked_through _ _ hh hp)
      exact mem_upperThrough_of_paired _ (hc.resolve_left (by intro h; cases h))
    have h₁ := Finset.card_le_card hsub
    have h₂ := Finset.card_le_card_sdiff_add_card (s := x.upperThrough) (t := {c₀, c₁})
    have h₃ : ({c₀, c₁} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    unfold rank
    omega

/-- Every rank `p ≤ rank x` of the parity of `n` is the rank of some `g * x`. -/
theorem exists_rank_mul_eq {x : Diagram n} {p : ℕ} (hp : p ≤ x.rank) (hpar : p % 2 = n % 2) :
    ∃ g : Diagram n, (g * x).rank = p := by
  obtain ⟨d₀, hd₀⟩ := exists_rank (n := n) (r := n % 2) (Nat.mod_le n 2) (Nat.mod_mod n 2)
  obtain ⟨l, hl⟩ := exists_hookList d₀
  have key : ∀ l : List (Option (Fin (n - 1))), ((l.map (hookLetter n)).prod * x).rank ≤ p →
      ∃ g : Diagram n, (g * x).rank = p := by
    intro l
    induction l with
    | nil =>
      intro h
      rw [List.map_nil, List.prod_nil, one_mul] at h
      exact ⟨1, by rw [one_mul]; omega⟩
    | cons o l ih =>
      intro h
      rw [List.map_cons, List.prod_cons, mul_assoc] at h
      by_cases hz : ((l.map (hookLetter n)).prod * x).rank ≤ p
      · exact ih hz
      · refine ⟨hookLetter n o * (l.map (hookLetter n)).prod, ?_⟩
        rw [mul_assoc]
        have h₂ := rank_le_hookLetter_mul o ((l.map (hookLetter n)).prod * x)
        have h₃ := rank_mod_two (hookLetter n o * ((l.map (hookLetter n)).prod * x))
        have h₄ := rank_mod_two ((l.map (hookLetter n)).prod * x)
        omega
  refine key l ?_
  rw [hl]
  have := rank_mul_le_left d₀ x
  have := Nat.mod_le p 2
  omega

/-- **A rank-`p` diagram keeping its rank on `x`**, for every `p ≤ rank x` of the parity
of `n`. -/
theorem exists_rank_mul_rank_eq {x : Diagram n} {p : ℕ} (hp : p ≤ x.rank)
    (hpar : p % 2 = n % 2) : ∃ d : Diagram n, d.rank = p ∧ (d * x).rank = p := by
  obtain ⟨g, hg⟩ := exists_rank_mul_eq hp hpar
  have hd : ((g * x).flip * g * x).rank = p := by
    rw [mul_assoc, rank_flip_mul_self, hg]
  refine ⟨(g * x).flip * g, le_antisymm ?_ ?_, hd⟩
  · calc ((g * x).flip * g).rank ≤ (g * x).flip.rank := rank_mul_le_left _ _
      _ = p := by rw [rank_flip, hg]
  · calc p = ((g * x).flip * g * x).rank := hd.symm
      _ ≤ ((g * x).flip * g).rank := rank_mul_le_left _ _

end MonoidProduct.Jones.Diagram
