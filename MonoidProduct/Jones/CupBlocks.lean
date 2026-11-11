/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.RankParity

/-! # Explicit cup blocks, hooks, and rank witnesses

A block of `2 * k` consecutive columns is paired into nested cups in each
row; all other columns are vertical through strings. This gives arbitrary
adjacent hooks when `k = 1`, and witnesses for every parity-admissible rank.
-/

namespace MonoidProduct.Jones.Diagram

private def blockMate (n a k x : ℕ) : ℕ :=
  if a ≤ x ∧ x < a + 2 * k then 2 * a + 2 * k - 1 - x
  else if 2 * n - (a + 2 * k) ≤ x ∧ x < 2 * n - a then
    (2 * n - (a + 2 * k)) + (2 * n - a) - 1 - x
  else 2 * n - 1 - x

private theorem blockMate_lt {n a k x : ℕ} (h : a + 2 * k ≤ n) (hx : x < 2 * n) :
    blockMate n a k x < 2 * n := by
  unfold blockMate
  split_ifs <;> omega

private theorem blockMate_involutive {n a k : ℕ} (h : a + 2 * k ≤ n)
    {x : ℕ} (hx : x < 2 * n) : blockMate n a k (blockMate n a k x) = x := by
  unfold blockMate
  split_ifs <;> omega

private theorem blockMate_no_fixed {n a k x : ℕ} (h : a + 2 * k ≤ n)
    (hx : x < 2 * n) : blockMate n a k x ≠ x := by
  unfold blockMate
  split_ifs <;> omega

private theorem blockMate_noncrossing {n a k x y : ℕ} (h : a + 2 * k ≤ n)
    (hx : x < 2 * n) (hy : y < 2 * n) (hxy : x < y) (hyx : y < blockMate n a k x) :
    x < blockMate n a k y ∧ blockMate n a k y < blockMate n a k x := by
  unfold blockMate at *
  split_ifs at * <;> omega

/-- Nested upper and lower cups in a consecutive block, with vertical strings
in every column outside the block. The block has `2 * k` endpoints per row. -/
def cupBlock (n a k : ℕ) (h : a + 2 * k ≤ n) : Diagram n where
  mate x := ⟨blockMate n a k x.val, blockMate_lt h x.isLt⟩
  involutive x := Fin.ext (blockMate_involutive h x.isLt)
  no_fixed x hx := blockMate_no_fixed h x.isLt (congrArg Fin.val hx)
  noncrossing x y hxy hyx := blockMate_noncrossing h x.isLt y.isLt hxy hyx

/-- Exactly the columns in the chosen block are upper cup endpoints. -/
theorem mem_upperCupEndpoints_cupBlock {n a k : ℕ} (h : a + 2 * k ≤ n) (i : Fin n) :
    i ∈ (cupBlock n a k h).upperCupEndpoints ↔ a ≤ i.val ∧ i.val < a + 2 * k := by
  simp only [upperCupEndpoints, Finset.mem_filter, Finset.mem_univ, true_and]
  change blockMate n a k i.val < n ↔ _
  have hi := i.isLt
  unfold blockMate
  split_ifs <;> omega

/-- The block contributes exactly two cup endpoints for each nested cup. -/
theorem upperCupEndpoints_card_cupBlock {n a k : ℕ} (h : a + 2 * k ≤ n) :
    (cupBlock n a k h).upperCupEndpoints.card = 2 * k := by
  symm
  have hc : (Finset.univ : Finset (Fin (2 * k))).card = 2 * k := by simp
  rw [← hc]
  apply Finset.card_bij (fun i _ => (⟨a + i.val, by omega⟩ : Fin n))
  · intro i _
    rw [mem_upperCupEndpoints_cupBlock]
    have hi := i.isLt
    dsimp only
    omega
  · intro i _ j _ hij
    apply Fin.ext
    have he := congrArg Fin.val hij
    dsimp only at he
    omega
  · intro j hj
    rw [mem_upperCupEndpoints_cupBlock] at hj
    refine ⟨⟨j.val - a, by omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    dsimp only
    omega

/-- A block of `k` cups in each row has rank exactly `n - 2 * k`. -/
@[simp] theorem rank_cupBlock {n a k : ℕ} (h : a + 2 * k ≤ n) :
    (cupBlock n a k h).rank = n - 2 * k := by
  have hr := (cupBlock n a k h).rank_add_upperCupEndpoints_card
  rw [upperCupEndpoints_card_cupBlock] at hr
  omega

/-- The standard hook at columns `a,a+1`, using zero-based positions. -/
def hook (n a : ℕ) (h : a + 2 ≤ n) : Diagram n := cupBlock n a 1 h

/-- Every hook loses exactly two through strings. -/
@[simp] theorem rank_hook {n a : ℕ} (h : a + 2 ≤ n) : (hook n a h).rank = n - 2 :=
  rank_cupBlock h

/-- All through strings of a cup block are vertical, and exactly the columns
outside the block survive. -/
theorem cupBlock_through_iff {n a k : ℕ} (h : a + 2 * k ≤ n) (i j : Fin n) :
    (cupBlock n a k h).Paired (.inl i) (.inr j) ↔
      i = j ∧ ¬ (a ≤ i.val ∧ i.val < a + 2 * k) := by
  change (⟨blockMate n a k i.val, _⟩ : Fin (2 * n)) = lower j ↔ _
  rw [Fin.ext_iff]
  simp only [lower_val]
  have hi := i.isLt
  have hj := j.isLt
  unfold blockMate
  split_ifs <;> constructor
  all_goals intro he
  all_goals try { rcases he with ⟨rfl, he⟩; omega }
  all_goals omega

/-- A diagram whose through strings are all vertical is idempotent under
actual stacking. Its upper and lower cups survive, while vertical paths join. -/
theorem mul_self_of_vertical_through {n : ℕ} (d : Diagram n)
    (hv : ∀ i j, d.Paired (.inl i) (.inr j) → i = j) : d * d = d := by
  apply Diagram.ext
  funext x
  obtain ⟨u, rfl⟩ := boundary_surjective x
  obtain ⟨v, hvb⟩ := boundary_surjective (d.mate (boundary u))
  have hp : d.Paired u v := hvb.symm
  have hh (i : Fin n) (h : d.Paired (.inl i) (.inr i)) :
      (d * d).Paired (.inl i) (.inr i) := by
    have hc := (stack_connected_iff d d (.inl i) (.inr i)).2 (stacked_through d d h h)
    exact hc.resolve_left (by intro h; cases h)
  have hprod : (d * d).Paired u v := by
    cases u with
    | inl i =>
      cases v with
      | inl j => exact paired_upper_mul d d hp
      | inr j =>
        obtain rfl := hv i j hp
        exact hh i hp
    | inr i =>
      cases v with
      | inl j =>
        have hs := d.paired_symm hp
        obtain rfl := hv j i hs
        exact (d * d).paired_symm (hh j hs)
      | inr j => exact paired_lower_mul d d hp
  exact hprod.trans hvb

/-- Every concrete cup block is an idempotent diagram. -/
theorem cupBlock_mul_self {n a k : ℕ} (h : a + 2 * k ≤ n) :
    cupBlock n a k h * cupBlock n a k h = cupBlock n a k h :=
  mul_self_of_vertical_through _ (fun i j hp => ((cupBlock_through_iff h i j).1 hp).1)

/-- Standard hooks satisfy the Jones idempotence relation. -/
@[simp] theorem hook_mul_self {n a : ℕ} (h : a + 2 ≤ n) :
    hook n a h * hook n a h = hook n a h := cupBlock_mul_self h

/-- The upper cup of a hook joins precisely its named adjacent columns. -/
theorem hook_upper_cup {n a : ℕ} (h : a + 2 ≤ n) :
    (hook n a h).Paired (.inl ⟨a, by omega⟩) (.inl ⟨a + 1, by omega⟩) := by
  apply Fin.ext
  change blockMate n a 1 a = a + 1
  unfold blockMate
  split_ifs <;> omega

/-- The lower cup of a hook joins the same named adjacent columns. -/
theorem hook_lower_cup {n a : ℕ} (h : a + 2 ≤ n) :
    (hook n a h).Paired (.inr ⟨a, by omega⟩) (.inr ⟨a + 1, by omega⟩) := by
  apply Fin.ext
  change blockMate n a 1 (2 * n - 1 - a) = 2 * n - 1 - (a + 1)
  unfold blockMate
  split_ifs <;> omega

/-- Hooks are nonidentity diagrams at every valid position. -/
theorem hook_ne_one {n a : ℕ} (h : a + 2 ≤ n) : hook n a h ≠ 1 := by
  intro he
  have hr := rank_hook h
  rw [he, rank_one] at hr
  omega

/-- Every rank bounded by the width and with matching parity has a concrete
planar diagram witness. -/
theorem exists_rank {n r : ℕ} (hr : r ≤ n) (hp : r % 2 = n % 2) :
    ∃ d : Diagram n, d.rank = r := by
  have hk : 2 * ((n - r) / 2) = n - r := by omega
  have hb : 0 + 2 * ((n - r) / 2) ≤ n := by omega
  refine ⟨cupBlock n 0 ((n - r) / 2) hb, ?_⟩
  rw [rank_cupBlock, hk]
  omega

/-- The possible ranks are precisely the width-bounded values of matching parity. -/
theorem exists_rank_iff (n r : ℕ) :
    (∃ d : Diagram n, d.rank = r) ↔ r ≤ n ∧ r % 2 = n % 2 := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d.rank_le, d.rank_mod_two⟩
  · rintro ⟨hr, hp⟩
    exact exists_rank hr hp

end MonoidProduct.Jones.Diagram
