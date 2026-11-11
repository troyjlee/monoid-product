/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.StackAssociativity

/-!
# Through-string counts and rank monotonicity

The lower endpoints of through strings are counted by a bijection with their
upper endpoints. Upper cups of the left factor and lower cups of the right
factor persist under actual stacking. Consequently multiplication can only
remove through endpoints, proving both rank inequalities without assuming
any rank compatibility field.
-/

namespace MonoidProduct.Jones.Diagram

variable {n : ℕ}

/-- Lower endpoints of actual through strings, indexed by physical column. -/
def lowerThrough (d : Diagram n) : Finset (Fin n) :=
  Finset.univ.filter fun j => (d.mate (lower j)).val < n

/-- Distinct physical lower columns determine distinct boundary vertices. -/
theorem lower_injective : Function.Injective (@lower n) := by
  intro i j h
  have h' : (Sum.inr i : Endpoint n) = Sum.inr j := boundary_injective h
  exact Sum.inr.inj h'

/-- A concrete through string contributes its upper endpoint to the rank count. -/
theorem mem_upperThrough_of_paired (d : Diagram n) {i j : Fin n}
    (h : d.Paired (.inl i) (.inr j)) : i ∈ d.upperThrough := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  change d.mate (upper i) = lower j at h
  rw [h]
  exact lower_ge j

/-- The same through string contributes its lower endpoint to the lower count. -/
theorem mem_lowerThrough_of_paired (d : Diagram n) {i j : Fin n}
    (h : d.Paired (.inl i) (.inr j)) : j ∈ d.lowerThrough := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  have hs := d.paired_symm h
  change d.mate (lower j) = upper i at hs
  rw [hs]
  exact i.isLt

/-- The lower endpoint reached by an upper through string. -/
def throughTarget (d : Diagram n) (i : Fin n) (hi : i ∈ d.upperThrough) : Fin n :=
  ⟨2 * n - 1 - (d.mate (upper i)).val, by
    have hge := (Finset.mem_filter.mp hi).2
    have hlt := (d.mate (upper i)).isLt
    omega⟩

/-- `throughTarget` reads the actual partner map, not an auxiliary matching. -/
theorem mate_upper_throughTarget (d : Diagram n) (i : Fin n) (hi : i ∈ d.upperThrough) :
    d.mate (upper i) = lower (d.throughTarget i hi) := by
  apply Fin.ext
  simp only [lower_val, throughTarget]
  have hlt := (d.mate (upper i)).isLt
  omega

/-- Every through string has exactly one upper and one lower endpoint. -/
theorem lowerThrough_card_eq_rank (d : Diagram n) : d.lowerThrough.card = d.rank := by
  symm
  apply Finset.card_bij (fun i hi => d.throughTarget i hi)
  · intro i hi
    exact d.mem_lowerThrough_of_paired (d.mate_upper_throughTarget i hi)
  · intro i hi j hj hij
    have hp : d.mate (upper i) = d.mate (upper j) := by
      rw [d.mate_upper_throughTarget i hi, d.mate_upper_throughTarget j hj, hij]
    apply Fin.ext
    simpa only [upper_val] using congrArg Fin.val (d.mate_injective hp)
  · intro j hj
    have hjlt := (Finset.mem_filter.mp hj).2
    let i : Fin n := ⟨(d.mate (lower j)).val, hjlt⟩
    have hiEq : upper i = d.mate (lower j) := by apply Fin.ext; rfl
    have hpair : d.Paired (.inl i) (.inr j) := by
      change d.mate (upper i) = lower j
      rw [hiEq, d.involutive]
    refine ⟨i, d.mem_upperThrough_of_paired hpair, ?_⟩
    apply lower_injective
    exact (d.mate_upper_throughTarget _ _).symm.trans hpair

/-- A string never pairs an endpoint with itself. -/
theorem paired_ne (d : Diagram n) {u v : Endpoint n} (h : d.Paired u v) : u ≠ v := by
  intro heq
  subst v
  exact d.no_fixed (boundary u) h

/-- Every upper cup of the left factor survives as exactly that cup in the product. -/
theorem paired_upper_mul (d e : Diagram n) {i j : Fin n}
    (h : d.Paired (.inl i) (.inl j)) : (d * e).Paired (.inl i) (.inl j) := by
  have hc := (stack_connected_iff d e (.inl i) (.inl j)).2 (stacked_upper_cup d e h)
  exact hc.resolve_left (d.paired_ne h)

/-- Every lower cup of the right factor survives as exactly that cup in the product. -/
theorem paired_lower_mul (d e : Diagram n) {i j : Fin n}
    (h : e.Paired (.inr i) (.inr j)) : (d * e).Paired (.inr i) (.inr j) := by
  have hc := (stack_connected_iff d e (.inr i) (.inr j)).2 (stacked_lower_cup d e h)
  exact hc.resolve_left (e.paired_ne h)

/-- Multiplication cannot introduce a new upper through endpoint in the left factor. -/
theorem upperThrough_mul_subset (d e : Diagram n) : (d * e).upperThrough ⊆ d.upperThrough := by
  intro i hi
  have hge := (Finset.mem_filter.mp hi).2
  obtain ⟨u, hu⟩ := boundary_surjective (d.mate (upper i))
  cases u with
  | inl j =>
    have hcup : d.Paired (.inl i) (.inl j) := hu.symm
    have hp := paired_upper_mul d e hcup
    change (d * e).mate (upper i) = upper j at hp
    rw [hp] at hge
    have hj := j.isLt
    simp only [upper_val] at hge
    omega
  | inr j => exact d.mem_upperThrough_of_paired hu.symm

/-- Multiplication cannot introduce a new lower through endpoint in the right factor. -/
theorem lowerThrough_mul_subset (d e : Diagram n) : (d * e).lowerThrough ⊆ e.lowerThrough := by
  intro j hj
  have hlt := (Finset.mem_filter.mp hj).2
  obtain ⟨u, hu⟩ := boundary_surjective (e.mate (lower j))
  cases u with
  | inl i => exact e.mem_lowerThrough_of_paired (e.paired_symm hu.symm)
  | inr i =>
    have hcup : e.Paired (.inr j) (.inr i) := hu.symm
    have hp := paired_lower_mul d e hcup
    change (d * e).mate (lower j) = lower i at hp
    rw [hp] at hlt
    have hge := lower_ge i
    omega

/-- The rank of a product cannot exceed the rank of its left factor. -/
theorem rank_mul_le_left (d e : Diagram n) : (d * e).rank ≤ d.rank :=
  Finset.card_le_card (upperThrough_mul_subset d e)

/-- The rank of a product cannot exceed the rank of its right factor. -/
theorem rank_mul_le_right (d e : Diagram n) : (d * e).rank ≤ e.rank := by
  rw [← lowerThrough_card_eq_rank, ← lowerThrough_card_eq_rank]
  exact Finset.card_le_card (lowerThrough_mul_subset d e)

/-- Both concrete rank inequalities hold simultaneously. -/
theorem rank_mul_le_min (d e : Diagram n) : (d * e).rank ≤ min d.rank e.rank :=
  le_min (rank_mul_le_left d e) (rank_mul_le_right d e)

/-- Adding arbitrary left and right context cannot increase a diagram's rank. -/
theorem rank_sandwich_le (a d b : Diagram n) : (a * d * b).rank ≤ d.rank :=
  (rank_mul_le_left (a * d) b).trans (rank_mul_le_right a d)

/-- The monoid identity has full width. -/
@[simp] theorem rank_one : (1 : Diagram n).rank = n := rank_identity n

/-- The monoid identity is the only full-rank element. -/
theorem rank_eq_iff_one (d : Diagram n) : d.rank = n ↔ d = 1 := d.rank_eq_iff_identity

/-- A product is the identity only when both input diagrams are identities. -/
theorem mul_eq_one_iff (d e : Diagram n) : d * e = 1 ↔ d = 1 ∧ e = 1 := by
  constructor
  · intro h
    have hr : (d * e).rank = n := by rw [h, rank_one]
    constructor
    · apply (rank_eq_iff_one d).1
      have hd := rank_mul_le_left d e
      rw [hr] at hd
      exact Nat.le_antisymm d.rank_le hd
    · apply (rank_eq_iff_one e).1
      have he := rank_mul_le_right d e
      rw [hr] at he
      exact Nat.le_antisymm e.rank_le he
  · rintro ⟨rfl, rfl⟩
    exact one_mul 1

/-- The rank of a nonempty power is at most the rank of its base diagram. -/
theorem rank_pow_succ_le (d : Diagram n) (k : ℕ) : (d ^ (k + 1)).rank ≤ d.rank := by
  rw [pow_succ]
  exact rank_mul_le_right _ _

/-- Extending a word on the right cannot increase its product rank. -/
theorem rank_prod_append_le_left (xs ys : List (Diagram n)) :
    (xs ++ ys).prod.rank ≤ xs.prod.rank := by
  rw [List.prod_append]
  exact rank_mul_le_left _ _

/-- Extending a word on the left cannot increase its product rank. -/
theorem rank_prod_append_le_right (xs ys : List (Diagram n)) :
    (xs ++ ys).prod.rank ≤ ys.prod.rank := by
  rw [List.prod_append]
  exact rank_mul_le_right _ _

/-- A word's rank is bounded by the rank of every one of its input letters. -/
theorem rank_prod_le_of_mem {xs : List (Diagram n)} {d : Diagram n} (h : d ∈ xs) :
    xs.prod.rank ≤ d.rank := by
  obtain ⟨as, bs, rfl⟩ := List.mem_iff_append.mp h
  rw [List.prod_append, List.prod_cons]
  exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)

end MonoidProduct.Jones.Diagram
