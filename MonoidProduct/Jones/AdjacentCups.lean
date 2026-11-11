/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.RankParity

/-! # Adjacent upper cups

A nonempty upper cup interval contains an innermost adjacent cup. In
particular every nonidentity diagram admits an adjacent upper cup, the local
configuration needed for cup removal and hook factorization.
-/

namespace MonoidProduct.Jones.Diagram

variable {n : ℕ}

private theorem adjacent_in_cup_aux (d : Diagram n) (k : ℕ) :
    ∀ (i j : Fin n), j.val - i.val = k → i < j → d.Paired (.inl i) (.inl j) →
      ∃ a b : Fin n, i ≤ a ∧ b ≤ j ∧ a.val + 1 = b.val ∧ d.Paired (.inl a) (.inl b) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i j hgap hij hp
    by_cases hadj : i.val + 1 = j.val
    · exact ⟨i, j, le_rfl, le_rfl, hadj, hp⟩
    have hi := i.isLt
    have hj := j.isLt
    have hijv : i.val < j.val := hij
    let a : Fin n := ⟨i.val + 1, by omega⟩
    have hia : upper i < upper a := by change i.val < i.val + 1; omega
    have haj : upper a < d.mate (upper i) := by
      change d.mate (upper i) = upper j at hp
      rw [hp]
      change i.val + 1 < j.val
      omega
    have hnc := d.noncrossing (upper i) (upper a) hia haj
    change d.mate (upper i) = upper j at hp
    rw [hp] at hnc
    have hb0 : i.val < (d.mate (upper a)).val := hnc.1
    have hb1 : (d.mate (upper a)).val < j.val := hnc.2
    let b : Fin n := ⟨(d.mate (upper a)).val, by omega⟩
    have hpair : d.Paired (.inl a) (.inl b) := by
      change d.mate (upper a) = upper b
      apply Fin.ext
      rfl
    have habne : b.val ≠ a.val := by
      intro he
      exact d.no_fixed (upper a) (by
        change d.mate (upper a) = upper b at hpair
        exact hpair.trans (congrArg upper (Fin.ext he)))
    have ha : a.val = i.val + 1 := rfl
    have hb : b.val = (d.mate (upper a)).val := rfl
    have hab : a < b := by change a.val < b.val; omega
    have hsmall : b.val - a.val < k := by omega
    obtain ⟨c, e, hac, hej, hce, hpce⟩ := ih (b.val - a.val) hsmall a b rfl hab hpair
    refine ⟨c, e, ?_, ?_, hce, hpce⟩
    · exact (le_of_lt (show i < a from hia)).trans hac
    · exact hej.trans (le_of_lt (show b < j from hb1))

/-- An upper cup contains an adjacent upper cup, possibly itself. -/
theorem exists_adjacent_upper_cup_in (d : Diagram n) {i j : Fin n}
    (hij : i < j) (hp : d.Paired (.inl i) (.inl j)) :
    ∃ a b : Fin n, i ≤ a ∧ b ≤ j ∧ a.val + 1 = b.val ∧ d.Paired (.inl a) (.inl b) :=
  adjacent_in_cup_aux d (j.val - i.val) i j rfl hij hp

/-- Every nonidentity diagram contains an adjacent upper cup. -/
theorem exists_adjacent_upper_cup_of_ne_one (d : Diagram n) (hd : d ≠ 1) :
    ∃ a b : Fin n, a.val + 1 = b.val ∧ d.Paired (.inl a) (.inl b) := by
  have hr := d.rank_add_two_le_of_ne_one hd
  have hc := d.rank_add_upperCupEndpoints_card
  have hpos : 0 < d.upperCupEndpoints.card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  have him := (Finset.mem_filter.mp hi).2
  let j : Fin n := ⟨(d.mate (upper i)).val, him⟩
  have hp : d.Paired (.inl i) (.inl j) := by apply Fin.ext; rfl
  have hne : i ≠ j := by intro he; exact d.paired_ne hp (congrArg Sum.inl he)
  rcases lt_or_gt_of_ne hne with hij | hji
  · obtain ⟨a, b, _, _, hab, hpab⟩ := d.exists_adjacent_upper_cup_in hij hp
    exact ⟨a, b, hab, hpab⟩
  · obtain ⟨a, b, _, _, hab, hpab⟩ := d.exists_adjacent_upper_cup_in hji (d.paired_symm hp)
    exact ⟨a, b, hab, hpab⟩

end MonoidProduct.Jones.Diagram
