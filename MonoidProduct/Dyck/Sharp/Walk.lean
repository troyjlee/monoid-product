import MonoidProduct.Dyck.Sharp.Machine

set_option linter.style.header false

/-!
# Support and one-sign changes of the certificate walks

Nonzero runs have a prescribed final height and keep every prefix within
the ten allowed heights. The first flag of the positive machine records
whether its sign change to an adjacent negative walk has occurred. Splitting
according to that flag gives domination by the sum over all flipped words.
-/

namespace MonoidProduct.DyckSharp.Certificate

variable {n : ℕ}

private theorem prefix_cons (t : Bool) (x : Word n) (k : ℕ) :
    prefixBalance (Fin.cons t x) (k + 1) = parenStep t + prefixBalance x k := by
  have he (i : ℕ) : stepAt (Fin.cons t x) (i + 1) = stepAt x i := by
    by_cases hi : i < n
    · rw [stepAt_of_lt _ (by omega), stepAt_of_lt _ hi]
      exact congrArg parenStep (Fin.cons_succ (α := fun _ => Bool) t x ⟨i, hi⟩)
    rw [stepAt_of_ge _ (by omega), stepAt_of_ge _ (by omega)]
  have h0 : stepAt (Fin.cons t x) 0 = parenStep t := by
    rw [stepAt_of_lt _ (by omega)]
    exact congrArg parenStep (Fin.cons_zero (α := fun _ => Bool) t x)
  simp only [prefixBalance, Finset.sum_range_succ', he, h0, add_comm]

namespace Machine

variable {α : Type} (M : Machine α)

/-- A nonzero terminal amplitude at a fixed legal height forces the entire
run to stay in range and to end at that height. -/
theorem support {k : ℤ} (hk : 0 ≤ k ∧ k ≤ 9) (he : ∀ z a, M.stop z a ≠ 0 → z = k)
    {z : ℤ} {a : α} {x : Word n} (hx : M.run n z a x ≠ 0) :
    z + totalBalance x = k ∧ ∀ t, 0 ≤ z + prefixBalance x t ∧ z + prefixBalance x t ≤ 9 := by
  induction n generalizing z a with
  | zero =>
    have h := he z a hx
    have ht : totalBalance x = 0 := prefixBalance_zero x
    refine ⟨by rw [h, ht, add_zero], fun t => ?_⟩
    rw [prefixBalance_of_ge _ (Nat.zero_le t), h, ht, add_zero]
    exact hk
  | succ n ih =>
    obtain ⟨t, y, rfl⟩ := Fin.exists_cons x
    rw [run_cons] at hx
    have hz : 0 ≤ z ∧ z ≤ 9 := by
      by_contra h
      exact hx (M.outside _ _ _ _ h)
    have htail : ∃ b, M.run n (z + parenStep t) b y ≠ 0 := by
      by_contra! h
      exact hx ((congrArg (M.row z a t) (funext h)).trans (M.row_zero z a t))
    obtain ⟨b, hb⟩ := htail
    obtain ⟨he', hs⟩ := ih hb
    constructor
    · rw [totalBalance, prefix_cons, ← add_assoc]
      exact he'
    · rintro (_ | k)
      · rw [prefixBalance_zero, add_zero]
        exact hz
      rw [prefix_cons, ← add_assoc]
      exact hs k

private theorem row_mono (z : ℤ) (a : α) (t : Bool) {u v : α → ℕ} (h : ∀ b, u b ≤ v b) :
    M.row z a t u ≤ M.row z a t v := by
  have hv : u + (v - u) = v := funext fun b => Nat.add_sub_of_le (h b)
  exact (Nat.le_add_right _ (M.row z a t (v - u))).trans_eq
    (by rw [← M.add, hv])

private theorem row_sum (z : ℤ) (a : α) (t : Bool) (v : Fin n → α → ℕ) :
    M.row z a t (fun b => ∑ i, v i b) = ∑ i, M.row z a t (v i) := by
  let F : (α → ℕ) →+ ℕ := ⟨⟨M.row z a t, M.row_zero z a t⟩, M.add z a t⟩
  rw [show (fun b => ∑ i, v i b) = ∑ i, v i by funext b; rw [Finset.sum_apply]]
  exact map_sum F v Finset.univ

end Machine

/-- The negative family starts at height five and ends at four. -/
theorem neg_good {n : ℕ} {x : Word n} (h : neg.run n 5 false x ≠ 0) : Good 4 true x := by
  have he : ∀ z a, neg.stop z a ≠ 0 → z = 4 := by
    intro z a h
    by_contra hn
    exact h (by simp [neg, hn])
  obtain ⟨ht, hs⟩ := neg.support (by norm_num) he h
  rw [Good, parenStep_true]
  exact ⟨by omega, fun t => by have := hs t; omega⟩

/-- The positive family starts at height four and ends at five. -/
theorem pos_good {n : ℕ} {x : Word n} (h : pos.run n 4 (false, false) x ≠ 0) :
    Good 4 false x := by
  have he : ∀ z a, pos.stop z a ≠ 0 → z = 5 := by
    intro z a h
    by_contra hn
    exact h (by simp [pos, hn])
  obtain ⟨ht, hs⟩ := pos.support (by norm_num) he h
  rw [Good, parenStep_false]
  exact ⟨by omega, fun t => by have := hs t; omega⟩

private theorem flip_head (t : Bool) (x : Word n) :
    flip 0 (Fin.cons t x) = Fin.cons (!t) x := by
  simp [flip, Fin.update_cons_zero]

private theorem flip_tail (t : Bool) (x : Word n) (i : Fin n) :
    flip i.succ (Fin.cons t x) = Fin.cons t (flip i x) := by
  simp [flip, Fin.cons_update]

private theorem sum_flipped (z : ℤ) (a t : Bool) (x : Word n) :
    (∑ i : Fin (n + 1), neg.run (n + 1) z a (flip i (Fin.cons t x))) =
    neg.row z a (!t) (fun b => neg.run n (z + parenStep (!t)) b x) +
      neg.row z a t (fun b => ∑ i, neg.run n (z + parenStep t) b (flip i x)) := by
  rw [Fin.sum_univ_succ, flip_head, Machine.run_cons]
  simp only [flip_tail, Machine.run_cons]
  rw [Machine.row_sum neg z a t (fun i b => neg.run n (z + parenStep t) b (flip i x))]

private theorem compare_walks (z : ℤ) (a : Bool) (x : Word n) :
    pos.run n z (true, a) x ≤ neg.run n (z - 1) a x ∧
    pos.run n z (false, a) x ≤ ∑ i, neg.run n (z + 1) a (flip i x) := by
  induction n generalizing z a with
  | zero =>
    have he : z = 5 ↔ z - 1 = 4 := by omega
    simp [Machine.run, pos, neg, he]
  | succ n ih =>
    obtain ⟨t, y, rfl⟩ := Fin.exists_cons x
    by_cases hz : 0 ≤ z ∧ z ≤ 9
    · have hrow : pos.row = posRow := rfl
      constructor
      · rw [Machine.run_cons, Machine.run_cons, hrow]
        simp only [posRow, hz, ite_true, Bool.true_eq_false, false_and, ite_false, add_zero]
        apply neg.row_mono
        intro b
        rw [show z - 1 + parenStep t = z + parenStep t - 1 by omega]
        exact (ih (z + parenStep t) b y).1
      · rw [Machine.run_cons, hrow, sum_flipped, add_comm (neg.row _ _ (!t) _)]
        simp only [posRow, hz, ite_true, true_and]
        refine Nat.add_le_add ?_ ?_
        · apply neg.row_mono
          intro b
          rw [show z + 1 + parenStep t = z + parenStep t + 1 by omega]
          exact (ih (z + parenStep t) b y).2
        · cases t
          · simp only [ite_true, Bool.not_false, parenStep_false, parenStep_true]
            apply neg.row_mono
            intro b
            rw [show z + 1 + -1 = z + 1 - 1 by omega]
            exact (ih (z + 1) b y).1
          · simp
    · constructor
      · rw [Machine.run_cons, pos.outside _ _ _ _ hz]
        exact Nat.zero_le _
      · rw [Machine.run_cons, pos.outside _ _ _ _ hz]
        exact Nat.zero_le _

/-- Every positive amplitude is bounded by the sum of negative amplitudes
over all words differing in a single sign. -/
theorem pos_le {n : ℕ} (x : Word n) :
    pos.run n 4 (false, false) x ≤ ∑ i : Fin n, neg.run n 5 false (flip i x) :=
  (compare_walks 4 false x).2

end MonoidProduct.DyckSharp.Certificate
