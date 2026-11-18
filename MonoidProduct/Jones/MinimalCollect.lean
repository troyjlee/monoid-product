/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.QuotientFinder

/-!
# Collecting the minimal ideal intervals one by one

`square-root-products-and-optimization.tex`, proof of `jt:bounded-count`: "Use
Lemma `jf:quotient-bisection` to find the first minimal interval.  After finding `[a,b]`, search
again on the suffix starting at `a+1`, not at `b+1`.  Strict endpoint order shows that this suffix
retains exactly the later minimal intervals, including those overlapping `[a,b]`."

This file is the exact (error-free) specification of that search, for a finite monoid with zero
and an explicit letter map.

* `minimalSet x lo`: the minimal zero intervals `[a, b)` of the word with `lo ≤ a`, as boundary
  pairs; `Minimal.eq_of_start`: two minimal intervals with the same start coincide.
* `minimalSet_of_firstSpec_some`: if the first minimal interval of `[lo, n)` is `e`, then the
  minimal intervals starting at `lo` or later are `e` and those starting after `e`;
  `minimalSet_of_firstSpec_none`: if there is none, there are none.
* `collectSpec x k lo`: at most `k` first-interval searches, each restarted just after the last
  start found; `none` once `k` intervals have been found, `some` of the collected set after an
  absence.  **`collectSpec_eq`**: it is `some (minimalSet x lo)` when there are fewer than `k`
  minimal intervals starting at `lo` or later, and `none` otherwise.
* `product_ne_zero_of_avoids`: a window `[u, v)` of the word containing no start of a minimal
  interval has nonzero product.  So once all minimal intervals are known, the word splits at
  their starts into pieces with nonzero quotient products.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.QuotientSearch

variable {S Q : Type} [Fintype S] [DecidableEq S]
  [MonoidWithZero Q] [Fintype Q] [DecidableEq Q] [Nontrivial Q]
  {letter : S → Q} {n : ℕ}

/-- Two minimal intervals with the same start coincide. -/
theorem Minimal.eq_of_start {x : Fin n → S} {a b b' : ℕ} (h : Minimal letter x a b)
    (h' : Minimal letter x a b') : b = b' := by
  rcases lt_trichotomy b b' with hlt | heq | hgt
  · exact absurd h.zero (h'.proper_nonzero le_rfl h.lt.le hlt.le (Or.inr hlt))
  · exact heq
  · exact absurd h'.zero (h.proper_nonzero le_rfl h'.lt.le hgt.le (Or.inr hgt))

open Classical in
/-- The minimal zero intervals `[a, b)` of the word with `lo ≤ a`, as boundary pairs. -/
noncomputable def minimalSet (letter : S → Q) (x : Fin n → S) (lo : ℕ) :
    Finset (BoundaryPair n) :=
  Finset.univ.filter fun e => lo ≤ e.1.val ∧ Minimal letter x e.1.val e.2.val

theorem mem_minimalSet {x : Fin n → S} {lo : ℕ} {e : BoundaryPair n} :
    e ∈ minimalSet letter x lo ↔ lo ≤ e.1.val ∧ Minimal letter x e.1.val e.2.val := by
  classical
  unfold minimalSet
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ e)

/-- After the first minimal interval `e` of `[lo, n)`, the minimal intervals starting at `lo` or
later are `e` and those starting after `e`. -/
theorem minimalSet_of_firstSpec_some {x : Fin n → S} {lo : ℕ} {e : BoundaryPair n}
    (he : firstSpec (letter := letter) ⟨lo, n⟩ le_rfl x = some e) :
    minimalSet letter x lo = insert e (minimalSet letter x (e.1.val + 1)) ∧
      e ∉ minimalSet letter x (e.1.val + 1) := by
  have hf := firstSpec_some (letter := letter) ⟨lo, n⟩ le_rfl x e he
  have hmin := hf.minimal
  have hlo : lo ≤ e.1.val := hf.lo_le
  refine ⟨?_, ?_⟩
  · ext f
    rw [Finset.mem_insert, mem_minimalSet, mem_minimalSet]
    constructor
    · rintro ⟨hfl, hf'⟩
      have hle : e.1.val ≤ f.1.val := hf.start_le hf' hfl
      rcases hle.lt_or_eq with hlt | heq
      · exact Or.inr ⟨hlt, hf'⟩
      · left
        rw [← heq] at hf'
        have h2 : e.2.val = f.2.val := hmin.eq_of_start hf'
        exact Prod.ext (Fin.ext heq.symm) (Fin.ext h2.symm)
    · rintro (rfl | ⟨hlt, hf'⟩)
      · exact ⟨hlo, hmin⟩
      · exact ⟨by omega, hf'⟩
  · rw [mem_minimalSet]
    rintro ⟨h, _⟩
    omega

/-- Without a minimal interval in `[lo, n)`, no minimal interval starts at `lo` or later. -/
theorem minimalSet_of_firstSpec_none {x : Fin n → S} {lo : ℕ}
    (he : firstSpec (letter := letter) ⟨lo, n⟩ le_rfl x = none) :
    minimalSet letter x lo = ∅ := by
  have hne := (firstSpec_none (letter := letter) ⟨lo, n⟩ le_rfl x).mp he
  refine Finset.eq_empty_of_forall_notMem fun f hf => ?_
  obtain ⟨hlo, hm⟩ := mem_minimalSet.mp hf
  have hfn := f.2.isLt
  exact hne (zero_of_contains hlo hm.lt.le (by omega) hm.zero)

/-- The exact repeated search: at most `k` first-interval searches, each restarted just after
the last start found. -/
noncomputable def collectSpec (letter : S → Q) (x : Fin n → S) :
    ℕ → ℕ → Option (Finset (BoundaryPair n))
  | 0, _ => none
  | k + 1, lo =>
    match firstSpec (letter := letter) ⟨lo, n⟩ le_rfl x with
    | none => some ∅
    | some e => (collectSpec letter x k (e.1.val + 1)).map (insert e)

/-- **The repeated search finds all minimal intervals when there are fewer than `k`.** -/
theorem collectSpec_eq (x : Fin n → S) (k lo : ℕ) :
    collectSpec letter x k lo =
      if (minimalSet letter x lo).card < k then some (minimalSet letter x lo) else none := by
  induction k generalizing lo with
  | zero => simp [collectSpec]
  | succ k ih =>
    rw [collectSpec]
    cases hs : firstSpec (letter := letter) ⟨lo, n⟩ le_rfl x with
    | none =>
      rw [minimalSet_of_firstSpec_none hs, Finset.card_empty]
      simp
    | some e =>
      obtain ⟨heq, hnot⟩ := minimalSet_of_firstSpec_some hs
      dsimp only
      rw [ih, heq, Finset.card_insert_of_notMem hnot]
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · rfl

/-- A window containing no start of a minimal interval has nonzero product. -/
theorem product_ne_zero_of_avoids {x : Fin n → S} {u v : ℕ} (hv : v ≤ n)
    (h : ∀ e ∈ minimalSet letter x 0, e.1.val < u ∨ v ≤ e.1.val) :
    product letter x ⟨u, v⟩ ≠ 0 := by
  intro hz
  obtain ⟨a, b, hm, hua, hbv⟩ :=
    (zero_iff_contains_minimal (letter := letter) (x := x) ⟨u, v⟩).mp hz
  have hua' : u ≤ a := hua
  have hbv' : b ≤ v := hbv
  have hab := hm.lt
  have hmem : ((⟨a, by omega⟩, ⟨b, by omega⟩) : BoundaryPair n) ∈ minimalSet letter x 0 :=
    mem_minimalSet.mpr ⟨Nat.zero_le _, hm⟩
  have h1 : a < u ∨ v ≤ a := h _ hmem
  omega

end MonoidProduct.Jones.QuotientSearch
