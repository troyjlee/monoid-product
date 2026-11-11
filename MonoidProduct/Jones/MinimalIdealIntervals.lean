/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.QuotientSearch
import Mathlib.Data.Finset.Max

/-!
# Minimal ideal intervals from quotient zero products

These are semantics of actual physical products, not assumptions about event
records. A proper quotient has `1 ≠ 0`. Absorption of zero proves endpoint
minimality and the two thresholds used by cached physical search.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.QuotientSearch

variable {S Q : Type} [Fintype S] [DecidableEq S]
  [MonoidWithZero Q] [Fintype Q] [DecidableEq Q] [Nontrivial Q]
  {letter : S → Q} {n : ℕ} {x : Fin n → S}

/-- Zero persists when a physical interval is enlarged on either side. -/
theorem zero_of_contains {a b c d : ℕ} (hca : c ≤ a) (hab : a ≤ b)
    (hbd : b ≤ d) (hz : product letter x ⟨a, b⟩ = 0) :
    product letter x ⟨c, d⟩ = 0 := by
  rw [product_cut letter x ⟨c, d⟩ a hca (hab.trans hbd),
    product_cut letter x ⟨a, d⟩ b hab hbd, hz, zero_mul, mul_zero]

/-- A nonempty zero interval whose two endpoint deletions are nonzero. -/
structure Minimal (letter : S → Q) (x : Fin n → S) (a b : ℕ) : Prop where
  lt : a < b
  zero : product letter x ⟨a, b⟩ = 0
  deleteLeft : product letter x ⟨a + 1, b⟩ ≠ 0
  deleteRight : product letter x ⟨a, b - 1⟩ ≠ 0

/-- The two endpoint deletions exclude every proper contained zero interval. -/
theorem Minimal.proper_nonzero {a b : ℕ} (h : Minimal letter x a b)
    {c d : ℕ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hp : a < c ∨ d < b) : product letter x ⟨c, d⟩ ≠ 0 := by
  intro hz
  rcases hp with hc | hd
  · exact h.deleteLeft (zero_of_contains (by omega) hcd hdb hz)
  · exact h.deleteRight (zero_of_contains hac hcd (by omega) hz)

/-- A first minimal interval: the first zero prefix, followed by its last zero
suffix. Endpoints are half-open physical boundaries. -/
structure First (letter : S → Q) (x : Fin n → S) (J : Window) (a b : ℕ) : Prop where
  lo_le : J.lo ≤ a
  lt : a < b
  hi_le : b ≤ J.hi
  zero : product letter x ⟨a, b⟩ = 0
  prefix_before : ∀ t, J.lo ≤ t → t < b → product letter x ⟨J.lo, t⟩ ≠ 0
  suffix_after : ∀ t, a < t → t ≤ b → product letter x ⟨t, b⟩ ≠ 0

/-- The zero-prefix threshold of the first minimal interval is its right boundary. -/
theorem First.prefix_threshold {J : Window} {a b : ℕ}
    (h : First letter x J a b) (t : ℕ) :
    product letter x ⟨J.lo, t⟩ = 0 ↔ b ≤ t := by
  constructor
  · intro hz
    by_contra hn
    by_cases hlo : J.lo ≤ t
    · exact h.prefix_before t hlo (by omega) hz
    · have he := product_empty letter x ⟨J.lo, t⟩ (by change t ≤ J.lo; omega)
      exact one_ne_zero (he.symm.trans hz)
  · intro ht
    exact zero_of_contains h.lo_le h.lt.le ht h.zero

/-- The zero-suffix threshold at the first zero prefix is its left boundary. -/
theorem First.suffix_threshold {J : Window} {a b : ℕ}
    (h : First letter x J a b) (t : ℕ) :
    product letter x ⟨t, b⟩ = 0 ↔ t ≤ a := by
  constructor
  · intro hz
    by_contra hn
    by_cases hb : t ≤ b
    · exact h.suffix_after t (by omega) hb hz
    · have he := product_empty letter x ⟨t, b⟩ (by change b ≤ t; omega)
      exact one_ne_zero (he.symm.trans hz)
  · intro ht
    exact zero_of_contains ht h.lt.le le_rfl h.zero

/-- A first interval is minimal under all proper subinterval deletions. -/
theorem First.minimal {J : Window} {a b : ℕ} (h : First letter x J a b) :
    Minimal letter x a b := by
  have hlt := h.lt
  refine ⟨h.lt, h.zero, h.suffix_after (a + 1) (by omega) (by omega), ?_⟩
  intro hz
  exact h.prefix_before (b - 1) (by have := h.lo_le; have := h.lt; omega)
    (by have := h.lt; omega)
    (zero_of_contains h.lo_le (by have := h.lt; omega) le_rfl hz)

/-- The first minimal interval ends no later than any contained zero interval. -/
theorem First.finish_le {J : Window} {a b c d : ℕ} (h : First letter x J a b)
    (hlo : J.lo ≤ c) (hcd : c ≤ d) (hz : product letter x ⟨c, d⟩ = 0) : b ≤ d :=
  (h.prefix_threshold d).mp (zero_of_contains hlo hcd le_rfl hz)

/-- For minimal intervals, increasing ends and increasing starts give the same
first member, even when the intervals overlap. -/
theorem First.start_le {J : Window} {a b c d : ℕ} (h : First letter x J a b)
    (g : Minimal letter x c d) (hlo : J.lo ≤ c) : a ≤ c := by
  have hbd := h.finish_le hlo g.lt.le g.zero
  by_contra hn
  exact g.proper_nonzero (by omega) h.lt.le hbd (Or.inl (by omega)) h.zero

/-- The exact first interval is unique, including both physical boundaries. -/
theorem First.unique {J : Window} {a b c d : ℕ}
    (h : First letter x J a b) (g : First letter x J c d) : a = c ∧ b = d := by
  have hb : b = d := Nat.le_antisymm (h.finish_le g.lo_le g.lt.le g.zero)
    (g.finish_le h.lo_le h.lt.le h.zero)
  subst d
  exact ⟨Nat.le_antisymm ((g.suffix_threshold a).mp h.zero)
    ((h.suffix_threshold c).mp g.zero), rfl⟩

/-- Every zero window has a first minimal interval. The proof searches only
finite boundary sets and uses zero absorption, not event-rank hypotheses. -/
theorem exists_first {J : Window} (hz : product letter x J = 0) :
    ∃ a b, First letter x J a b := by
  classical
  let hex : ∃ b, product letter x ⟨J.lo, b⟩ = 0 := ⟨J.hi, hz⟩
  let b := Nat.find hex
  have hbz : product letter x ⟨J.lo, b⟩ = 0 := Nat.find_spec hex
  have hbhi : b ≤ J.hi := Nat.find_min' hex hz
  have hlob : J.lo < b := by
    by_contra hn
    exact one_ne_zero
      ((product_empty letter x ⟨J.lo, b⟩ (by change b ≤ J.lo; omega)).symm.trans hbz)
  let A := (Finset.range (b + 1)).filter (fun a => product letter x ⟨a, b⟩ = 0)
  have hloA : J.lo ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbz⟩
  have hA : A.Nonempty := ⟨J.lo, hloA⟩
  let a := A.max' hA
  have haA : a ∈ A := Finset.max'_mem A hA
  obtain ⟨har, haz⟩ := Finset.mem_filter.mp haA
  have hab : a < b := by
    have har' := Finset.mem_range.mp har
    by_contra hn
    exact one_ne_zero ((product_empty letter x ⟨a, b⟩ (by change b ≤ a; omega)).symm.trans haz)
  refine ⟨a, b, ⟨Finset.le_max' A J.lo hloA, hab, hbhi, haz, ?_, ?_⟩⟩
  · intro t _ ht
    exact Nat.find_min hex ht
  · intro t hat htb htz
    have htA : t ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htz⟩
    have := Finset.le_max' A t htA
    omega

/-- A physical window has quotient zero exactly when it contains a minimal
zero interval. This applies to any proper Rees quotient once supplied. -/
theorem zero_iff_contains_minimal (J : Window) : product letter x J = 0 ↔
    ∃ a b, Minimal letter x a b ∧ J.lo ≤ a ∧ b ≤ J.hi := by
  constructor
  · intro hz
    obtain ⟨a, b, h⟩ := exists_first hz
    exact ⟨a, b, h.minimal, h.lo_le, h.hi_le⟩
  · rintro ⟨a, b, h, ha, hb⟩
    exact zero_of_contains ha h.lt.le hb h.zero

end MonoidProduct.Jones.QuotientSearch
