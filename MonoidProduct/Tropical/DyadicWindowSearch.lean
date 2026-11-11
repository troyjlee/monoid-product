import MonoidProduct.Tropical.DyadicGaps

set_option linter.style.header false

/-!
# Executable exact window-hull search by finite enumeration

This file gives an explicitly finite fallback algorithm on the fixed original
binary tree. Its inputs are a public half-open window and exact Boolean node
saturation tests. It enumerates all bounded original nodes, tests intrinsic
minimality using the two children, and selects the first or last qualifying
node by its original endpoint. No classical minimizer is used by the code.

The algorithm is an exhaustive reference implementation. Its correctness does
not assert the manuscript's square-root query bound: that bound requires the
more efficient maximal-cover scan followed by a single descending branch.
The exact Boolean tests are an interface, not quantum implementations.
-/

namespace MonoidProduct.DyadicNode.WindowHullSearch

variable {L : ℕ}

/-- An explicit executable enumeration of the bounded original dyadic tree,
ordered first by height and then by original prefix. -/
def enumerate (L : ℕ) : List (DyadicNode L) :=
  (List.finRange (L + 1)).flatMap fun h =>
    (List.finRange (2 ^ (L - h.val))).map fun p =>
      ⟨h.val, p.val, Nat.lt_succ_iff.mp h.isLt, p.isLt⟩

/-- Every bounded original node occurs in the executable enumeration. -/
theorem mem_enumerate (u : DyadicNode L) : u ∈ enumerate L := by
  simp only [enumerate, List.mem_flatMap, List.mem_map]
  refine ⟨⟨u.height, Nat.lt_succ_iff.mpr u.height_le⟩, List.mem_finRange _,
    ⟨u.prefix, u.prefix_lt⟩, List.mem_finRange _, ?_⟩
  rfl

/-- Executable two-child minimality test. Leaves return false; its correctness
therefore assumes that the marked property has no marked leaves. -/
def minimalTest (test : DyadicNode L → Bool) (u : DyadicNode L) : Bool :=
  test u && if h : 0 < u.height then !test (u.left h) && !test (u.right h) else false

/-- The Boolean two-child test recognizes intrinsic minimality of any
ancestor-hereditary property with unmarked leaves, given exact node tests. -/
theorem minimalTest_eq_true_iff {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (test_exact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (u : DyadicNode L) : minimalTest test u = true ↔ Minimal S u := by
  rw [minimal_iff_children hmono hleaf]
  by_cases h : 0 < u.height
  · simp [minimalTest, h, ← Bool.not_eq_true, test_exact]
  · simp [minimalTest, h]

/-- A Boolean candidate is a whole minimal hull contained in the public
window. Endpoint checks are made in the original tree coordinates. -/
def candidateTest (test : DyadicNode L → Bool) (a b : ℕ) (u : DyadicNode L) : Bool :=
  decide (a ≤ u.lo ∧ u.hi ≤ b) && minimalTest test u

/-- Exact characterization of the executable window candidate test. -/
theorem candidateTest_eq_true_iff {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (test_exact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (a b : ℕ) (u : DyadicNode L) :
    candidateTest test a b u = true ↔ Minimal S u ∧ u.positions ⊆ window L a b := by
  rw [positions_subset_window_iff]
  simp only [candidateTest, Bool.and_eq_true, decide_eq_true_eq,
    minimalTest_eq_true_iff test test_exact hmono hleaf]
  exact and_comm

/-- A finite recursive scan selecting a successful candidate of minimum
natural-number key. Ties are resolved by the first list occurrence. -/
def selectMin {α : Type} (test : α → Bool) (key : α → ℕ) : List α → Option α
  | [] => none
  | u :: us =>
    if test u = true then
      match selectMin test key us with
      | none => some u
      | some v => if key u ≤ key v then some u else some v
    else selectMin test key us

private theorem selectMin_spec {α : Type} (test : α → Bool) (key : α → ℕ)
    (xs : List α) :
    match selectMin test key xs with
    | none => ∀ u ∈ xs, test u ≠ true
    | some u => u ∈ xs ∧ test u = true ∧
        ∀ v ∈ xs, test v = true → key u ≤ key v := by
  induction xs with
  | nil => simp [selectMin]
  | cons u us ih =>
    by_cases hu : test u = true
    · simp only [selectMin, ite_eq_left hu]
      cases he : selectMin test key us with
      | none =>
        rw [he] at ih
        refine ⟨List.mem_cons_self, hu, ?_⟩
        intro v hv htv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact le_rfl
        · exact (ih v hv htv).elim
      | some w =>
        rw [he] at ih
        by_cases hkey : key u ≤ key w
        · simp only [ite_eq_left hkey]
          refine ⟨List.mem_cons_self, hu, ?_⟩
          intro v hv htv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact le_rfl
          · exact hkey.trans (ih.2.2 v hv htv)
        · simp only [ite_eq_right hkey]
          refine ⟨List.mem_cons_of_mem _ ih.1, ih.2.1, ?_⟩
          intro v hv htv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact (Nat.le_of_lt (Nat.lt_of_not_ge hkey))
          · exact ih.2.2 v hv htv
    · simp only [selectMin, ite_eq_right hu]
      cases he : selectMin test key us with
      | none =>
        rw [he] at ih
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hu
        · exact ih v hv
      | some w =>
        rw [he] at ih
        refine ⟨List.mem_cons_of_mem _ ih.1, ih.2.1, ?_⟩
        intro v hv htv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact (hu htv).elim
        · exact ih.2.2 v hv htv

/-- A successful finite scan returns a tested member with minimum key among
all tested members of its input list. -/
theorem selectMin_some {α : Type} (test : α → Bool) (key : α → ℕ)
    (xs : List α) {u : α} (hu : selectMin test key xs = some u) :
    u ∈ xs ∧ test u = true ∧ ∀ v ∈ xs, test v = true → key u ≤ key v := by
  have hs := selectMin_spec test key xs
  rwa [hu] at hs

/-- A finite scan returns none exactly when no input element passes its
Boolean test. -/
theorem selectMin_none_iff {α : Type} (test : α → Bool) (key : α → ℕ)
    (xs : List α) : selectMin test key xs = none ↔ ∀ u ∈ xs, test u ≠ true := by
  constructor
  · intro h
    have hs := selectMin_spec test key xs
    rwa [h] at hs
  · intro hn
    cases he : selectMin test key xs with
    | none => rfl
    | some u =>
      have hs := selectMin_some test key xs he
      exact (hn u hs.1 hs.2.1).elim

/-- Exhaustive exact first-hull search in a public original-coordinate window.
The key is the original left endpoint, not a newly renumbered coordinate. -/
def first (test : DyadicNode L → Bool) (a b : ℕ) : Option (DyadicNode L) :=
  selectMin (candidateTest test a b) lo (enumerate L)

/-- Exhaustive exact last-hull search. Minimizing distance of the original
right endpoint from the word's end maximizes that original right endpoint. -/
def last (test : DyadicNode L → Bool) (a b : ℕ) : Option (DyadicNode L) :=
  selectMin (candidateTest test a b) (fun u => 2 ^ L - u.hi) (enumerate L)

/-- An intrinsic minimal hull in the public window whose original left
endpoint is least among all such hulls. -/
def First (S : DyadicNode L → Prop) (a b : ℕ) (u : DyadicNode L) : Prop :=
  Minimal S u ∧ u.positions ⊆ window L a b ∧
    ∀ v, Minimal S v → v.positions ⊆ window L a b → u.lo ≤ v.lo

/-- An intrinsic minimal hull in the public window whose original right
endpoint is greatest among all such hulls. -/
def Last (S : DyadicNode L → Prop) (a b : ℕ) (u : DyadicNode L) : Prop :=
  Minimal S u ∧ u.positions ⊆ window L a b ∧
    ∀ v, Minimal S v → v.positions ⊆ window L a b → v.hi ≤ u.hi

/-- A returned first hull is intrinsically minimal, wholly contained in the
public window, and first by original left endpoint. -/
theorem first_sound {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (test_exact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (a b : ℕ) {u : DyadicNode L} (hu : first test a b = some u) : First S a b u := by
  have hs := selectMin_some (candidateTest test a b) lo (enumerate L) hu
  have hc := (candidateTest_eq_true_iff test test_exact hmono hleaf a b u).mp hs.2.1
  refine ⟨hc.1, hc.2, ?_⟩
  intro v hv hw
  exact hs.2.2 v (mem_enumerate v)
    ((candidateTest_eq_true_iff test test_exact hmono hleaf a b v).mpr ⟨hv, hw⟩)

/-- A returned last hull is intrinsically minimal, wholly contained in the
public window, and last by original right endpoint. -/
theorem last_sound {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (test_exact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (a b : ℕ) {u : DyadicNode L} (hu : last test a b = some u) : Last S a b u := by
  have hs := selectMin_some (candidateTest test a b) (fun u => 2 ^ L - u.hi)
    (enumerate L) hu
  have hc := (candidateTest_eq_true_iff test test_exact hmono hleaf a b u).mp hs.2.1
  refine ⟨hc.1, hc.2, ?_⟩
  intro v hv hw
  have hk := hs.2.2 v (mem_enumerate v)
    ((candidateTest_eq_true_iff test test_exact hmono hleaf a b v).mpr ⟨hv, hw⟩)
  have hub := u.hi_le_length
  have hvb := v.hi_le_length
  omega

/-- The first-hull algorithm reports none exactly when the public window
contains no whole intrinsic minimal hull. -/
theorem first_none_iff {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (test_exact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u) (a b : ℕ) :
    first test a b = none ↔ ¬ ∃ u, Minimal S u ∧ u.positions ⊆ window L a b := by
  rw [first, selectMin_none_iff]
  constructor
  · intro hn ⟨u, hu⟩
    exact hn u (mem_enumerate u)
      ((candidateTest_eq_true_iff test test_exact hmono hleaf a b u).mpr hu)
  · intro hn u _ hu
    exact hn ⟨u, (candidateTest_eq_true_iff test test_exact hmono hleaf a b u).mp hu⟩

/-- The last-hull algorithm has the same exact failure condition as the
first-hull algorithm. This includes empty and reversed windows. -/
theorem last_none_iff {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (test_exact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u) (a b : ℕ) :
    last test a b = none ↔ ¬ ∃ u, Minimal S u ∧ u.positions ⊆ window L a b := by
  rw [last, selectMin_none_iff]
  constructor
  · intro hn ⟨u, hu⟩
    exact hn u (mem_enumerate u)
      ((candidateTest_eq_true_iff test test_exact hmono hleaf a b u).mpr hu)
  · intro hn u _ hu
    exact hn ⟨u, (candidateTest_eq_true_iff test test_exact hmono hleaf a b u).mp hu⟩

/-- Minimal nodes with the same original left endpoint are equal. -/
theorem minimal_eq_of_lo_eq {S : DyadicNode L → Prop} {u v : DyadicNode L}
    (hu : Minimal S u) (hv : Minimal S v) (he : u.lo = v.lo) : u = v := by
  by_contra hn
  have hd := hu.disjoint hv hn
  let i : Fin (2 ^ L) := ⟨u.lo, u.lo_lt_hi.trans_le u.hi_le_length⟩
  have hiu : i ∈ u.positions := mem_positions_iff.mpr ⟨le_rfl, u.lo_lt_hi⟩
  have hiv : i ∈ v.positions := by
    apply mem_positions_iff.mpr
    change v.lo ≤ u.lo ∧ u.lo < v.hi
    rw [he]
    exact ⟨le_rfl, v.lo_lt_hi⟩
  exact Finset.disjoint_left.mp hd hiu hiv

/-- Minimal nodes with the same original right endpoint are equal. -/
theorem minimal_eq_of_hi_eq {S : DyadicNode L → Prop} {u v : DyadicNode L}
    (hu : Minimal S u) (hv : Minimal S v) (he : u.hi = v.hi) : u = v := by
  by_contra hn
  have hd := hu.disjoint hv hn
  have hp := u.lo_lt_hi
  have hlast : u.hi - 1 < u.hi := by omega
  let i : Fin (2 ^ L) := ⟨u.hi - 1, hlast.trans_le u.hi_le_length⟩
  have hiu : i ∈ u.positions := mem_positions_iff.mpr ⟨by change u.lo ≤ u.hi - 1; omega, hlast⟩
  have hiv : i ∈ v.positions := by
    apply mem_positions_iff.mpr
    change v.lo ≤ u.hi - 1 ∧ u.hi - 1 < v.hi
    rw [he]
    have hvp := v.lo_lt_hi
    omega
  exact Finset.disjoint_left.mp hd hiu hiv

/-- The canonical first hull is unique independently of enumeration order. -/
theorem First.unique {S : DyadicNode L → Prop} {a b : ℕ} {u v : DyadicNode L}
    (hu : First S a b u) (hv : First S a b v) : u = v :=
  minimal_eq_of_lo_eq hu.1 hv.1 (Nat.le_antisymm (hu.2.2 v hv.1 hv.2.1)
    (hv.2.2 u hu.1 hu.2.1))

/-- The canonical last hull is unique independently of enumeration order. -/
theorem Last.unique {S : DyadicNode L → Prop} {a b : ℕ} {u v : DyadicNode L}
    (hu : Last S a b u) (hv : Last S a b v) : u = v :=
  minimal_eq_of_hi_eq hu.1 hv.1 (Nat.le_antisymm (hv.2.2 u hu.1 hu.2.1)
    (hu.2.2 v hv.1 hv.2.1))

/-- Exact output characterization: the algorithm returns a node precisely
when it is the canonical first intrinsic minimal hull in the public window. -/
theorem first_eq_some_iff {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (test_exact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (a b : ℕ) (u : DyadicNode L) : first test a b = some u ↔ First S a b u := by
  constructor
  · exact first_sound test test_exact hmono hleaf a b
  · intro hu
    cases he : first test a b with
    | none =>
      exact ((first_none_iff test test_exact hmono hleaf a b).mp he
        ⟨u, hu.1, hu.2.1⟩).elim
    | some v =>
      have hv := first_sound test test_exact hmono hleaf a b he
      rw [hv.unique hu]

/-- Exact output characterization for the canonical last intrinsic minimal
hull, using original right endpoints. -/
theorem last_eq_some_iff {S : DyadicNode L → Prop}
    (test : DyadicNode L → Bool) (test_exact : ∀ u, test u = true ↔ S u)
    (hmono : Hereditary S) (hleaf : ∀ u, u.height = 0 → ¬ S u)
    (a b : ℕ) (u : DyadicNode L) : last test a b = some u ↔ Last S a b u := by
  constructor
  · exact last_sound test test_exact hmono hleaf a b
  · intro hu
    cases he : last test a b with
    | none =>
      exact ((last_none_iff test test_exact hmono hleaf a b).mp he
        ⟨u, hu.1, hu.2.1⟩).elim
    | some v =>
      have hv := last_sound test test_exact hmono hleaf a b he
      rw [hv.unique hu]

/-- First-hull correctness specializes to actual pure-product saturation.
Only exact Boolean access is assumed; heredity and unmarked leaves are proved
for the actual original products in `DyadicHulls`. -/
theorem first_saturated_eq_some_iff {k : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {letter : σ → TMat (k + 4)}
    (hL : ∀ z, IsPure (letter z)) (x : Fin (2 ^ L) → σ) (τ : ℝ)
    (test : DyadicNode L → Bool)
    (test_exact : ∀ u, test u = true ↔ Saturated letter x τ u)
    (a b : ℕ) (u : DyadicNode L) :
    first test a b = some u ↔ First (Saturated letter x τ) a b u :=
  first_eq_some_iff test test_exact (saturated_hereditary hL x τ)
    (not_saturated_leaf hL x τ) a b u

/-- Last-hull correctness for the exact saturation tests of actual pure
products in the unchanged original tree. -/
theorem last_saturated_eq_some_iff {k : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {letter : σ → TMat (k + 4)}
    (hL : ∀ z, IsPure (letter z)) (x : Fin (2 ^ L) → σ) (τ : ℝ)
    (test : DyadicNode L → Bool)
    (test_exact : ∀ u, test u = true ↔ Saturated letter x τ u)
    (a b : ℕ) (u : DyadicNode L) :
    last test a b = some u ↔ Last (Saturated letter x τ) a b u :=
  last_eq_some_iff test test_exact (saturated_hereditary hL x τ)
    (not_saturated_leaf hL x τ) a b u

end MonoidProduct.DyadicNode.WindowHullSearch
