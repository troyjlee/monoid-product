import MonoidProduct.Dyck.M2.EligibleGeometrySplit
import Mathlib.Data.List.Range

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Signed rank-one resets and the sixteen boundary predicates

A boundary is either all three live heights or one specified height. Each
signed equal-pair reset has rank one, so every boundary-rejection predicate
splits into the Boolean OR of its strict-prefix and strict-suffix predicates.
-/
namespace MonoidProduct.M2

/-- A boundary is unrestricted (`none`) or a singleton live height. -/
abbrev Boundary := Option (Fin 3)

/-- Membership in one of the four allowed boundary sets. -/
def boundaryAllows (A : Boundary) (i : Fin 3) : Prop := A = none ∨ A = some i

/-- No live trajectory of `p` connects the two boundary sets. -/
def BoundaryReject (A B : Boundary) (p : DyckNF 2) : Prop :=
  ∀ i j : Fin 3, boundaryAllows A i → boundaryAllows B j →
    p.toEnd.run (some i) ≠ some j

instance (A : Boundary) (i : Fin 3) : Decidable (boundaryAllows A i) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (A B : Boundary) (p : DyckNF 2) : Decidable (BoundaryReject A B p) :=
  inferInstanceAs (Decidable (∀ i j : Fin 3, boundaryAllows A i → boundaryAllows B j →
    p.toEnd.run (some i) ≠ some j))

/-- The paper's sixteen Boolean predicates, true exactly when no allowed trajectory exists. -/
def boundaryPredicate (A B : Boundary) (p : DyckNF 2) : Bool :=
  decide (BoundaryReject A B p)

/-- The unrestricted boundary predicate is exactly the zero-product predicate. -/
theorem boundaryPredicate_full : ∀ p : DyckNF 2,
    boundaryPredicate none none p = decide (p = DyckNF.zero) := by decide

/-- Empty words have a public constant boundary predicate. -/
theorem boundaryPredicate_empty : ∀ A B : Boundary,
    boundaryPredicate A B 1 = decide (¬ ∃ i, boundaryAllows A i ∧ boundaryAllows B i) := by
  decide

/-- The singleton transformation has exactly one surviving input and output. -/
theorem singleton_run : ∀ (u v : Fin 3) (s : Option (Fin 3)),
    (singleton u v).toEnd.run s = if s = some u then some v else none := by decide

/-- The input height forced by a signed reset: `++` requires zero, `--` requires two. -/
def resetInput (b : Bool) : Fin 3 := if b then 2 else 0

/-- The output height forced by a signed reset: `++` yields two, `--` yields zero. -/
def resetOutput (b : Bool) : Fin 3 := if b then 0 else 2

/-- Two equal active letters implement the corresponding rank-one partial map. -/
theorem equal_pair_rankOne : ∀ b : Bool,
    lazyLetter (some b) * lazyLetter (some b) = singleton (resetInput b) (resetOutput b) := by
  decide

/-- Every surviving trajectory through a rank-one reset must pass through its forced heights. -/
theorem rankOne_trajectory (p q : DyckNF 2) (u v a b : Fin 3) :
    (p * singleton u v * q).toEnd.run (some a) = some b ↔
      p.toEnd.run (some a) = some u ∧ q.toEnd.run (some v) = some b := by
  simp only [DyckNF.toEnd_mul, ThenEnd.mul_run, singleton_run]
  split_ifs with h
  · simp [h]
  · simp [h]

private theorem boundaryReject_right_singleton (A : Boundary) (u : Fin 3) (p : DyckNF 2) :
    BoundaryReject A (some u) p ↔
      ∀ i, boundaryAllows A i → p.toEnd.run (some i) ≠ some u := by
  simp [BoundaryReject, boundaryAllows]

/-- Exact rank-one OR decomposition for every one of the sixteen boundary predicates. -/
theorem boundaryReject_rankOne (A B : Boundary) (p q : DyckNF 2) (u v : Fin 3) :
    BoundaryReject A B (p * singleton u v * q) ↔
      BoundaryReject A (some u) p ∨ BoundaryReject (some v) B q := by
  classical
  constructor
  · intro h
    by_cases hp : BoundaryReject A (some u) p
    · exact Or.inl hp
    · right
      have hpex : ∃ a, boundaryAllows A a ∧ p.toEnd.run (some a) = some u := by
        simpa only [boundaryReject_right_singleton, not_forall, not_imp, not_not, exists_prop]
          using hp
      obtain ⟨a, ha, hpa⟩ := hpex
      intro c b hc hb hqb
      have hcv : c = v := by simpa [boundaryAllows, eq_comm] using hc
      subst c
      exact h a b ha hb ((rankOne_trajectory p q u v a b).mpr ⟨hpa, hqb⟩)
  · rintro (hp | hq) a b ha hb hprod
    · exact hp a u ha (by simp [boundaryAllows])
        ((rankOne_trajectory p q u v a b).mp hprod).1
    · exact hq v b (by simp [boundaryAllows]) hb
        ((rankOne_trajectory p q u v a b).mp hprod).2

/-- Boolean form of the exact boundary-conditioned continuation rule. -/
theorem boundaryPredicate_rankOne (A B : Boundary) (p q : DyckNF 2) (u v : Fin 3) :
    boundaryPredicate A B (p * singleton u v * q) =
      (boundaryPredicate A (some u) p || boundaryPredicate (some v) B q) := by
  simp [boundaryPredicate, boundaryReject_rankOne]

/-- Ordered product of the original physical coordinates in a half-open window. -/
def windowProduct (x : ℕ → LazyLetter) (J : Window) : DyckNF 2 :=
  ((List.range' J.lo J.length).map fun i => lazyLetter (x i)).prod

/-- A physical cut factors the ordered product without changing the coordinate oracle. -/
theorem windowProduct_cut (x : ℕ → LazyLetter) (J : Window) (c : ℕ)
    (hlo : J.lo ≤ c) (hhi : c ≤ J.hi) :
    windowProduct x J = windowProduct x ⟨J.lo, c⟩ * windowProduct x ⟨c, J.hi⟩ := by
  unfold windowProduct Window.length
  have hlen : J.hi - J.lo = (c - J.lo) + (J.hi - c) := by omega
  have hstart : J.lo + (c - J.lo) = c := by omega
  rw [hlen, ← List.range'_append_1, hstart, List.map_append, List.prod_append]

/-- The product of an idle physical interval is the identity. -/
theorem windowProduct_idle {x : ℕ → LazyLetter} {J : Window}
    (h : ∀ i ∈ J.positions, x i = none) : windowProduct x J = 1 := by
  apply List.prod_eq_one
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  have hi' : i ∈ J.positions := by
    simp only [List.mem_range', Window.length] at hi
    obtain ⟨k, hk, rfl⟩ := hi
    exact mem_positions.mpr ⟨by omega, by omega⟩
  simp [h i hi', lazyLetter]

/-- A one-coordinate physical interval evaluates its actual source letter. -/
theorem windowProduct_singleton (x : ℕ → LazyLetter) (i : ℕ) :
    windowProduct x ⟨i, i + 1⟩ = lazyLetter (x i) := by
  simp [windowProduct, Window.length, List.range'_succ]

/-- A signed physical reset includes idle gap positions but has the same rank-one action. -/
theorem windowProduct_signed_reset {x : ℕ → LazyLetter} {i j : ℕ} {b : Bool}
    (hp : ConsecutiveActive x i j) (hi : x i = some b) (hj : x j = some b) :
    windowProduct x ⟨i, j + 1⟩ = singleton (resetInput b) (resetOutput b) := by
  have hij := hp.1
  rw [windowProduct_cut x ⟨i, j + 1⟩ (i + 1) (by simp) (by dsimp; omega),
    windowProduct_singleton]
  rw [windowProduct_cut x ⟨i + 1, j + 1⟩ j (by dsimp; omega) (by simp),
    windowProduct_singleton]
  have hgap : windowProduct x ⟨i + 1, j⟩ = 1 := by
    apply windowProduct_idle
    intro t ht
    have ht' := mem_positions.mp ht
    exact hp.2.2.2 t (by dsimp at ht'; omega) ht'.2
  rw [hgap, one_mul, hi, hj, equal_pair_rankOne]

/-- The strict-prefix child of a reset omits its left endpoint. -/
def Window.beforeReset (J : Window) (i : ℕ) : Window := ⟨J.lo, i⟩

/-- The strict-suffix child of a reset omits its right endpoint. -/
def Window.afterReset (J : Window) (j : ℕ) : Window := ⟨j + 1, J.hi⟩

/-- Physical factorization around a signed reset, with both endpoints removed from children. -/
theorem windowProduct_reset_factorization {x : ℕ → LazyLetter} {J : Window} {i j : ℕ}
    {b : Bool} (hiJ : i ∈ J.positions) (hjJ : j ∈ J.positions)
    (hp : ConsecutiveActive x i j) (hi : x i = some b) (hj : x j = some b) :
    windowProduct x J = windowProduct x (J.beforeReset i) *
      singleton (resetInput b) (resetOutput b) * windowProduct x (J.afterReset j) := by
  have hij := hp.1
  obtain ⟨hlo, hhi⟩ := mem_positions.mp hiJ
  obtain ⟨hlo', hhi'⟩ := mem_positions.mp hjJ
  rw [windowProduct_cut x J i hlo (by omega)]
  rw [windowProduct_cut x ⟨i, J.hi⟩ (j + 1) (by dsimp; omega) (by dsimp; omega)]
  rw [windowProduct_signed_reset hp hi hj]
  exact (mul_assoc _ _ _).symm

/-- The sixteen boundary predicates split exactly across any verified signed physical reset. -/
theorem boundaryPredicate_physical_reset {x : ℕ → LazyLetter} {J : Window} {i j : ℕ}
    {b : Bool} (A B : Boundary) (hiJ : i ∈ J.positions) (hjJ : j ∈ J.positions)
    (hp : ConsecutiveActive x i j) (hi : x i = some b) (hj : x j = some b) :
    boundaryPredicate A B (windowProduct x J) =
      (boundaryPredicate A (some (resetInput b)) (windowProduct x (J.beforeReset i)) ||
        boundaryPredicate (some (resetOutput b)) B (windowProduct x (J.afterReset j))) := by
  rw [windowProduct_reset_factorization hiJ hjJ hp hi hj, boundaryPredicate_rankOne]

/-- A window's physical list product is its finite-coordinate lazy product. -/
theorem windowProduct_eq_lazyProduct (x : ℕ → LazyLetter) (J : Window) :
    windowProduct x J = lazyProduct J.length (fun i => x (J.lo + i.val)) := by
  unfold windowProduct lazyProduct
  rw [orderedProd_eq_prod_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp

end MonoidProduct.M2
