import MonoidProduct.Dyck.M2.Algebra
import MonoidProduct.Dyck.Monoid.Peel

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Height-parametric lazy words and rank-one boundary semantics

The physical alphabet remains the original identity/up/down alphabet at every
height. Singleton maps and boundary predicates use the actual finite counter
states; no event or compressed-word oracle is introduced.
-/
namespace MonoidProduct.FixedHeight

/-- The common physical alphabet at every height. -/
abbrev LazyLetter := M2.LazyLetter

/-- A finite physical lazy word, independent of the counter height. -/
abbrev Word (n : ℕ) := Fin n → LazyLetter

/-- Interpret a physical identity, up, or down at height `k`. -/
def lazyLetter (k : ℕ) : LazyLetter → DyckNF k
  | none => 1
  | some b => dyckLetter k b

/-- The exact product of the physical lazy word at height `k`. -/
def lazyProduct (k n : ℕ) (x : Word n) : DyckNF k :=
  orderedProd fun i => lazyLetter k (x i)

/-- Zero testing at height `k` under the unchanged physical oracle. -/
def lazyZero (k n : ℕ) (x : Word n) : Bool := decide (lazyProduct k n x = DyckNF.zero)

/-- Height two is definitionally the already formalized lazy M₂ product. -/
theorem lazyProduct_two (n : ℕ) (x : Word n) : lazyProduct 2 n x = M2.lazyProduct n x := rfl

/-- Height two is definitionally the already formalized lazy M₂ zero predicate. -/
theorem lazyZero_two (n : ℕ) (x : Word n) : lazyZero 2 n x = M2.lazyZero n x := rfl

/-- The singleton partial translation from state `i` to state `j`. -/
def singleton {k : ℕ} (i j : Fin (k + 1)) : DyckNF k :=
  .live ⟨i.val, k - i.val, (j.val : ℤ) - i.val,
    by have := i.isLt; omega, by omega, by have := j.isLt; omega⟩

/-- A singleton map has exactly its stated input and output at every height. -/
theorem singleton_run {k : ℕ} (i j : Fin (k + 1)) (s : Option (Fin (k + 1))) :
    (singleton i j).toEnd.run s = if s = some i then some j else none := by
  cases s with
  | none => simp
  | some h =>
    have hl : (⟨i.val, k - i.val, (j.val : ℤ) - i.val,
        by have := i.isLt; omega, by omega, by have := j.isLt; omega⟩ : DyckTriple k).Lives h
        ↔ h = i := by
      simp only [DyckTriple.Lives]
      have := i.isLt
      constructor
      · intro hh; apply Fin.ext; omega
      · rintro rfl; omega
    by_cases hh : h = i
    · subst h
      rw [if_pos rfl]
      change (⟨i.val, k - i.val, (j.val : ℤ) - i.val,
        by have := i.isLt; omega, by omega, by have := j.isLt; omega⟩ : DyckTriple k).apply i = _
      obtain ⟨j', hj', hv⟩ := DyckTriple.apply_of_lives (hl.mpr rfl)
      rw [hj']
      apply congrArg some
      apply Fin.ext
      dsimp only at hv
      omega
    · rw [if_neg (fun he => hh (Option.some.inj he))]
      exact DyckTriple.apply_of_not_lives (fun he => hh (hl.mp he))

/-- A nonzero partial translation has a surviving trajectory. -/
theorem ne_zero_iff_live {k : ℕ} (p : DyckNF k) :
    p ≠ DyckNF.zero ↔ ∃ i j : Fin (k + 1), p.toEnd.run (some i) = some j := by
  cases p with
  | zero => simp
  | live t =>
    constructor
    · intro _
      obtain ⟨j, hj, _⟩ := DyckTriple.apply_of_lives t.lives_bot
      exact ⟨t.bot, j, hj⟩
    · intro _; simp

/-- A boundary is unrestricted or one specified live state. -/
abbrev Boundary (k : ℕ) := Option (Fin (k + 1))

/-- Membership in an unrestricted or singleton boundary. -/
def boundaryAllows {k : ℕ} (A : Boundary k) (i : Fin (k + 1)) : Prop :=
  A = none ∨ A = some i

/-- No surviving trajectory connects the two specified boundary sets. -/
def BoundaryReject {k : ℕ} (A B : Boundary k) (p : DyckNF k) : Prop :=
  ∀ i j : Fin (k + 1), boundaryAllows A i → boundaryAllows B j →
    p.toEnd.run (some i) ≠ some j

instance {k : ℕ} (A : Boundary k) (i : Fin (k + 1)) : Decidable (boundaryAllows A i) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance {k : ℕ} (A B : Boundary k) (p : DyckNF k) : Decidable (BoundaryReject A B p) :=
  inferInstanceAs (Decidable (∀ i j, boundaryAllows A i → boundaryAllows B j →
    p.toEnd.run (some i) ≠ some j))

/-- Boolean boundary rejection; there are `(k+2)^2` public boundary pairs. -/
def boundaryPredicate {k : ℕ} (A B : Boundary k) (p : DyckNF k) : Bool :=
  decide (BoundaryReject A B p)

/-- Unrestricted boundary rejection is exactly zero testing. -/
theorem boundaryPredicate_full {k : ℕ} (p : DyckNF k) :
    boundaryPredicate none none p = decide (p = DyckNF.zero) := by
  simp only [boundaryPredicate, decide_eq_decide]
  rw [← not_iff_not]
  simpa [BoundaryReject, boundaryAllows] using (ne_zero_iff_live p).symm

/-- Every live trajectory through a singleton passes through its forced states. -/
theorem rankOne_trajectory {k : ℕ} (p q : DyckNF k) (u v a b : Fin (k + 1)) :
    (p * singleton u v * q).toEnd.run (some a) = some b ↔
      p.toEnd.run (some a) = some u ∧ q.toEnd.run (some v) = some b := by
  simp only [DyckNF.toEnd_mul, ThenEnd.mul_run, singleton_run]
  split_ifs with h
  · simp [h]
  · simp [h]

private theorem boundaryReject_right_singleton {k : ℕ} (A : Boundary k)
    (u : Fin (k + 1)) (p : DyckNF k) :
    BoundaryReject A (some u) p ↔
      ∀ i, boundaryAllows A i → p.toEnd.run (some i) ≠ some u := by
  simp [BoundaryReject, boundaryAllows]

/-- The exact rank-one OR identity holds at every height. -/
theorem boundaryReject_rankOne {k : ℕ} (A B : Boundary k)
    (p q : DyckNF k) (u v : Fin (k + 1)) :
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

/-- Boolean boundary continuation across a certified singleton map. -/
theorem boundaryPredicate_rankOne {k : ℕ} (A B : Boundary k)
    (p q : DyckNF k) (u v : Fin (k + 1)) :
    boundaryPredicate A B (p * singleton u v * q) =
      (boundaryPredicate A (some u) p || boundaryPredicate (some v) B q) := by
  simp [boundaryPredicate, boundaryReject_rankOne]

/-- A nonzero singleton context records one exact entry of the partial map. -/
theorem singleton_context {k : ℕ} (p : DyckNF k) (i j : Fin (k + 1)) :
    singleton 0 i * p * singleton j 0 ≠ DyckNF.zero ↔
      p.toEnd.run (some i) = some j := by
  rw [ne_zero_iff_live]
  constructor
  · rintro ⟨a,b,h⟩
    have hr := (rankOne_trajectory (singleton 0 i * p) 1 j 0 a b)
    simp only [mul_one] at hr
    have hp := (hr.mp h).1
    simp only [DyckNF.toEnd_mul, ThenEnd.mul_run, singleton_run] at hp
    split_ifs at hp with ha
    · exact hp
    · simpa using hp
  · intro h
    refine ⟨0,0,?_⟩
    simp [DyckNF.toEnd_mul, ThenEnd.mul_run, singleton_run, h]

/-- Singleton-context zero tests record the complete partial action. -/
def zeroProfile {k : ℕ} (p : DyckNF k) (ij : Fin (k + 1) × Fin (k + 1)) : Bool :=
  decide (singleton 0 ij.1 * p * singleton ij.2 0 = DyckNF.zero)

/-- The finite family of singleton contexts determines the full monoid element. -/
theorem zeroProfile_injective (k : ℕ) : Function.Injective (zeroProfile (k := k)) := by
  intro p q hpq
  apply DyckNF.toEnd_injective
  apply ThenEnd.ext
  intro s
  cases s with
  | none => simp
  | some i =>
    have hentry (j : Fin (k + 1)) : p.toEnd.run (some i) = some j ↔
        q.toEnd.run (some i) = some j := by
      rw [← singleton_context p i j, ← singleton_context q i j]
      have h := congrFun hpq (i, j)
      exact not_congr (by simpa only [zeroProfile, decide_eq_decide] using h)
    cases hp : p.toEnd.run (some i) with
    | none =>
      cases hq : q.toEnd.run (some i) with
      | none => rfl
      | some j => exact False.elim (by simpa [hp] using (hentry j).2 hq)
    | some j => exact (hentry j).1 hp |>.symm

end MonoidProduct.FixedHeight
