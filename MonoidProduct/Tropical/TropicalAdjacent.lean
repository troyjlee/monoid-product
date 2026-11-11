import MonoidProduct.Tropical.PurePaths
set_option linter.style.header false

/-!
# Adjacent-cross reduction for finite sequences of tropical values

Weak self-saturation at a finite threshold forces every relevant row and
column entry to be finite. In the absence of a positive adjacent cross,
rows are nondecreasing, so no nonadjacent ordered cross can be positive.
The index type is `Fin n`; the coordinate type need not be finite.
-/

namespace MonoidProduct.Tropical.Adjacent

variable {n : ℕ} {T : Type*}

/-- A positive cross between two distinct records in their physical order. -/
def HasCross (r c : Fin n → T → Trop) (τ : ℝ) : Prop :=
  ∃ i j t, i < j ∧ (τ : Trop) < r i t + c j t

/-- A positive cross between immediately consecutive records. -/
def HasAdjacentCross (r c : Fin n → T → Trop) (τ : ℝ) : Prop :=
  ∃ i j t, i.val + 1 = j.val ∧ (τ : Trop) < r i t + c j t

/-- A finite self-saturation threshold excludes missing row or column values.
This derives the finiteness needed for cancellation rather than assuming it. -/
theorem self_finite {r c : Fin n → T → Trop} {τ : ℝ}
    (hself : ∀ i t, (τ : Trop) ≤ r i t + c i t) (i : Fin n) (t : T) :
    r i t ≠ ⊥ ∧ c i t ≠ ⊥ :=
  WithBot.add_ne_bot.mp (ne_bot_of_le_ne_bot WithBot.coe_ne_bot (hself i t))

/-- If every adjacent cross is below the threshold, weak self-saturation
makes the row values nondecreasing along the finite record sequence. -/
theorem row_monotone_of_no_adjacent {r c : Fin n → T → Trop} {τ : ℝ}
    (hself : ∀ i t, (τ : Trop) ≤ r i t + c i t)
    (hadj : ∀ i j, i.val + 1 = j.val → ∀ t, r i t + c j t ≤ (τ : Trop))
    (t : T) : Monotone (fun i => r i t) := by
  cases n with
  | zero =>
      intro i
      exact i.elim0
  | succ n =>
      rw [Fin.monotone_iff_le_succ]
      intro i
      apply (WithBot.add_le_add_iff_right (self_finite hself i.succ t).2).mp
      exact (hadj i.castSucc i.succ rfl t).trans (hself i.succ t)

/-- Every ordered cross is below threshold when all adjacent crosses are,
under weak self-saturation. Missing entries cause no undefined subtraction. -/
theorem cross_le_of_no_adjacent {r c : Fin n → T → Trop} {τ : ℝ}
    (hself : ∀ i t, (τ : Trop) ≤ r i t + c i t)
    (hadj : ∀ i j, i.val + 1 = j.val → ∀ t, r i t + c j t ≤ (τ : Trop))
    {i j : Fin n} (hij : i < j) (t : T) : r i t + c j t ≤ (τ : Trop) := by
  let prev : Fin n := ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
  have hpos : 0 < j.val := lt_of_le_of_lt (Nat.zero_le i.val) hij
  have hprev : prev.val + 1 = j.val := by dsimp [prev]; omega
  have hiprev : i ≤ prev := by change i.val ≤ j.val - 1; omega
  exact (add_le_add (row_monotone_of_no_adjacent hself hadj t hiprev) le_rfl).trans
    (hadj prev j hprev t)

/-- The tropical adjacent-cross reduction, including empty and singleton
sequences. No finiteness or nonemptiness assumption on coordinates is needed. -/
theorem hasCross_iff_hasAdjacentCross {r c : Fin n → T → Trop} {τ : ℝ}
    (hself : ∀ i t, (τ : Trop) ≤ r i t + c i t) :
    HasCross r c τ ↔ HasAdjacentCross r c τ := by
  constructor
  · rintro ⟨i, j, t, hij, hgt⟩
    by_contra hnone
    have hadj : ∀ a b, a.val + 1 = b.val → ∀ u, r a u + c b u ≤ (τ : Trop) := by
      intro a b hab u
      exact le_of_not_gt fun h => hnone ⟨a, b, u, hab, h⟩
    exact (not_lt_of_ge (cross_le_of_no_adjacent hself hadj hij t)) hgt
  · rintro ⟨i, j, t, hnext, hgt⟩
    exact ⟨i, j, t, by change i.val < j.val; omega, hgt⟩

/-- Arbitrary internal vertex flags can accompany the exact replacement of
all ordered crosses by adjacent crosses. -/
theorem internal_or_cross_iff {r c : Fin n → T → Trop} {τ : ℝ}
    (hself : ∀ i t, (τ : Trop) ≤ r i t + c i t) (internal : Prop) :
    (internal ∨ HasCross r c τ) ↔ (internal ∨ HasAdjacentCross r c τ) := by
  rw [hasCross_iff_hasAdjacentCross hself]

end MonoidProduct.Tropical.Adjacent
