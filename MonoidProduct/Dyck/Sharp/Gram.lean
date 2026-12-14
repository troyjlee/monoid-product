import MonoidProduct.Dyck.Sharp.Machine

set_option linter.style.header false

/-!
# Correctness of the simultaneous walk

The inner product of two continuation vectors splits according to the
first sign. Each transition is applied independently to its own index
of the Gram matrix, using additivity on the nonnegative integers.
-/

namespace MonoidProduct.DyckSharp.Certificate.Machine

variable {α : Type} (M : Machine α)

private theorem row_sum {ι : Type} [Fintype ι] (z : ℤ) (a : α) (t : Bool)
    (f : α → ι → ℕ) :
    M.row z a t (fun i => ∑ x, f i x) = ∑ x, M.row z a t (fun i => f i x) := by
  let h : (α → ℕ) →+ ℕ :=
    ⟨⟨M.row z a t, M.row_zero z a t⟩, M.add z a t⟩
  have eq : (fun i => ∑ x, f i x) = ∑ x, fun i => f i x :=
    funext fun i => (Finset.sum_apply i Finset.univ (fun x i => f i x)).symm
  rw [eq]
  exact map_sum h _ _

private theorem row_scale (z : ℤ) (a : α) (t : Bool) (f : α → ℕ) (k : ℕ) :
    M.row z a t (fun i => k * f i) = k * M.row z a t f := by
  induction k with
  | zero => simp only [Nat.zero_mul, row_zero]
  | succ k ih =>
    simp only [Nat.succ_mul]
    exact (M.add z a t (fun i => k * f i) f).trans (congrArg (· + M.row z a t f) ih)

private theorem pair_sum {n : ℕ} (z : ℤ) (a b : α) (t : Bool) :
    M.pair (fun w i j => ∑ x, M.run n w i x * M.run n w j x) z a b t =
      ∑ x : Word n, M.run (n+1) z a (Fin.cons t x) * M.run (n+1) z b (Fin.cons t x) := by
  simp only [pair, row_sum, run_cons, row_scale]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm]
  exact (congrArg (M.row z a t) (funext fun i => mul_comm _ _)).trans (M.row_scale _ _ _ _ _)

private theorem tab_eq (f : ℤ → α → α → ℕ) (z : ℤ) (a b : α)
    (h : ¬ (0 ≤ z ∧ z ≤ 9) → f z a b = 0) : tab f z a b = f z a b := by
  unfold tab
  split <;> try rfl
  apply Eq.symm
  apply h
  rintro ⟨h₁, h₂⟩
  interval_cases z <;> contradiction

private theorem gram_succ (n : ℕ) (z : ℤ) (a b : α) :
    M.gram (n+1) z a b =
      M.pair (M.gram n) z a b false + M.pair (M.gram n) z a b true := by
  change tab (fun z a b => M.pair (M.gram n) z a b false +
    M.pair (M.gram n) z a b true) z a b = _
  exact tab_eq _ _ _ _ (fun h => by simp [pair, M.outside _ _ _ _ h])

/-- Every table entry is the exact inner product of the two indicated word vectors. -/
theorem gram_eq (n : ℕ) (z : ℤ) (a b : α) :
    M.gram n z a b = ∑ x, M.run n z a x * M.run n z b x := by
  induction n generalizing z a b with
  | zero =>
    rw [Fintype.sum_unique]
    rfl
  | succ n ih =>
    have he : M.gram n = fun w i j => ∑ x, M.run n w i x * M.run n w j x :=
      funext fun w => funext fun i => funext fun j => ih w i j
    rw [gram_succ, he, pair_sum, pair_sum, add_comm,
      ← (Fin.consEquiv (n := n) (fun _ => Bool)).sum_comp
        (fun x => M.run (n+1) z a x * M.run (n+1) z b x),
      Fintype.sum_prod_type, Fintype.sum_bool]
    rfl

/-- On the diagonal the integer table gives squared norm after extending scalars. -/
theorem gram_norm (n : ℕ) (z : ℤ) (a : α) :
    normSq (fun x => (M.run n z a x : ℝ)) = M.gram n z a a := by
  rw [gram_eq]
  simp [normSq, sq]

end MonoidProduct.DyckSharp.Certificate.Machine
