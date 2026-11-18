/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Jones.QuotientProductRecovery

/-!
# The product from pieces with nonzero quotient products

`square-root-products-and-optimization.tex`, proof of `jt:bounded-count`: "Compute the quotient
product on each open piece between consecutive endpoints and on the two tails.  ... every
nonempty piece has a nonzero quotient product and lifts uniquely to `M`.  Empty pieces have
product `1 ∉ I`.  Multiply these lifted values and the queried endpoint letters in their physical
order."

For split positions `e₁ < ⋯ < e_r` in `[lo, n)`:

* `piece u v`: the lift of the quotient product of the window `[u, v)` (identity when empty).
* `assemble lo [e₁, …, e_r]`: `piece lo e₁ · x_{e₁} · piece (e₁+1) e₂ · x_{e₂} ⋯ x_{e_r} ·
  piece (e_r+1) n`, in physical order; each `x_e` is one exact letter read.
* `assemble_correct`: if every window of `[lo, n)` that avoids the split positions has nonzero
  quotient product, the output is the product of `[lo, n)` with error at most
  `(r + 1) (1/8)^(depth+1)`.
* `assemble_cost`: expected cost at most `(r + 1) C (depth + 1) √n + r` on every input and for
  every list of positions.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.QuotientSearch

open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

variable {S Q M : Type} [Fintype S] [DecidableEq S]
  [MonoidWithZero Q] [Fintype Q] [DecidableEq Q] [Nontrivial Q]
  [Monoid M] [Fintype M] [DecidableEq M]

/-- The lift of the quotient product of the window `[u, v)`; the identity when it is empty. -/
noncomputable def piece (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : BlockFamily (φ ∘ letter)) {n : ℕ} (u v depth : ℕ) : Preparation (Fin n) S M :=
  if h : u < v ∧ v ≤ n then (F.block ⟨u, v⟩ h.2 depth).relabel L.lift else Preparation.pure 1

/-- Pieces and split letters multiplied in physical order. -/
noncomputable def assemble (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : BlockFamily (φ ∘ letter)) {n : ℕ} (depth : ℕ) : ℕ → List ℕ → Preparation (Fin n) S M
  | lo, [] => piece φ L letter F lo n depth
  | lo, e :: E =>
    (piece φ L letter F lo e depth).bind fun A =>
      (if h : e < n then readLetter letter ⟨e, h⟩ else Preparation.pure 1).bind fun m =>
        (assemble φ L letter F depth (e + 1) E).relabel fun B => A * m * B

/-- Relabeling can only increase the probability of the image of a label. -/
private theorem piece_relabel_prob_ge {I O R : Type} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R]
    (P : Preparation I S O) (f : O → R) (x : I → S) (o : O) :
    P.prob x o ≤ (P.relabel f).prob x (f o) := by
  rw [relabel_prob]
  have h := Finset.single_le_sum
    (s := (Finset.univ : Finset O)) (a := o)
    (f := fun p => if f p = f o then P.prob x p else 0)
    (fun p _ => by split_ifs <;> first | exact P.prob_nonneg x p | exact le_rfl)
    (Finset.mem_univ o)
  simpa only [ite_true] using h

/-- A piece whose window is empty or has nonzero quotient product returns the window's actual
product with error at most `(1/8)^(depth+1)`. -/
private theorem piece_correct (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : BlockFamily (φ ∘ letter)) {n : ℕ} (depth : ℕ) (x : Fin n → S) (u v : ℕ)
    (hvn : v ≤ n) (hne : u < v → product (φ ∘ letter) x ⟨u, v⟩ ≠ 0) :
    1 - (1 / 8 : ℝ) ^ (depth + 1) ≤
      (piece φ L letter F u v depth).prob x (winProd letter x u v) := by
  rw [piece]
  split
  next h =>
    have hlift : L.lift (product (φ ∘ letter) x ⟨u, v⟩) = winProd letter x u v := by
      rw [← map_winProd φ letter x]
      apply L.correct
      rw [map_winProd φ letter x]
      exact hne h.1
    have hb := F.correct ⟨u, v⟩ h.2 depth x
    have hr := piece_relabel_prob_ge (F.block ⟨u, v⟩ h.2 depth) L.lift x
      (product (φ ∘ letter) x ⟨u, v⟩)
    rw [hlift] at hr
    exact hb.trans hr
  next h =>
    have hvu : v ≤ u := by omega
    have hone : winProd letter x u v = 1 := rangeProd_eq_one_of_le _ hvu
    rw [hone, pure_prob, ite_eq_left rfl]
    have : 0 ≤ (1 / 8 : ℝ) ^ (depth + 1) := by positivity
    linarith

/-- Every piece costs at most `C (depth + 1) √n`, on every input. -/
private theorem piece_cost (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : BlockFamily (φ ∘ letter)) {n : ℕ} (depth : ℕ) (x : Fin n → S) (u v : ℕ) :
    (piece φ L letter F u v depth).cost x ≤ F.coefficient * (depth + 1) * Real.sqrt n := by
  have hC := F.nonneg
  rw [piece]
  split
  next h =>
    have hb := F.cost ⟨u, v⟩ h.2 depth x
    have hs : Real.sqrt ((Window.length ⟨u, v⟩ : ℕ) : ℝ) ≤ Real.sqrt n :=
      Real.sqrt_le_sqrt (by
        exact_mod_cast (show Window.length ⟨u, v⟩ ≤ n by simp only [Window.length]; omega))
    exact hb.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  next h => change 0 ≤ _; positivity

/-- **Correctness of the assembly** for increasing split positions in `[lo, n)` whose avoiding
windows have nonzero quotient products. -/
theorem assemble_correct (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : BlockFamily (φ ∘ letter)) {n : ℕ} (depth : ℕ) (x : Fin n → S) (E : List ℕ) (lo : ℕ)
    (hsort : E.Pairwise (· < ·)) (hlo : ∀ e ∈ E, lo ≤ e) (hn : ∀ e ∈ E, e < n) (hlon : lo ≤ n)
    (hpiece : ∀ u v, lo ≤ u → u ≤ v → v ≤ n → (∀ e ∈ E, e < u ∨ v ≤ e) →
      product (φ ∘ letter) x ⟨u, v⟩ ≠ 0) :
    1 - (E.length + 1) * (1 / 8 : ℝ) ^ (depth + 1) ≤
      (assemble φ L letter F depth lo E).prob x (winProd letter x lo n) := by
  have heps : 0 ≤ (1 / 8 : ℝ) ^ (depth + 1) := by positivity
  induction E generalizing lo with
  | nil =>
    rw [assemble]
    have h := piece_correct φ L letter F depth x lo n le_rfl
      (fun _ => hpiece lo n le_rfl hlon le_rfl (by simp))
    simpa only [List.length_nil, Nat.cast_zero, zero_add, one_mul] using h
  | cons e E ih =>
    rw [List.pairwise_cons] at hsort
    have hle : lo ≤ e := hlo e (by simp)
    have hen : e < n := hn e (by simp)
    have hA := piece_correct φ L letter F depth x lo e hen.le (fun _ =>
      hpiece lo e le_rfl hle hen.le (by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact Or.inr le_rfl
        · exact Or.inr (hsort.1 a ha).le))
    have ih' := ih (e + 1) hsort.2 (fun a ha => hsort.1 a ha)
      (fun a ha => hn a (List.mem_cons_of_mem e ha)) hen (by
        intro u v hu huv hv hav
        exact hpiece u v (by omega) huv hv (by
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact Or.inl (by omega)
          · exact hav a ha))
    have hsplit : winProd letter x lo e * letter (x ⟨e, hen⟩) * winProd letter x (e + 1) n =
        winProd letter x lo n := by
      have h := rangeProd_succ_right (fun j => letter (x j)) hle
      rw [padAt_of_lt _ hen] at h
      unfold winProd
      rw [← h]
      exact rangeProd_split _ (by omega) hen
    rw [assemble]
    set ε : ℝ := (1 / 8 : ℝ) ^ (depth + 1)
    have hδ : 0 ≤ (E.length + 1 : ℝ) * ε := by positivity
    have hcont : 1 - (E.length + 1 : ℝ) * ε ≤
        ((if h : e < n then readLetter letter ⟨e, h⟩ else Preparation.pure 1).bind fun m =>
          (assemble φ L letter F depth (e + 1) E).relabel fun B =>
            winProd letter x lo e * m * B).prob x (winProd letter x lo n) := by
      rw [dite_eq_left hen]
      have hread := readLetter_correct letter ⟨e, hen⟩ x
      have hr := piece_relabel_prob_ge (assemble φ L letter F depth (e + 1) E)
        (fun B => winProd letter x lo e * letter (x ⟨e, hen⟩) * B) x
        (winProd letter x (e + 1) n)
      simp only [hsplit] at hr
      have h := ColoredInversion.bind_correct_of_label (readLetter letter ⟨e, hen⟩)
        (fun m => (assemble φ L letter F depth (e + 1) E).relabel fun B =>
          winProd letter x lo e * m * B) x (letter (x ⟨e, hen⟩)) (winProd letter x lo n)
        (ε := 0) hδ (by rw [hread]; norm_num) (ih'.trans hr)
      simpa only [sub_zero] using h
    have h := ColoredInversion.bind_correct_of_label (piece φ L letter F lo e depth)
      (fun A => (if h : e < n then readLetter letter ⟨e, h⟩ else Preparation.pure 1).bind
        fun m => (assemble φ L letter F depth (e + 1) E).relabel fun B => A * m * B) x
      (winProd letter x lo e) (winProd letter x lo n) hδ hA hcont
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- **Cost of the assembly** on every input and for every list of positions. -/
theorem assemble_cost (φ : M →* Q) (L : NonzeroLift φ) (letter : S → M)
    (F : BlockFamily (φ ∘ letter)) {n : ℕ} (depth : ℕ) (x : Fin n → S) (E : List ℕ) (lo : ℕ) :
    (assemble φ L letter F depth lo E).cost x ≤
      (E.length + 1) * (F.coefficient * (depth + 1) * Real.sqrt n) + E.length := by
  have hC := F.nonneg
  set K : ℝ := F.coefficient * (depth + 1) * Real.sqrt n
  have hK0 : 0 ≤ K := by positivity
  induction E generalizing lo with
  | nil =>
    rw [assemble]
    have h := piece_cost φ L letter F depth x lo n
    simpa only [List.length_nil, Nat.cast_zero, zero_add, one_mul, add_zero] using h
  | cons e E ih =>
    rw [assemble]
    have hread : ∀ e : ℕ, (if h : e < n then readLetter letter ⟨e, h⟩
        else (Preparation.pure 1 : Preparation (Fin n) S M)).cost x ≤ 1 := by
      intro e
      split
      next h => exact le_of_eq (readLetter_cost letter ⟨e, h⟩ x)
      next => change (0 : ℝ) ≤ 1; norm_num
    have hcont : ∀ A : M, ((if h : e < n then readLetter letter ⟨e, h⟩
        else Preparation.pure 1).bind fun m =>
          (assemble φ L letter F depth (e + 1) E).relabel fun B => A * m * B).cost x ≤
        1 + ((E.length + 1) * K + E.length) := fun A =>
      ColoredInversion.bind_cost_le _ _ x (hread e) (fun _ => ih (e + 1))
    have h := ColoredInversion.bind_cost_le _ _ x (piece_cost φ L letter F depth x lo e) hcont
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

end MonoidProduct.Jones.QuotientSearch
