import MonoidProduct.Tropical.LongProduct.Blocks
import MonoidProduct.Tropical.LongProduct.DirectSum
set_option linter.style.header false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Clock separation for independent max-plus products

The clock is chosen before the input is known. Finiteness lets us choose
it large enough for every possible prefix simultaneously. This avoids
arithmetic estimates on the magnitudes of the matrix entries.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open Finset
open scoped Classical

variable {s r t k : ℕ} {X Y C I V : Type}

/-- Embedding a matrix in a larger internal block loses no information. -/
lemma internal_injective (s t : ℕ) : Function.Injective (internal (r := r) s t) := by
  intro A B h
  ext i j
  have e := congrArg (fun R : UTrop (s + (r + t)) => R.val (mid s t i) (mid s t j)) h
  simpa [internal, mid] using e

private lemma shift_cancel (p : ℝ) (v : Trop) : (↑p : Trop) + v + ↑(-p) = v := by
  rw [add_comm _ v, add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, add_zero]

private lemma sup_shift (u v z : Trop) : u ⊔ v + z = (u + z) ⊔ (v + z) := by
  rcases le_total u v with h | h
  · rw [sup_eq_right.mpr h, sup_eq_right.mpr (add_le_add_left h _)]
  · rw [sup_eq_left.mpr h, sup_eq_left.mpr (add_le_add_left h _)]

private lemma sup_translate {α : Type} [Fintype α] [Nonempty α] (f : α → Trop) (z : Trop) :
    (univ.sup f) + z = univ.sup fun i => f i + z := by
  obtain ⟨i, hi, he⟩ := exists_mem_eq_sup univ univ_nonempty f
  apply le_antisymm
  · rw [he]
    exact Finset.le_sup (f := fun j => f j + z) hi
  · exact Finset.sup_le fun j hj => add_le_add (Finset.le_sup hj) le_rfl

/-- For a fixed finite family of prefixes and next words, one public offset
bounds all paths which entered the internal states in an earlier packet. -/
theorem public_clock [Finite X] (M : X → UTrop (s + (r + t))) (A : X → UTrop r)
    (b : ℝ) : ∃ p : ℝ, ∀ x i u v,
    (M x).val (src r t i) (mid s t u) + (A x).val u v + ↑(-p) ≤ (↑b : Trop) := by
  let score (w : X × Fin s × Fin r × Fin r) :=
    (M w.1).val (src r t w.2.1) (mid s t w.2.2.1) + (A w.1).val w.2.2.1 w.2.2.2
  obtain ⟨B, hB⟩ := (Set.finite_range fun w => (score w).unbotD 0).bddAbove
  refine ⟨B - b, fun x i u v => ?_⟩
  have h : score (x,i,u,v) ≤ (↑B : Trop) :=
    (WithBot.le_coe_unbotD _ 0).trans (WithBot.coe_le_coe.mpr (hB ⟨(x,i,u,v), rfl⟩))
  refine (add_le_add h (le_refl (↑(-(B - b)) : Trop))).trans ?_
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  linarith

/-- The public offset of `public_clock` can be taken to be an integer. -/
theorem public_clock_int [Finite X] (M : X → UTrop (s + (r + t))) (A : X → UTrop r)
    (b : ℝ) : ∃ p : ℝ, (∃ z : ℤ, p = z) ∧ ∀ x i u v,
    (M x).val (src r t i) (mid s t u) + (A x).val u v + ↑(-p) ≤ (↑b : Trop) := by
  obtain ⟨p, hp⟩ := public_clock M A b
  refine ⟨(⌈p⌉ : ℤ), ⟨_, rfl⟩, fun x i u v => le_trans ?_ (hp x i u v)⟩
  exact add_le_add le_rfl (WithBot.coe_le_coe.mpr (neg_le_neg (Int.le_ceil p)))

/-- Clipping at the decoding floor, a fresh packet contributes precisely
its requested cells and cannot improve any of the other cells. -/
theorem packet_update (M : UTrop (s + (r + t))) (A : UTrop r)
    (en : Fin s → Prop) (ex : Fin t → Prop) (a : Fin r) (z : Fin t → Fin r)
    (p b : ℝ) (i : Fin s) (j : Fin t)
    (hs : ∀ i', M.val (src r t i) (src r t i') = tone s i i')
    (hp : ∀ u v, M.val (src r t i) (mid s t u) + A.val u v + ↑(-p) ≤ (↑b : Trop)) :
    (↑b : Trop) ⊔
      (M * opening t en a p * internal s t A * closing s ex z p).val
        (src r t i) (dst s r j) =
      (↑b : Trop) ⊔ M.val (src r t i) (dst s r j) ⊔
        (if en i ∧ ex j then A.val a (z j) else ⊥) := by
  have : Nonempty (Fin r) := ⟨a⟩
  rw [close_out, internal_out, open_out]
  by_cases hj : ex j
  · simp only [hj, and_true, ↓reduceIte, internal_core, sup_translate]
    let f (u : Fin r) :=
      (M * opening t en a p).val (src r t i) (mid s t u) + A.val u (z j) + ↑(-p)
    have hval (u : Fin r) :
        f u = (if en i ∧ u = a then A.val u (z j) else ⊥) ⊔
          (M.val (src r t i) (mid s t u) + A.val u (z j) + ↑(-p)) := by
      unfold f
      rw [open_core M i en a p u hs, sup_shift, sup_shift]
      split <;> simp [shift_cancel]
    apply le_antisymm
    · refine sup_le (le_sup_of_le_left le_sup_left) (sup_le ?_
        (le_sup_of_le_left le_sup_right))
      apply Finset.sup_le
      intro u _
      change f u ≤ _
      rw [hval]
      refine sup_le ?_ ((hp u (z j)).trans (le_sup_of_le_left le_sup_left))
      split
      · next hu => simp [hu.1, hu.2]
      · exact bot_le
    · refine sup_le (sup_le le_sup_left (le_sup_of_le_right le_sup_right)) ?_
      by_cases hi : en i
      · refine le_sup_of_le_right (le_sup_of_le_left (le_trans ?_
          (Finset.le_sup (f := f) (mem_univ a))))
        rw [hval]
        simp [hi]
      · simp [hi]
  · simp [hj]

/-- A word with a fixed layout whose letters depend on a finite input. -/
abbrev Program (X : Type) (k : ℕ) := List (X → UTrop k)

/-- Evaluation is the library's ordered multiplication of the actual letters. -/
def run (w : Program X k) (x : X) : UTrop k := (w.map fun l => l x).prod

/-- Concatenating programs multiplies their numerical outputs in order. -/
@[simp] lemma run_append (w v : Program X k) (x : X) :
    run (w ++ v) x = run w x * run v x := by simp [run]

/-- Place the program between two public letters. -/
def packet (w : Program X r) (en : Fin s → Prop) (ex : Fin t → Prop)
    (a : Fin r) (z : Fin t → Fin r) (p : ℝ) : Program X (s + (r + t)) :=
  (fun _ => opening t en a p) ::
    (w.map fun l x => internal s t (l x)) ++ [fun _ => closing s ex z p]

/-- Evaluating a packet gives its opening, internal product and closing. -/
lemma run_packet (w : Program X r) (en : Fin s → Prop) (ex : Fin t → Prop)
    (a : Fin r) (z : Fin t → Fin r) (p : ℝ) (x : X) :
    run (packet w en ex a z p) x =
      opening t en a p * internal s t (run w x) * closing s ex z p := by
  simp [run, packet, map_list_prod, Function.comp_def, mul_assoc]

end MonoidProduct.Tropical.LongProduct
