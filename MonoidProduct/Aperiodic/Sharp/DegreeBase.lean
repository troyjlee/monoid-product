import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Degree on finite products

A rational function has degree at most `d` when it is a sum of terms,
each of which depends on at most `d` coordinates. This definition allows
arbitrary alphabets and is stable under multiplication with additive degrees.
-/

namespace MonoidProduct.Sharp

/-- Functions expressible as sums of terms on at most `d` coordinates. -/
inductive Degree {ι V : Type} (d : ℕ) : ((ι → V) → ℚ) → Prop
  /-- A function determined by an explicitly bounded set of coordinates. -/
  | localize (f : (ι → V) → ℚ) (s : Finset ι) (hs : s.card ≤ d)
      (h : ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y) : Degree d f
  /-- The sum of two functions with the same degree bound. -/
  | add {f g : (ι → V) → ℚ} (hf : Degree d f) (hg : Degree d g) :
      Degree d (fun x => f x + g x)

namespace Degree

variable {ι V : Type} {d e : ℕ} {f g : (ι → V) → ℚ}

/-- Any larger bound also certifies the degree. -/
theorem mono (hf : Degree d f) (hd : d ≤ e) : Degree e f := by
  induction hf with
  | localize f s hs h => exact .localize f s (hs.trans hd) h
  | add _ _ ih ig => exact ih.add ig

/-- Constants admit every natural degree bound, including zero. -/
theorem const (c : ℚ) : Degree d (fun _ : ι → V => c) :=
  .localize _ ∅ (by simp) (fun _ _ _ => rfl)

/-- Multiplying functions adds their degree bounds. -/
theorem mul (hf : Degree d f) (hg : Degree e g) :
    Degree (d + e) (fun x => f x * g x) := by
  classical
  induction hf with
  | localize f s hs h =>
    induction hg with
    | localize g t ht k =>
      refine .localize _ (s ∪ t) ((Finset.card_union_le _ _).trans (Nat.add_le_add hs ht)) ?_
      intro x y hxy
      rw [h x y (fun i hi => hxy i (Finset.mem_union_left _ hi)),
        k x y (fun i hi => hxy i (Finset.mem_union_right _ hi))]
    | add _ _ ih ig =>
      simp only [mul_add]
      exact ih.add ig
  | add _ _ ih ig =>
    simp only [add_mul]
    exact ih.add ig

/-- Any fixed finite sum preserves a uniform degree bound. -/
theorem sum {β : Type} (s : Finset β) (u : β → (ι → V) → ℚ)
    (hu : ∀ i ∈ s, Degree d (u i)) : Degree d (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (d := d) (ι := ι) (V := V) 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => hu _ (Finset.mem_insert_of_mem hi)))

end Degree

end MonoidProduct.Sharp
