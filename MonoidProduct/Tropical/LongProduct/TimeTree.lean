import MonoidProduct.Tropical.LongProduct.Halves
import MonoidProduct.Tropical.LongProduct.Packet
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# A balanced product tree with one candidate per time slot

There are no middle states in a two-block width split. The leaves of the
time tree then suffice as the items in a batch.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open Finset

variable {X I σ : Type} {p q k h : ℕ}

/-- The slots of a complete binary tree of height h. -/
def Slot : ℕ → Type
  | 0 => Unit
  | h + 1 => Slot h ⊕ Slot h

instance Slot.fintype : (h : ℕ) → Fintype (Slot h)
  | 0 => inferInstanceAs (Fintype Unit)
  | h + 1 =>
    letI := Slot.fintype h
    inferInstanceAs (Fintype (Slot h ⊕ Slot h))

instance Slot.decEq : (h : ℕ) → DecidableEq (Slot h)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | h + 1 =>
    letI := Slot.decEq h
    inferInstanceAs (DecidableEq (Slot h ⊕ Slot h))

/-- A complete binary time tree has two to the height many slots. -/
lemma card_slot (h : ℕ) : Fintype.card (Slot h) = 2 ^ h := by
  induction h with
  | zero => change Fintype.card Unit = _; simp
  | succ h ih =>
    change Fintype.card (Slot h ⊕ Slot h) = _
    rw [Fintype.card_sum, ih, pow_succ]
    ring

/-- A product oracle where each leaf uses one public input address. -/
def LocalTree (read : X → I → σ) (W : X → Slot h → UTrop k) : Prop :=
  ∀ j, ∃ i, ∀ x y, read x i = read y i → W x j = W y j

/-- The product of a complete time tree. -/
def node : (h : ℕ) → (Slot h → UTrop k) → UTrop k
  | 0, w => w ()
  | h + 1, w => node h (fun j => w (Sum.inl j)) * node h (fun j => w (Sum.inr j))

/-- A monoid homomorphism commutes with evaluating a time tree. -/
lemma node_map {l : ℕ} (f : UTrop k →* UTrop l) (h : ℕ) (w : Slot h → UTrop k) :
    node h (fun j => f (w j)) = f (node h w) := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [node, ih, map_mul]

/-- Every nonempty physical oracle can be padded to a complete tree.
Positions beyond the end of the input are public identities. -/
theorem tree_of_program [Nonempty I] (read : X → I → σ)
    (h : ℕ) (w : Program X k) (hl : w.length ≤ 2 ^ h)
    (hw : ∀ l ∈ w, ∃ i, ∀ x y, read x i = read y i → l x = l y) :
    ∃ W : X → Slot h → UTrop k, LocalTree read W ∧ ∀ x, node h (W x) = run w x := by
  induction h generalizing w with
  | zero =>
    obtain ⟨i⟩ := ‹Nonempty I›
    cases w with
    | nil => exact ⟨fun _ _ => 1, fun _ => ⟨i, fun _ _ _ => rfl⟩, by simp [node, run]⟩
    | cons l L =>
      have : L = [] := by simpa using hl
      subst L
      exact ⟨fun x _ => l x, fun _ => hw l (by simp), by simp [node, run]⟩
  | succ h ih =>
    rw [pow_succ] at hl
    obtain ⟨A, hA, ha⟩ := ih (w.take (2 ^ h)) (by simp)
      (fun l hl => hw l (List.mem_of_mem_take hl))
    obtain ⟨B, hB, hb⟩ := ih (w.drop (2 ^ h)) (by rw [List.length_drop]; omega)
      (fun l hl => hw l (List.mem_of_mem_drop hl))
    refine ⟨fun x => Sum.elim (A x) (B x), ?_, ?_⟩
    · rintro (i | j)
      · exact hA i
      · exact hB j
    · intro x
      change node h (A x) * node h (B x) = _
      rw [ha, hb, ← run_append, List.take_append_drop]

/-- The two pieces of information learned at each time cut. -/
def boundary (u : Fin p → Trop) (v : Fin q → Trop)
    (h : ℕ) (w : Slot (h + 1) → UTrop (p + q)) :=
  (advance u (leftBlock p q (node h (fun i => w (Sum.inl i)))),
   retreat v (rightBlock p q (node h (fun j => w (Sum.inr j)))))

/-- The value of a specified crossing leaf, with the inherited contexts. -/
def candidate : (h : ℕ) → (Fin p → Trop) → (Fin q → Trop) →
    (Slot h → UTrop (p + q)) → Slot h → Trop
  | 0, u, v, w, _ => scalar u (across p q (w ())) v
  | h + 1, u, v, w, i => Sum.elim
    (candidate h u (boundary u v h w).2 (fun i => w (Sum.inl i)))
    (candidate h (boundary u v h w).1 v (fun j => w (Sum.inr j))) i

/-- Maximize over a sum type by taking the maximum of two separate answers. -/
lemma sup_sum {α β : Type} [Fintype α] [Fintype β] (f : α ⊕ β → Trop) :
    univ.sup f = (univ.sup fun i => f (.inl i)) ⊔ (univ.sup fun j => f (.inr j)) := by
  apply le_antisymm
  · apply Finset.sup_le
    rintro (i | j) _
    · exact le_sup_of_le_left (Finset.le_sup (f := fun i => f (.inl i)) (mem_univ i))
    · exact le_sup_of_le_right (Finset.le_sup (f := fun j => f (.inr j)) (mem_univ j))
  · exact sup_le (Finset.sup_le fun _ _ => Finset.le_sup (mem_univ _))
      (Finset.sup_le fun _ _ => Finset.le_sup (mem_univ _))

/-- The binary recursion partitions all ways of crossing the state cut. -/
theorem candidate_max (h : ℕ) (u : Fin p → Trop) (v : Fin q → Trop)
    (w : Slot h → UTrop (p + q)) :
    univ.sup (candidate h u v w) = scalar u (across p q (node h w)) v := by
  induction h generalizing u v with
  | zero =>
    have he : Nonempty (Slot 0) := ⟨()⟩
    simp [node, candidate, Finset.sup_const univ_nonempty]
  | succ h ih =>
    refine (sup_sum (α := Slot h) (β := Slot h) (candidate (h + 1) u v w)).trans ?_
    rw [node, crossing_split]
    simp only [candidate, Sum.elim_inl, Sum.elim_inr, ih, boundary]

end MonoidProduct.Tropical.LongProduct
