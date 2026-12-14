import MonoidProduct.Tropical.LongProduct.ThreeBlocks
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Items of a crossing with a middle block

A tree of height e is cut at its internal nodes. A crossing path is in the
middle block at the cut of exactly one internal node, or it crosses inside
one leaf. The leaves may be products of whole blocks of slots.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open Finset

variable {a m g e : ℕ} {J : Type} [Fintype J]

/-- The pairs of an internal node and a middle state, for a tree of height e. -/
def Mid (m : ℕ) : ℕ → Type
  | 0 => Empty
  | e + 1 => (Mid m e ⊕ Mid m e) ⊕ Fin m

instance Mid.fintype (m : ℕ) : (e : ℕ) → Fintype (Mid m e)
  | 0 => inferInstanceAs (Fintype Empty)
  | e + 1 =>
    letI := Mid.fintype m e
    inferInstanceAs (Fintype ((Mid m e ⊕ Mid m e) ⊕ Fin m))

instance Mid.decEq (m : ℕ) : (e : ℕ) → DecidableEq (Mid m e)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | e + 1 =>
    letI := Mid.decEq m e
    inferInstanceAs (DecidableEq ((Mid m e ⊕ Mid m e) ⊕ Fin m))

/-- The number of middle items. -/
lemma card_mid (m e : ℕ) : Fintype.card (Mid m e) + m = 2 ^ e * m := by
  induction e with
  | zero => change Fintype.card Empty + m = _; simp
  | succ e ih =>
    change Fintype.card ((Mid m e ⊕ Mid m e) ⊕ Fin m) + m = _
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, pow_succ]
    nlinarith

/-- Items: the leaves, and the middle items. -/
abbrev Item (m e : ℕ) := Slot e ⊕ Mid m e

/-- The number of items is at most the number of leaves times the width. -/
lemma card_item (m e : ℕ) : Fintype.card (Item m e) ≤ 2 ^ e * (m + 1) := by
  have h := card_mid m e
  rw [Fintype.card_sum, card_slot]
  nlinarith

/-- The first and the last block of a product of virtual two-block letters. -/
lemma left_virtual (e : ℕ) (P : Slot e → UTrop (a + m + a)) :
    leftBlock a a (node e fun i => twoBlock (P i)) = Lh a m (node e P) := by
  rw [← node_map, ← node_map]
  simp
lemma right_virtual (e : ℕ) (P : Slot e → UTrop (a + m + a)) :
    rightBlock a a (node e fun i => twoBlock (P i)) = Rh a m (node e P) := by
  rw [← node_map, ← node_map]
  simp

/-- Score of a leaf: the path crosses from the first to the last block inside it. -/
def blockScore (e : ℕ) (y y' : Fin a → Trop) (P : Slot e → UTrop (a + m + a)) :
    Slot e → Trop := candidate e y y' (fun i => twoBlock (P i))

/-- Score of a middle item: the path is in the given middle state at the cut. -/
def midScore : (e : ℕ) → (Fin a → Trop) → (Fin a → Trop) →
    (Slot e → UTrop (a + m + a)) → Mid m e → Trop
  | 0, _, _, _, i => i.elim
  | e + 1, y, y', P, i =>
    Sum.elim (Sum.elim
      (midScore e y (retreat y' (Rh a m (node e fun j => P (Sum.inr j)))) (fun j => P (Sum.inl j)))
      (midScore e (advance y (Lh a m (node e fun j => P (Sum.inl j)))) y' (fun j => P (Sum.inr j))))
      (fun s => scalar y (LMb (node e fun j => P (Sum.inl j))) (point s) +
        scalar (point s) (MRb (node e fun j => P (Sum.inr j))) y') i

/-- Score of an item. -/
def itemScore (e : ℕ) (y y' : Fin a → Trop) (P : Slot e → UTrop (a + m + a)) :
    Item m e → Trop := Sum.elim (blockScore e y y' P) (midScore e y y' P)

/-- An item of the left half. -/
def inL : Item m e → Item m (e + 1) := Sum.map Sum.inl (fun j => Sum.inl (Sum.inl j))
/-- An item of the right half. -/
def inR : Item m e → Item m (e + 1) := Sum.map Sum.inr (fun j => Sum.inl (Sum.inr j))
/-- A middle item of the root. -/
def inM (e : ℕ) (s : Fin m) : Item m (e + 1) := Sum.inr (Sum.inr s)

/-- Every item of a tree is in one half or at the root. -/
lemma item_cases {C : Item m (e + 1) → Prop} (hl : ∀ i, C (inL i)) (hr : ∀ i, C (inR i))
    (hm : ∀ s, C (inM e s)) (i : Item m (e + 1)) : C i := by
  rcases i with (i | i) | ((i | i) | s)
  · exact hl (Sum.inl i)
  · exact hr (Sum.inl i)
  · exact hl (Sum.inr i)
  · exact hr (Sum.inr i)
  · exact hm s

variable (y y' : Fin a → Trop) (P : Slot (e + 1) → UTrop (a + m + a))

/-- The context of the left half. -/
abbrev ctxL : Fin a → Trop := retreat y' (Rh a m (node e fun j => P (Sum.inr j)))
/-- The context of the right half. -/
abbrev ctxR : Fin a → Trop := advance y (Lh a m (node e fun j => P (Sum.inl j)))

lemma itemScore_inL (i : Item m e) :
    itemScore (e + 1) y y' P (inL i) = itemScore e y (ctxL y' P) (fun j => P (Sum.inl j)) i := by
  rcases i with i | i
  · change candidate (e + 1) y y' (fun i => twoBlock (P i)) (Sum.inl i) =
      candidate e y (ctxL y' P) (fun j => twoBlock (P (Sum.inl j))) i
    simp only [candidate, Sum.elim_inl, boundary, right_virtual]
  · rfl

lemma itemScore_inR (i : Item m e) :
    itemScore (e + 1) y y' P (inR i) = itemScore e (ctxR y P) y' (fun j => P (Sum.inr j)) i := by
  rcases i with i | i
  · change candidate (e + 1) y y' (fun i => twoBlock (P i)) (Sum.inr i) =
      candidate e (ctxR y P) y' (fun j => twoBlock (P (Sum.inr j))) i
    simp only [candidate, Sum.elim_inr, boundary, left_virtual]
  · rfl

lemma itemScore_inM (s : Fin m) :
    itemScore (e + 1) y y' P (inM e s) =
      scalar y (LMb (node e fun j => P (Sum.inl j))) (point s) +
        scalar (point s) (MRb (node e fun j => P (Sum.inr j))) y' := rfl

/-- The crossing score is the maximum item score. -/
theorem items_max (e : ℕ) (y y' : Fin a → Trop) (P : Slot e → UTrop (a + m + a)) :
    univ.sup (itemScore e y y' P) = scalar y (LR (node e P)) y' := by
  induction e generalizing y y' with
  | zero =>
    rw [sup_sum]
    have h2 : (univ.sup fun j : Mid m 0 => itemScore 0 y y' P (Sum.inr j)) = ⊥ := by
      apply le_bot_iff.mp
      exact Finset.sup_le fun j _ => j.elim
    rw [h2, sup_bot_eq]
    have he : Nonempty (Slot 0) := ⟨()⟩
    simp [itemScore, blockScore, candidate, node, Finset.sup_const univ_nonempty]
  | succ e ih =>
    apply le_antisymm
    · refine Finset.sup_le fun i hi => ?_
      clear hi
      rw [node, cross3]
      revert i
      apply item_cases
      · intro i
        rw [itemScore_inL]
        refine le_sup_of_le_left (le_sup_of_le_left ?_)
        rw [← ih]
        exact Finset.le_sup (f := itemScore e _ _ _) (mem_univ i)
      · intro i
        rw [itemScore_inR]
        refine le_sup_of_le_left (le_sup_of_le_right ?_)
        rw [← ih]
        exact Finset.le_sup (f := itemScore e _ _ _) (mem_univ i)
      · intro s
        rw [itemScore_inM]
        exact le_sup_of_le_right (Finset.le_sup (f := fun s => scalar y
          (LMb (node e fun j => P (Sum.inl j))) (point s) +
          scalar (point s) (MRb (node e fun j => P (Sum.inr j))) y') (mem_univ s))
    · rw [node, cross3, ← ih, ← ih]
      refine sup_le (sup_le ?_ ?_) ?_
      · refine Finset.sup_le fun i _ => ?_
        rw [← itemScore_inL]
        exact Finset.le_sup (mem_univ _)
      · refine Finset.sup_le fun i _ => ?_
        rw [← itemScore_inR]
        exact Finset.le_sup (mem_univ _)
      · refine Finset.sup_le fun s _ => ?_
        rw [← itemScore_inM]
        exact Finset.le_sup (mem_univ _)

/-! ## Linearity in the terminal column -/

/-- A max-plus combination of terminal columns. -/
def mix (v : J → Fin a → Trop) (z : J → Trop) (l : Fin a) : Trop := univ.sup fun j => v j l + z j

lemma scalar_mix {p : ℕ} (u : Fin p → Trop) (A : Fin p → Fin a → Trop)
    (v : J → Fin a → Trop) (z : J → Trop) :
    scalar u A (mix v z) = univ.sup fun j => scalar u A (v j) + z j := by
  have e (j : J) := scalar_row u A (v j)
  rw [scalar_row u A (mix v z)]
  simp only [e, sup_plus, plus_sup, mix]
  rw [Finset.sup_comm]
  simp [add_assoc]

lemma retreat_mix (v : J → Fin a → Trop) (z : J → Trop) (B : UTrop a) :
    retreat (mix v z) B = mix (fun j => retreat (v j) B) z := by
  funext l
  exact scalar_mix _ _ v z

lemma midScore_mix (e : ℕ) (y : Fin a → Trop) (v : J → Fin a → Trop) (z : J → Trop)
    (P : Slot e → UTrop (a + m + a)) (i : Mid m e) :
    midScore e y (mix v z) P i = univ.sup fun j => midScore e y (v j) P i + z j := by
  induction e generalizing y v with
  | zero => exact i.elim
  | succ e ih =>
    rcases i with (i | i) | s
    · change midScore e y (retreat (mix v z) _) _ i =
        univ.sup fun j => midScore e y (retreat (v j) _) _ i + z j
      rw [retreat_mix]
      exact ih _ _ _ i
    · exact ih _ _ _ i
    · change scalar y _ (point s) + scalar (point s) _ (mix v z) =
        univ.sup fun j => (scalar y _ (point s) + scalar (point s) _ (v j)) + z j
      rw [scalar_mix, plus_sup]
      simp only [add_assoc]

/-- Item scores are max-plus linear in the terminal column. -/
theorem itemScore_mix (e : ℕ) (y : Fin a → Trop) (v : J → Fin a → Trop) (z : J → Trop)
    (P : Slot e → UTrop (a + m + a)) (i : Item m e) :
    itemScore e y (mix v z) P i = univ.sup fun j => itemScore e y (v j) P i + z j := by
  rcases i with i | i
  · simp only [itemScore, Sum.elim_inl, blockScore, candidate_factor]
    exact scalar_mix _ _ v z
  · exact midScore_mix e y v z P i

/-! ## Blocks of slots -/

/-- The subtree of a block. -/
def sub {β : Type} (g : ℕ) : (e : ℕ) → (Slot (g + e) → β) → Slot e → Slot g → β
  | 0, w, _ => w
  | e + 1, w, i => Sum.elim (sub g e (fun j => w (Sum.inl j))) (sub g e (fun j => w (Sum.inr j))) i

/-- The tree of block products. -/
def blockProd {k : ℕ} (g e : ℕ) (w : Slot (g + e) → UTrop k) (i : Slot e) : UTrop k :=
  node g (sub g e w i)

/-- The product of the block products is the product of the word. -/
lemma node_blocks {k : ℕ} (g e : ℕ) (w : Slot (g + e) → UTrop k) :
    node e (blockProd g e w) = node (g + e) w := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change node e (blockProd g e fun j => w (Sum.inl j)) *
      node e (blockProd g e fun j => w (Sum.inr j)) =
      node (g + e) (fun j => w (Sum.inl j)) * node (g + e) (fun j => w (Sum.inr j))
    rw [ih, ih]

end MonoidProduct.Tropical.LongProduct
