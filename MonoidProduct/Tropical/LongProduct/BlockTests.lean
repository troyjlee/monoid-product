import MonoidProduct.Tropical.LongProduct.BlockItems
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# Threshold tests with a middle block

At each time cut learn the two boundary vectors of width a. The two
halves and the middle states then combine as an OR. A block of slots is
tested by descending to its slots.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {X I σ J : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype σ] [DecidableEq σ] [Fintype J] [DecidableEq J] [Nonempty J] {read : X → I → σ}
  {h H a m g e : ℕ} {Va Sb δ : ℝ}

/-- The two boundary vectors learned at a time cut. -/
def cut3 (y y' : Fin a → Trop) (h : ℕ) (w : Slot (h + 1) → UTrop (a + m + a)) :
    (Fin a → Trop) × (Fin a → Trop) :=
  (advance y (Lh a m (node h fun i => w (Sum.inl i))),
   retreat y' (Rh a m (node h fun j => w (Sum.inr j))))

/-- The score of a path that is in a given middle state at the cut. -/
def midCut (y y' : Fin a → Trop) (h : ℕ) (w : Slot (h + 1) → UTrop (a + m + a)) (s : Fin m) :
    Trop :=
  scalar y (LMb (node h fun j => w (Sum.inl j))) (point s) +
    scalar (point s) (MRb (node h fun j => w (Sum.inr j))) y'

private lemma local_left {W : X → Slot (h + 1) → UTrop (a + m + a)} (hw : LocalTree read W) :
    LocalTree read (h := h) (fun x i => W x (Sum.inl i)) := fun j => hw (.inl j)
private lemma local_right {W : X → Slot (h + 1) → UTrop (a + m + a)} (hw : LocalTree read W) :
    LocalTree read (h := h) (fun x i => W x (Sum.inr i)) := fun j => hw (.inr j)

/-- Two row calls of width a give both boundary vectors. -/
lemma cut3_budget (hrow : RowBudget I σ H a Va) (hi : Function.Injective read)
    (hh : h + 1 ≤ H) {W : X → Slot (h + 1) → UTrop (a + m + a)} (hw : LocalTree read W)
    (y y' : Fin a → Trop) :
    HasDualOn read (fun x => cut3 y y' h (W x)) (duration h * (2 * Va)) := by
  have hw₂ : LocalTree read (h := h) (fun x i => Rh a m (W x (Sum.inr i))) := by
    intro j
    obtain ⟨i, he⟩ := hw (.inr j)
    exact ⟨i, fun x y h => congrArg (Rh a m) (he x y h)⟩
  have h₁ := row_block hrow hi (by omega) (local_left hw) (Lh a m) y
  have h₂ := column_budget hrow hi (by omega) hw₂ y'
  refine ((joint_dual h₁ h₂).mono (le_of_eq (by ring))).ofEq ?_
  intro x
  simp [cut3, node_map]

/-- Two scalar calls of width a + m give one middle score. -/
lemma midCut_budget (hsc : ScalarBudget I σ H (a + m) Sb) (hsc' : ScalarBudget I σ H (m + a) Sb)
    (hi : Function.Injective read) (hh : h + 1 ≤ H)
    {W : X → Slot (h + 1) → UTrop (a + m + a)} (hw : LocalTree read W)
    (y y' : Fin a → Trop) (s : Fin m) :
    HasDualOn read (fun x => (scalar y (LMb (node h fun j => W x (Sum.inl j))) (point s),
      scalar (point s) (MRb (node h fun j => W x (Sum.inr j))) y'))
      (duration h * (2 * Sb)) := by
  have h₁ := block_budget hsc hi (by omega) (local_left hw) (LMh a m) (extL m y)
    (point (s.natAdd a))
  have h₂ := block_budget hsc' hi (by omega) (local_right hw) (MRh a m)
    (point (s.castAdd a)) (extR m y')
  refine ((joint_dual h₁ h₂).mono (le_of_eq (by ring))).ofEq ?_
  intro x
  rw [mid_left, mid_right]

/-- One node of the test tree: a record, two child tests and the middle tests. -/
theorem node_step (hrow : RowBudget I σ H a Va) (hsc : ScalarBudget I σ H (a + m) Sb)
    (hsc' : ScalarBudget I σ H (m + a) Sb) (hV : 0 ≤ Va) (hS : 0 ≤ Sb) (hδ : 0 ≤ δ)
    (hi : Function.Injective read) (hh : h + 1 ≤ H)
    {W : X → Slot (h + 1) → UTrop (a + m + a)} (hw : LocalTree read W)
    (y y' : Fin a → Trop) (t : Trop) (Rm : Fin m → Prop)
    (FL FR : (Fin a → Trop) → X → Bool)
    (hL : ∀ d : ↥(univ.image fun x => cut3 y y' h (W x)),
      TestTree m (2 * Va) (2 * Sb + δ) h
        (fiberRead read (finiteLabel fun x => cut3 y y' h (W x)) d) (fun x => FL d.val.2 x.val))
    (hR : ∀ d : ↥(univ.image fun x => cut3 y y' h (W x)),
      TestTree m (2 * Va) (2 * Sb + δ) h
        (fiberRead read (finiteLabel fun x => cut3 y y' h (W x)) d) (fun x => FR d.val.1 x.val)) :
    TestTree m (2 * Va) (2 * Sb + δ) (h + 1) read (fun x =>
      decide (FL (cut3 y y' h (W x)).2 x = true ∨ FR (cut3 y y' h (W x)).1 x = true ∨
        ∃ s, Rm s ∧ t < midCut y y' h (W x) s)) := by
  let D := fun x => cut3 y y' h (W x)
  have hd := finite_dual (cut3_budget hrow hi hh hw y y')
  rw [TestTree]
  refine ⟨_, inferInstance, inferInstance, finiteLabel D,
    hd.mono (mul_le_mul_of_nonneg_right (duration_mono (Nat.le_succ h)) (by positivity)), ?_⟩
  intro d
  let Y := Fiber (finiteLabel D) d
  let bits (x : Y) : Bool ⊕ Fin m → Bool :=
    Sum.elim (fun z => if z then FL d.val.2 x.val else FR d.val.1 x.val)
      (fun s => decide (Rm s ∧ t < midCut y y' h (W x.val) s))
  have hf := injective_fiber (g := finiteLabel D) hi d
  refine ⟨bits, ?_, ?_, ?_⟩
  · intro x
    have he : cut3 y y' h (W x.val) = d.val := congrArg Subtype.val x.property
    apply Bool.eq_iff_iff.mpr
    simp only [anyBit, decide_eq_true_eq, he]
    constructor
    · rintro (h1 | h1 | ⟨s, h1⟩)
      · exact ⟨.inl true, by simpa [bits] using h1⟩
      · exact ⟨.inl false, by simpa [bits] using h1⟩
      · exact ⟨.inr s, by simpa [bits] using h1⟩
    · rintro ⟨(z | s), hz⟩
      · cases z
        · exact Or.inr (Or.inl (by simpa [bits] using hz))
        · exact Or.inl (by simpa [bits] using hz)
      · exact Or.inr (Or.inr ⟨s, by simpa [bits] using hz⟩)
  · intro z
    cases z
    · exact hR d
    · exact hL d
  · intro s
    have hv : LocalTree (fiberRead read (finiteLabel D) d) (fun x : Y => W x.val) := by
      intro j
      obtain ⟨i, hi'⟩ := hw j
      exact ⟨i, fun x y h => hi' x.val y.val h⟩
    have hp := midCut_budget hsc hsc' hf hh hv y y' s
    apply (bool_of_determined hp ?_).mono
    · have h1 := duration_mono (Nat.le_succ h)
      have h2 := duration_pos h
      change duration h * (2 * Sb) ≤ duration (h + 1) * (2 * Sb + δ)
      nlinarith [mul_nonneg h2.le hδ, mul_nonneg (sub_nonneg.mpr h1) (add_nonneg
        (mul_nonneg zero_le_two hS) hδ)]
    · intro x x' he
      simp only [Prod.mk.injEq] at he
      simp only [bits, Sum.elim_inr, midCut, he.1, he.2]
      congr

/-- Does the crossing score of a whole tree exceed a threshold? -/
theorem cross_test (hrow : RowBudget I σ H a Va) (hsc : ScalarBudget I σ H (a + m) Sb)
    (hsc' : ScalarBudget I σ H (m + a) Sb) (hV : 0 ≤ Va) (hS : 0 ≤ Sb) (hδ : 0 ≤ δ)
    (hi : Function.Injective read) (hh : h ≤ H)
    {W : X → Slot h → UTrop (a + m + a)} (hw : LocalTree read W)
    (y y' : Fin a → Trop) (t : Trop) :
    TestTree m (2 * Va) (2 * Sb + δ) h read
      (fun x => decide (t < scalar y (LR (node h (W x))) y')) := by
  induction h generalizing X y y' with
  | zero =>
    rw [TestTree]
    obtain ⟨i, he⟩ := hw ()
    apply bool_of_determined (query_letter read i)
    intro x x' hxy
    have he' : W x = W x' := by
      funext j
      change Unit at j
      cases j
      exact he x x' hxy
    rw [he']
  | succ h ih =>
    have key := node_step hrow hsc hsc' hV hS hδ hi hh hw y y' t (fun _ => True)
      (fun c x => decide (t < scalar y (LR (node h fun j => W x (Sum.inl j))) c))
      (fun c x => decide (t < scalar c (LR (node h fun j => W x (Sum.inr j))) y'))
      (fun d => ih (injective_fiber hi d) (by omega)
        (fun j => by
          obtain ⟨i, hi'⟩ := hw (.inl j)
          exact ⟨i, fun x y h => hi' x.val y.val h⟩) y d.val.2)
      (fun d => ih (injective_fiber hi d) (by omega)
        (fun j => by
          obtain ⟨i, hi'⟩ := hw (.inr j)
          exact ⟨i, fun x y h => hi' x.val y.val h⟩) d.val.1 y')
    convert key using 2
    rename_i x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, node, cross3, lt_sup_iff, Finset.lt_sup_iff, mem_univ,
      true_and, cut3, midCut, or_assoc]
    exact ⟨fun h' => h'.imp (fun q => decide_eq_true q) (fun r => r.imp (fun q => decide_eq_true q) id),
      fun h' => h'.imp of_decide_eq_true (fun r => r.imp of_decide_eq_true id)⟩

private lemma scalar_bot {p q : ℕ} (A : Fin p → Fin q → Trop) (v : Fin q → Trop) :
    scalar (fun _ => ⊥) A v = ⊥ := by
  simp [scalar]

lemma item_inL (y y' : Fin a → Trop) (w : Slot (g + e + 1) → UTrop (a + m + a)) (i : Item m e) :
    itemScore (e + 1) y y' (blockProd g (e + 1) w) (inL i) =
      itemScore e y (cut3 y y' (g + e) w).2 (blockProd g e fun j => w (Sum.inl j)) i := by
  rw [itemScore_inL]
  change itemScore e y (retreat y' (Rh a m (node e (blockProd g e fun j => w (Sum.inr j)))))
    (blockProd g e fun j => w (Sum.inl j)) i = _
  rw [node_blocks]
  rfl

lemma item_inR (y y' : Fin a → Trop) (w : Slot (g + e + 1) → UTrop (a + m + a)) (i : Item m e) :
    itemScore (e + 1) y y' (blockProd g (e + 1) w) (inR i) =
      itemScore e (cut3 y y' (g + e) w).1 y' (blockProd g e fun j => w (Sum.inr j)) i := by
  rw [itemScore_inR]
  change itemScore e (advance y (Lh a m (node e (blockProd g e fun j => w (Sum.inl j))))) y'
    (blockProd g e fun j => w (Sum.inr j)) i = _
  rw [node_blocks]
  rfl

lemma item_inM (y y' : Fin a → Trop) (w : Slot (g + e + 1) → UTrop (a + m + a)) (s : Fin m) :
    itemScore (e + 1) y y' (blockProd g (e + 1) w) (inM e s) = midCut y y' (g + e) w s := by
  rw [itemScore_inM]
  change scalar y (LMb (node e (blockProd g e fun j => w (Sum.inl j)))) (point s) +
    scalar (point s) (MRb (node e (blockProd g e fun j => w (Sum.inr j)))) y' = _
  rw [node_blocks, node_blocks]
  rfl

/-- Does some item of a given set score above a threshold? -/
theorem item_test (hrow : RowBudget I σ H a Va) (hsc : ScalarBudget I σ H (a + m) Sb)
    (hsc' : ScalarBudget I σ H (m + a) Sb) (hV : 0 ≤ Va) (hS : 0 ≤ Sb) (hδ : 0 ≤ δ)
    (hi : Function.Injective read) (hh : g + e ≤ H)
    {W : X → Slot (g + e) → UTrop (a + m + a)} (hw : LocalTree read W)
    (y y' : Fin a → Trop) (t : Trop) (R : Item m e → Prop) :
    TestTree m (2 * Va) (2 * Sb + δ) (g + e) read
      (fun x => decide (∃ i, R i ∧ t < itemScore e y y' (blockProd g e (W x)) i)) := by
  induction e generalizing X y y' with
  | zero =>
    have hv (x : X) (u : Fin a → Trop) :
        itemScore 0 u y' (blockProd g 0 (W x)) (Sum.inl ()) =
          scalar u (LR (node g (W x))) y' := by
      change scalar u (across a a (twoBlock (node g (W x)))) y' = _
      rw [across_twoBlock]
    by_cases hR : R (Sum.inl ())
    · convert cross_test hrow hsc hsc' hV hS hδ hi hh hw y y' t using 2
      rename_i x
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨(i | i), _, hi'⟩
        · cases i
          rwa [hv] at hi'
        · exact i.elim
      · intro hi'
        exact ⟨Sum.inl (), hR, by rwa [hv]⟩
    · convert cross_test hrow hsc hsc' hV hS hδ hi hh hw (fun _ => ⊥) y' t using 2
      rename_i x
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, scalar_bot, not_lt_bot, iff_false]
      rintro ⟨(i | i), hi', _⟩
      · cases i
        exact hR hi'
      · exact i.elim
  | succ e ih =>
    have hwl : LocalTree read (h := g + e) (fun x i => W x (Sum.inl i)) := fun j => hw (.inl j)
    have key := node_step (h := g + e) hrow hsc hsc' hV hS hδ hi hh hw y y' t
      (fun s => R (inM e s))
      (fun c x => decide (∃ i, R (inL i) ∧
        t < itemScore e y c (blockProd g e fun j => W x (Sum.inl j)) i))
      (fun c x => decide (∃ i, R (inR i) ∧
        t < itemScore e c y' (blockProd g e fun j => W x (Sum.inr j)) i))
      (fun d => ih (injective_fiber hi d) (by omega)
        (fun j => by
          obtain ⟨i, hi'⟩ := hw (.inl j)
          exact ⟨i, fun x y h => hi' x.val y.val h⟩) y d.val.2 (fun i => R (inL i)))
      (fun d => ih (injective_fiber hi d) (by omega)
        (fun j => by
          obtain ⟨i, hi'⟩ := hw (.inr j)
          exact ⟨i, fun x y h => hi' x.val y.val h⟩) d.val.1 y' (fun i => R (inR i)))
    convert key using 2
    rename_i x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi', hv⟩
      revert hi' hv
      refine item_cases (C := fun i => R i → t < itemScore (e + 1) y y' _ i → _) ?_ ?_ ?_ i
      · intro i hi' hv
        rw [item_inL] at hv
        exact Or.inl ⟨i, hi', hv⟩
      · intro i hi' hv
        rw [item_inR] at hv
        exact Or.inr (Or.inl ⟨i, hi', hv⟩)
      · intro s hi' hv
        rw [item_inM] at hv
        exact Or.inr (Or.inr ⟨s, hi', hv⟩)
    · rintro (⟨i, hi', hv⟩ | ⟨i, hi', hv⟩ | ⟨s, hi', hv⟩)
      · exact ⟨inL i, hi', by rw [item_inL]; exact hv⟩
      · exact ⟨inR i, hi', by rw [item_inR]; exact hv⟩
      · exact ⟨inM e s, hi', by rw [item_inM]; exact hv⟩

/-- Item scores of an actual tree, for a family of terminal columns. -/
def itemScores (g e : ℕ) (W : X → Slot (g + e) → UTrop (a + m + a)) (y : Fin a → Trop)
    (v : J → Fin a → Trop) (x : X) (i : Item m e) (j : J) : Trop :=
  itemScore e y (v j) (blockProd g e (W x)) i

/-- Mixing terminal columns commutes with every mask of items. -/
lemma mix_items (W : X → Slot (g + e) → UTrop (a + m + a)) (y : Fin a → Trop)
    (v : J → Fin a → Trop) (M : Finset (Item m e)) (x : X) (z : J → Trop) :
    score (masked (itemScores g e W y v) M x) z =
      M.sup (itemScore e y (mix v z) (blockProd g e (W x))) := by
  unfold score masked itemScores
  simp only [sup_plus]
  rw [Finset.sup_comm]
  exact Finset.sup_congr rfl fun i _ => (itemScore_mix e y v z _ i).symm

/-- Improvement vectors for an arbitrary mask of items, at square-root cost
in the number of columns. -/
theorem item_masks (hrow : RowBudget I σ H a Va) (hsc : ScalarBudget I σ H (a + m) Sb)
    (hsc' : ScalarBudget I σ H (m + a) Sb) (hV : 0 ≤ Va) (hS : 0 ≤ Sb) (hδ : 0 < δ)
    (hi : Function.Injective read) (hh : g + e ≤ H)
    {W : X → Slot (g + e) → UTrop (a + m + a)} (hw : LocalTree read W)
    (y : Fin a → Trop) (v : J → Fin a → Trop) :
    MaskBudget read (itemScores g e W y v)
      (8 * √(Fintype.card J : ℝ) * testCost m (g + e) (2 * Va) (2 * Sb + δ)) := by
  intro M c
  refine tree_improvements (masked (itemScores g e W y v) M) c (by positivity)
    (by positivity) ?_
  intro z t
  convert item_test hrow hsc hsc' hV hS hδ.le hi hh hw y (mix v z) t (fun i => i ∈ M) using 2
  rename_i x
  apply Bool.eq_iff_iff.mpr
  simp [mix_items, Finset.lt_sup_iff]

end MonoidProduct.Tropical.LongProduct
