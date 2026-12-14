import MonoidProduct.Tropical.LongProduct.BlockTests
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# Exact scores of listed items

A middle item is the sum of two scalars of width a + m on masked words.
A block needs a prefix row, shared among the requested blocks, the crossing
matrix of the block, and then one scalar of width a per terminal column.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {X I σ J : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype σ] [DecidableEq σ] [Fintype J] [DecidableEq J] {read : X → I → σ}
  {h H a m g e s : ℕ} {Va Sa Sb κ : ℝ}

/-! ## Masked words for middle items -/

/-- The middle state of a middle item. -/
def midState : (e : ℕ) → Mid m e → Fin m
  | 0, i => i.elim
  | e + 1, i => Sum.elim (Sum.elim (midState e) (midState e)) id i

/-- The word of width a + m whose product carries a starting row to the cut
of a middle item. -/
def preW (g : ℕ) : (e : ℕ) → (Slot (g + e) → UTrop (a + m + a)) → Mid m e →
    Slot (g + e) → UTrop (a + m)
  | 0, _, i => i.elim
  | e + 1, w, i => Sum.elim (Sum.elim
      (fun i' => Sum.elim (preW g e (fun j => w (Sum.inl j)) i') (fun _ => 1))
      (fun i' => Sum.elim (fun t => padL a m (w (Sum.inl t)))
        (preW g e (fun j => w (Sum.inr j)) i')))
      (fun _ => Sum.elim (fun t => LMh a m (w (Sum.inl t))) (fun _ => 1)) i

/-- The word of width m + a whose product carries a terminal column back to
the cut of a middle item. -/
def postW (g : ℕ) : (e : ℕ) → (Slot (g + e) → UTrop (a + m + a)) → Mid m e →
    Slot (g + e) → UTrop (m + a)
  | 0, _, i => i.elim
  | e + 1, w, i => Sum.elim (Sum.elim
      (fun i' => Sum.elim (postW g e (fun j => w (Sum.inl j)) i')
        (fun t => padR a m (w (Sum.inr t))))
      (fun i' => Sum.elim (fun _ => 1) (postW g e (fun j => w (Sum.inr j)) i')))
      (fun _ => Sum.elim (fun _ => 1) (fun t => MRh a m (w (Sum.inr t)))) i

private lemma node_succ {k : ℕ} (h : ℕ) (f f' : Slot h → UTrop k) :
    node (h + 1) (Sum.elim f f') = node h f * node h f' := rfl

/-- A middle score is a sum of two scalars on the masked words. -/
theorem midScore_words (e : ℕ) (y c : Fin a → Trop) (w : Slot (g + e) → UTrop (a + m + a))
    (i : Mid m e) :
    midScore e y c (blockProd g e w) i =
      scalar (extL m y) (node (g + e) (preW g e w i)).val (point ((midState e i).natAdd a)) +
      scalar (point ((midState e i).castAdd a)) (node (g + e) (postW g e w i)).val
        (extR m c) := by
  induction e generalizing y c with
  | zero => exact i.elim
  | succ e ih =>
    rcases i with (i | i) | s
    · change midScore e y (retreat c (Rh a m (node e (blockProd g e fun j => w (Sum.inr j)))))
        (blockProd g e fun j => w (Sum.inl j)) i = _
      rw [ih, node_blocks]
      change _ = scalar (extL m y) (node (g + e + 1) (Sum.elim
        (preW g e (fun j => w (Sum.inl j)) i) (fun _ => 1))).val _ +
        scalar _ (node (g + e + 1) (Sum.elim (postW g e (fun j => w (Sum.inl j)) i)
          (fun t => padR a m (w (Sum.inr t))))).val (extR m c)
      rw [node_succ, node_succ, node_ones, mul_one, node_map, scalar_mul_right, retreat_padR]
      rfl
    · change midScore e (advance y (Lh a m (node e (blockProd g e fun j => w (Sum.inl j))))) c
        (blockProd g e fun j => w (Sum.inr j)) i = _
      rw [ih, node_blocks]
      change _ = scalar (extL m y) (node (g + e + 1) (Sum.elim
        (fun t => padL a m (w (Sum.inl t))) (preW g e (fun j => w (Sum.inr j)) i))).val _ +
        scalar _ (node (g + e + 1) (Sum.elim (fun _ => 1)
          (postW g e (fun j => w (Sum.inr j)) i))).val (extR m c)
      rw [node_succ, node_succ, node_ones, one_mul, node_map, scalar_mul_left, advance_padL]
      rfl
    · change scalar y (LMb (node e (blockProd g e fun j => w (Sum.inl j)))) (point s) +
        scalar (point s) (MRb (node e (blockProd g e fun j => w (Sum.inr j)))) c =
        scalar (extL m y) (node (g + e + 1) (Sum.elim
          (fun t => LMh a m (w (Sum.inl t))) (fun _ => 1))).val (point (s.natAdd a)) +
        scalar (point (s.castAdd a)) (node (g + e + 1) (Sum.elim (fun _ => 1)
          (fun t => MRh a m (w (Sum.inr t))))).val (extR m c)
      rw [node_succ, node_succ, node_ones, node_ones, mul_one, one_mul, node_map, node_map,
        node_blocks, node_blocks, mid_left, mid_right]

lemma preW_local [Nonempty I] {W : X → Slot (g + e) → UTrop (a + m + a)}
    (hw : LocalTree read W) (i : Mid m e) :
    LocalTree read (h := g + e) (fun x => preW g e (W x) i) := by
  obtain ⟨l⟩ := ‹Nonempty I›
  induction e with
  | zero => exact i.elim
  | succ e ih =>
    have hl : LocalTree read (h := g + e) (fun x j => W x (Sum.inl j)) := fun j => hw (.inl j)
    have hr : LocalTree read (h := g + e) (fun x j => W x (Sum.inr j)) := fun j => hw (.inr j)
    rcases i with (i | i) | s <;> rintro (t | t)
    · exact ih hl i t
    · exact ⟨l, fun _ _ _ => rfl⟩
    · obtain ⟨q, he⟩ := hl t
      exact ⟨q, fun x x' e' => congrArg (padL a m) (he x x' e')⟩
    · exact ih hr i t
    · obtain ⟨q, he⟩ := hl t
      exact ⟨q, fun x x' e' => congrArg (LMh a m) (he x x' e')⟩
    · exact ⟨l, fun _ _ _ => rfl⟩

lemma postW_local [Nonempty I] {W : X → Slot (g + e) → UTrop (a + m + a)}
    (hw : LocalTree read W) (i : Mid m e) :
    LocalTree read (h := g + e) (fun x => postW g e (W x) i) := by
  obtain ⟨l⟩ := ‹Nonempty I›
  induction e with
  | zero => exact i.elim
  | succ e ih =>
    have hl : LocalTree read (h := g + e) (fun x j => W x (Sum.inl j)) := fun j => hw (.inl j)
    have hr : LocalTree read (h := g + e) (fun x j => W x (Sum.inr j)) := fun j => hw (.inr j)
    rcases i with (i | i) | s <;> rintro (t | t)
    · exact ih hl i t
    · obtain ⟨q, he⟩ := hr t
      exact ⟨q, fun x x' e' => congrArg (padR a m) (he x x' e')⟩
    · exact ⟨l, fun _ _ _ => rfl⟩
    · exact ih hr i t
    · exact ⟨l, fun _ _ _ => rfl⟩
    · obtain ⟨q, he⟩ := hr t
      exact ⟨q, fun x x' e' => congrArg (MRh a m) (he x x' e')⟩

/-- The two scalars of a middle item cost two calls of width a + m. -/
theorem mid_budget [Nonempty I] (hsc : ScalarBudget I σ H (a + m) Sb)
    (hsc' : ScalarBudget I σ H (m + a) Sb) (hi : Function.Injective read) (hh : g + e ≤ H)
    {W : X → Slot (g + e) → UTrop (a + m + a)} (hw : LocalTree read W)
    (y c : Fin a → Trop) (i : Mid m e) :
    HasDualOn read (fun x =>
      (scalar (extL m y) (node (g + e) (preW g e (W x) i)).val (point ((midState e i).natAdd a)),
       scalar (point ((midState e i).castAdd a)) (node (g + e) (postW g e (W x) i)).val
        (extR m c))) (duration (g + e) * (2 * Sb)) :=
  (joint_dual (hsc hi hh _ (preW_local hw i) _ _) (hsc' hi hh _ (postW_local hw i) _ _)).mono
    (le_of_eq (by ring))

/-! ## Suffix words for blocks -/

/-- The word of width a that follows a block in the last block of states. -/
def sufW (g : ℕ) : (e : ℕ) → (Slot (g + e) → UTrop (a + m + a)) → Slot e →
    Slot (g + e) → UTrop a
  | 0, _, _ => fun _ => 1
  | e + 1, w, i => Sum.elim
      (fun i' => Sum.elim (sufW g e (fun j => w (Sum.inl j)) i')
        (fun t => Rh a m (w (Sum.inr t))))
      (fun i' => Sum.elim (fun _ => 1) (sufW g e (fun j => w (Sum.inr j)) i')) i

lemma sufW_node (e : ℕ) (w : Slot (g + e) → UTrop (a + m + a)) (i : Slot e) :
    node e (suffix (p := a) (q := a) e (fun l => twoBlock (blockProd g e w l)) i) =
      node (g + e) (sufW g e w i) := by
  induction e with
  | zero =>
    change node 0 (fun _ => (1 : UTrop a)) = node g (fun _ => (1 : UTrop a))
    rw [node_ones, node_ones]
  | succ e ih =>
    rcases i with i | i
    · change node e (suffix (p := a) (q := a) e
          (fun l => twoBlock (blockProd g e (fun j => w (Sum.inl j)) l)) i) *
        node e (fun b => rightBlock a a (twoBlock (blockProd g e (fun j => w (Sum.inr j)) b))) =
        node (g + e) (sufW g e (fun j => w (Sum.inl j)) i) *
        node (g + e) (fun t => Rh a m (w (Sum.inr t)))
      rw [ih, node_map, node_map, right_virtual, node_blocks]
    · change node e (fun _ => (1 : UTrop a)) * node e (suffix (p := a) (q := a) e
          (fun l => twoBlock (blockProd g e (fun j => w (Sum.inr j)) l)) i) =
        node (g + e) (fun _ => (1 : UTrop a)) *
        node (g + e) (sufW g e (fun j => w (Sum.inr j)) i)
      rw [ih, node_ones, node_ones]

lemma sufW_local [Nonempty I] {W : X → Slot (g + e) → UTrop (a + m + a)}
    (hw : LocalTree read W) (i : Slot e) :
    LocalTree read (h := g + e) (fun x => sufW g e (W x) i) := by
  obtain ⟨l⟩ := ‹Nonempty I›
  induction e with
  | zero => exact fun _ => ⟨l, fun _ _ _ => rfl⟩
  | succ e ih =>
    have hl : LocalTree read (h := g + e) (fun x j => W x (Sum.inl j)) := fun j => hw (.inl j)
    have hr : LocalTree read (h := g + e) (fun x j => W x (Sum.inr j)) := fun j => hw (.inr j)
    rcases i with i | i <;> rintro (t | t)
    · exact ih hl i t
    · obtain ⟨q, he⟩ := hr t
      exact ⟨q, fun x x' e' => congrArg (Rh a m) (he x x' e')⟩
    · exact ⟨l, fun _ _ _ => rfl⟩
    · exact ih hr i t

/-! ## Shared prefix rows of the requested blocks -/

private lemma slot_nonempty (h : ℕ) : Nonempty (Slot h) :=
  Fintype.card_pos_iff.mp (by rw [card_slot]; positivity)

private lemma cons_elim {R B : Type} [Nonempty R] {a b : B} {f f' u u' : R → List B} :
    (fun i : R ⊕ R => a :: Sum.elim f f' i) = (fun i => b :: Sum.elim u u' i) ↔
      a = b ∧ f = u ∧ f' = u' := by
  constructor
  · intro he
    obtain ⟨i⟩ := ‹Nonempty R›
    exact ⟨(List.cons.inj (congrFun he (.inl i))).1,
      funext fun j => (List.cons.inj (congrFun he (.inl j))).2,
      funext fun j => (List.cons.inj (congrFun he (.inr j))).2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- The virtual two-block tree of the block products. -/
abbrev virt (g e : ℕ) (w : Slot (g + e) → UTrop (a + m + a)) : Slot e → UTrop (a + a) :=
  fun i => twoBlock (blockProd g e w i)

private lemma prefix_unfold (M : Finset (Slot e ⊕ Slot e)) (hm : M ≠ ∅)
    (y : Fin a → Trop) (w : Slot (g + e + 1) → UTrop (a + m + a)) :
    prefixRows (e + 1) M y (virt g (e + 1) w) = fun i =>
      advance y (Lh a m (node (g + e) fun j => w (Sum.inl j))) ::
        Sum.elim (prefixRows e M.toLeft y (virt g e fun j => w (Sum.inl j)))
          (prefixRows e M.toRight (advance y (Lh a m (node (g + e) fun j => w (Sum.inl j))))
            (virt g e fun j => w (Sum.inr j))) i := by
  have h := prefixRows_step M hm y (virt g (e + 1) w)
  have hz : advance y (leftBlock a a (node e fun j => virt g (e + 1) w (Sum.inl j))) =
      advance y (Lh a m (node (g + e) fun j => w (Sum.inl j))) := by
    change advance y (leftBlock a a (node e fun j =>
      twoBlock (blockProd g e (fun j => w (Sum.inl j)) j))) = _
    rw [left_virtual, node_blocks]
  rw [← hz]
  exact h

/-- Cost of the prefix rows of mc requested blocks. -/
def prefixCost3 (g e mc : ℕ) (D : ℝ) : ℝ := (e : ℝ) * duration (g + e) * √(mc : ℝ) * D

private lemma prefix_bound3 {mc l r : ℕ} {D : ℝ} (e : ℕ) (hm : 0 < mc)
    (hnum : l + r = mc) (hd : 0 ≤ D) :
    duration (g + e) * D + (prefixCost3 g e l D + prefixCost3 g e r D) ≤
      prefixCost3 g (e + 1) mc D := by
  have ht := duration_pos (g + e)
  have hs : √(l : ℝ) + √(r : ℝ) ≤ √2 * √(mc : ℝ) := by
    rw [← sqrt_mul (by norm_num)]
    refine (le_sqrt (by positivity) (by positivity)).mpr ?_
    have he : (l : ℝ) + r = mc := by exact_mod_cast hnum
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) l), sq_sqrt (Nat.cast_nonneg (α := ℝ) r),
      sq_nonneg (√(l : ℝ) - √(r : ℝ))]
  have h1 : 1 ≤ √2 * √(mc : ℝ) := one_le_mul_of_one_le_of_one_le
    (one_le_sqrt.mpr (by norm_num)) (one_le_sqrt.mpr (by exact_mod_cast hm))
  have he : duration (g + (e + 1)) = duration (g + e) * √2 := by
    unfold duration
    rw [show g + (e + 1) = g + e + 1 from rfl, pow_succ, sqrt_mul (by positivity)]
  unfold prefixCost3
  rw [he]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg ht.le hd),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ (e : ℝ) * duration (g + e) * D by positivity)]

/-- All requested prefix rows in one adaptive computation. -/
theorem prefix3 (hrow : RowBudget I σ H a Va) (hV : 0 ≤ Va)
    (hi : Function.Injective read) (hh : g + e ≤ H)
    {W : X → Slot (g + e) → UTrop (a + m + a)} (hw : LocalTree read W)
    (y : Fin a → Trop) (M : Finset (Slot e)) :
    HasDualOn read (fun x => prefixRows e M y (virt g e (W x)))
      (prefixCost3 g e M.card Va) := by
  induction e generalizing X y with
  | zero =>
    rw [show prefixCost3 g 0 M.card Va = 0 by simp [prefixCost3]]
    exact hasDualOn_of_const _ fun _ _ => rfl
  | succ e ih =>
    have : Nonempty (Slot e) := slot_nonempty e
    by_cases hm : M = ∅
    · subst M
      rw [show prefixCost3 g (e + 1) (∅ : Finset (Slot (e + 1))).card Va = 0 by
        simp [prefixCost3]]
      exact hasDualOn_of_const _ fun x y => funext fun j => by simp [prefixRows]
    change Finset (Slot e ⊕ Slot e) at M
    let L (x : X) (i : Slot (g + e)) := W x (Sum.inl i)
    let R (x : X) (j : Slot (g + e)) := W x (Sum.inr j)
    let z (x : X) := advance y (Lh a m (node (g + e) (L x)))
    let T (x : X) := (prefixRows e M.toLeft y (virt g e (L x)),
      prefixRows e M.toRight (z x) (virt g e (R x)))
    have hl : LocalTree read L := fun i => hw (.inl i)
    have hz := finite_dual (row_block hrow hi (by omega) hl (Lh a m) y)
    have ht (d : ↥(univ.image z)) :
        HasDualOn (fiberRead read (finiteLabel z) d) (fun x => T x.val)
          (prefixCost3 g e M.toLeft.card Va + prefixCost3 g e M.toRight.card Va) := by
      have hf := injective_fiber (g := finiteLabel z) hi d
      have ha : LocalTree (fiberRead read (finiteLabel z) d) (fun x => L x.val) := by
        intro j
        obtain ⟨i, he⟩ := hw (.inl j)
        exact ⟨i, fun x y e => he x.val y.val e⟩
      have hb' : LocalTree (fiberRead read (finiteLabel z) d) (fun x => R x.val) := by
        intro j
        obtain ⟨i, he⟩ := hw (.inr j)
        exact ⟨i, fun x y e => he x.val y.val e⟩
      apply (joint_dual (ih hf (by omega) ha y M.toLeft)
        (ih hf (by omega) hb' d.val M.toRight)).ofEq
      intro x
      have he : z x.val = d.val := congrArg Subtype.val x.property
      simp [T, he]
    refine adaptive_ker (d := finiteLabel z) (g := T) hz ht
      (prefix_bound3 e (card_pos.mpr (nonempty_iff_ne_empty.mpr hm))
        card_toLeft_add_card_toRight hV) ?_
    intro x x'
    have ex := prefix_unfold M hm y (W x)
    have ey := prefix_unfold M hm y (W x')
    have key : (finiteLabel z x, T x) = (finiteLabel z x', T x') ↔
        (fun i => z x :: Sum.elim (T x).1 (T x).2 i) =
          (fun i => z x' :: Sum.elim (T x').1 (T x').2 i) := by
      rw [cons_elim]
      simp only [Prod.ext_iff, Subtype.ext_iff, finiteLabel]
    exact key.trans ⟨fun e => ex.trans (e.trans ey.symm), fun e => ex.symm.trans (e.trans ey)⟩

/-! ## The short-list evaluation -/

/-- The two scalars of a middle item; a dummy pair for a block. -/
def midPair (g e : ℕ) (y c : Fin a → Trop) (w : Slot (g + e) → UTrop (a + m + a)) :
    Item m e → Trop × Trop :=
  Sum.elim (fun _ => (⊥, ⊥)) (fun i =>
    (scalar (extL m y) (node (g + e) (preW g e w i)).val (point ((midState e i).natAdd a)),
     scalar (point ((midState e i).castAdd a)) (node (g + e) (postW g e w i)).val (extR m c)))

/-- The score of a block; a dummy value for a middle item. -/
def blockVal (g e : ℕ) (y c : Fin a → Trop) (w : Slot (g + e) → UTrop (a + m + a)) :
    Item m e → Trop :=
  Sum.elim (blockScore e y c (blockProd g e w)) (fun _ => ⊥)

/-- An item score is determined by its pair and its block value. -/
lemma itemScore_parts (y c : Fin a → Trop) (w : Slot (g + e) → UTrop (a + m + a))
    (i : Item m e) :
    itemScore e y c (blockProd g e w) i =
      Sum.elim (fun _ => blockVal g e y c w i)
        (fun _ => (midPair g e y c w i).1 + (midPair g e y c w i).2) i := by
  rcases i with i | i
  · rfl
  · exact midScore_words e y c w i

private lemma midPair_budget [Nonempty I] (hsc : ScalarBudget I σ H (a + m) Sb)
    (hsc' : ScalarBudget I σ H (m + a) Sb) (hS : 0 ≤ Sb)
    (hi : Function.Injective read) (hh : g + e ≤ H)
    {W : X → Slot (g + e) → UTrop (a + m + a)} (hw : LocalTree read W)
    (y c : Fin a → Trop) (i : Item m e) :
    HasDualOn read (fun x => midPair g e y c (W x) i) (duration (g + e) * (2 * Sb)) := by
  have hd := duration_pos (g + e)
  rcases i with i | i
  · exact (hasDualOn_of_const _ fun _ _ => rfl).mono (by positivity)
  · exact mid_budget hsc hsc' hi hh hw y c i

/-- Cost of the exact scores of n₁ pairs of an item and a column. -/
def valueCost (g e n₁ : ℕ) (Va Sa Sb κ : ℝ) : ℝ :=
  3 * ((prefixCost3 g e n₁ Va + min (n₁ : ℝ) (2 ^ e) * κ +
    n₁ * (duration (g + e) * (2 * Sb))) + n₁ * (duration (g + e) * Sa))

/-- The short-list evaluation bound with a middle block and blocks of slots. -/
theorem item_values [Nonempty J] (hrow : RowBudget I σ H a Va) (hsa : ScalarBudget I σ H a Sa)
    (hsc : ScalarBudget I σ H (a + m) Sb) (hsc' : ScalarBudget I σ H (m + a) Sb)
    (hV : 0 ≤ Va) (hSa : 0 ≤ Sa) (hS : 0 ≤ Sb) (hκ0 : 0 ≤ κ)
    (hi : Function.Injective read) (hh : g + e ≤ H)
    {W : X → Slot (g + e) → UTrop (a + m + a)} (hw : LocalTree read W)
    (hκ : ∀ i : Slot e, HasDualOn read (fun x => LR (blockProd g e (W x) i)) κ)
    (y : Fin a → Trop) (v : J → Fin a → Trop) (s : ℕ) :
    ValueBudget read (itemScores g e W y v) s
      (valueCost g e (Fintype.card J * s) Va Sa Sb κ) := by
  intro U hu
  let n₁ := Fintype.card J * s
  let K := Σ j, ↥(U j)
  let M : Finset (Slot e) := univ.biUnion fun j => (U j).toLeft
  have hsum : ∑ j, (U j).card ≤ n₁ := by
    simpa [n₁] using (sum_le_sum (s := univ) (fun j _ => hu j))
  have hK : Fintype.card K ≤ n₁ := by simpa [K, Fintype.card_sigma] using hsum
  have hM : M.card ≤ n₁ := by
    refine card_biUnion_le.trans (le_trans (sum_le_sum fun j _ => ?_) hsum)
    have := card_toLeft_add_card_toRight (u := U j)
    omega
  have hM2 : M.card ≤ 2 ^ e := by
    have := card_le_univ M
    rwa [card_slot] at this
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Slot (g + e)) by
    rw [card_slot]; positivity)
  obtain ⟨a₀, _⟩ := hw i₀
  have : Nonempty I := ⟨a₀⟩
  have hd := duration_pos (g + e)
  let r₁ (x : X) := prefixRows e M y (virt g e (W x))
  let r₂ (x : X) (i : ↥M) := LR (blockProd g e (W x) i.val)
  let r₃ (x : X) (k : K) := midPair g e y (v k.1) (W x) k.2.val
  let z (x : X) := ((r₁ x, r₂ x), r₃ x)
  let gg (x : X) (k : K) := blockVal g e y (v k.1) (W x) k.2.val
  have h₁ : HasDualOn read r₁ (prefixCost3 g e n₁ Va) := by
    apply (prefix3 hrow hV hi hh hw y M).mono
    unfold prefixCost3
    gcongr
  have h₂ : HasDualOn read r₂ (min (n₁ : ℝ) (2 ^ e) * κ) := by
    have h := collect r₂ (fun i => hκ i.val)
    rw [Fintype.card_coe] at h
    exact h.mono (mul_le_mul_of_nonneg_right
      (le_min (by exact_mod_cast hM) (by exact_mod_cast hM2)) hκ0)
  have h₃ : HasDualOn read r₃ (n₁ * (duration (g + e) * (2 * Sb))) := by
    have h := collect r₃ (fun k => midPair_budget hsc hsc' hS hi hh hw y (v k.1) k.2.val)
    exact h.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by positivity))
  have hz₀ : HasDualOn read z (prefixCost3 g e n₁ Va + min (n₁ : ℝ) (2 ^ e) * κ +
      n₁ * (duration (g + e) * (2 * Sb))) := by
    have h₁₂ : HasDualOn read (fun x => (r₁ x, r₂ x))
        (prefixCost3 g e n₁ Va + min (n₁ : ℝ) (2 ^ e) * κ) := by
      convert joint_dual h₁ h₂
    convert joint_dual h₁₂ h₃
  have hz := finite_dual hz₀
  have hg (d : ↥(univ.image z)) :
      HasDualOn (fiberRead read (finiteLabel z) d) (fun x => gg x.val)
        (n₁ * (duration (g + e) * Sa)) := by
    let Y := Fiber (finiteLabel z) d
    cases isEmpty_or_nonempty Y with
    | inl e' =>
      exact (hasDualOn_of_const _ (fun x _ => (e'.false x).elim)).mono (by positivity)
    | inr e' =>
      obtain ⟨x₀⟩ := e'
      refine (collect (fun x : Y => gg x.val) ?_).mono
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by positivity))
      rintro ⟨j, ⟨i, hmem⟩⟩
      rcases i with i | i
      · have hj : i ∈ M := mem_biUnion.mpr ⟨j, mem_univ _, mem_toLeft.mpr hmem⟩
        have hz' (x : Y) : z x.val = z x₀.val :=
          congrArg Subtype.val (x.property.trans x₀.property.symm)
        have hf := hsa hi hh _ (sufW_local hw i)
          (afterRow y (virt g e (W x₀.val)) i) (v j)
        apply (hf.comap (fun x : Y => x.val)).ofEq
        intro x
        have hr₁ : r₁ x.val = r₁ x₀.val := congrArg (fun t => t.1.1) (hz' x)
        have hr₂ : r₂ x.val ⟨i, hj⟩ = r₂ x₀.val ⟨i, hj⟩ :=
          congrFun (congrArg (fun t => t.1.2) (hz' x)) ⟨i, hj⟩
        change _ = blockScore e y (v j) (blockProd g e (W x.val)) i
        unfold blockScore
        rw [candidate_factor, sufW_node]
        have ha : afterRow y (virt g e (W x.val)) i = afterRow y (virt g e (W x₀.val)) i := by
          funext l
          unfold afterRow
          rw [prefixRows_det e y hr₁ hj]
          change scalar _ (across a a (twoBlock (blockProd g e (W x.val) i))) _ =
            scalar _ (across a a (twoBlock (blockProd g e (W x₀.val) i))) _
          rw [across_twoBlock, across_twoBlock]
          exact congrArg (fun A => scalar _ A _) hr₂
        exact congrArg (fun r => scalar r _ _) ha.symm
      · exact (hasDualOn_of_const _ fun _ _ => rfl).mono (by positivity)
  have hall : HasDualOn read (fun x => (finiteLabel z x, gg x))
      ((prefixCost3 g e n₁ Va + min (n₁ : ℝ) (2 ^ e) * κ +
        n₁ * (duration (g + e) * (2 * Sb))) + n₁ * (duration (g + e) * Sa)) := by
    convert hz.descriptorCompose (T := gg) hg
  unfold valueCost
  refine output_dual hi (by unfold prefixCost3; positivity) hall ?_
  intro x x' he
  simp only [Prod.mk.injEq] at he
  have hzz : z x = z x' := congrArg Subtype.val he.1
  funext j i
  unfold requested
  split_ifs with hmem
  · have e₃ : r₃ x ⟨j, ⟨i, hmem⟩⟩ = r₃ x' ⟨j, ⟨i, hmem⟩⟩ :=
      congrFun (congrArg (fun t => t.2) hzz) _
    have e₄ : gg x ⟨j, ⟨i, hmem⟩⟩ = gg x' ⟨j, ⟨i, hmem⟩⟩ := congrFun he.2 _
    change itemScore e y (v j) (blockProd g e (W x)) i =
      itemScore e y (v j) (blockProd g e (W x')) i
    rw [itemScore_parts, itemScore_parts]
    change midPair g e y (v j) (W x) i = midPair g e y (v j) (W x') i at e₃
    change blockVal g e y (v j) (W x) i = blockVal g e y (v j) (W x') i at e₄
    rw [e₃, e₄]
  · rfl

end MonoidProduct.Tropical.LongProduct
