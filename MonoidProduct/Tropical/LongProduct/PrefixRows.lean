import MonoidProduct.Tropical.LongProduct.LeafFactor
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# Shared prefix rows for a sparse set of leaves

At each active node one row suffices for every query below its right
child. A depth with m marked slots therefore costs at most the norm
of a row times the square root of m, in units of the root duration.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {X I σ : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype σ] [DecidableEq σ] {read : X → I → σ}
  {h H p q : ℕ} {D : ℝ}

private lemma slot_exists (h : ℕ) : Nonempty (Slot h) :=
  Fintype.card_pos_iff.mp (by rw [card_slot]; positivity)

private def combine {R B : Type} (a : B) (f g : R → List B) (i : R ⊕ R) :=
  a :: Sum.elim f g i

private lemma combine_eq {R B : Type} [Nonempty R] {a b : B} {f g u v : R → List B} :
    combine a f g = combine b u v ↔ a = b ∧ f = u ∧ g = v := by
  constructor
  · intro he
    obtain ⟨i⟩ := ‹Nonempty R›
    exact ⟨(List.cons.inj (congrFun he (.inl i))).1,
      funext fun j => (List.cons.inj (congrFun he (.inl j))).2,
      funext fun j => (List.cons.inj (congrFun he (.inr j))).2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Record the boundary entering each right child of an active node. -/
def prefixRows : (h : ℕ) → Finset (Slot h) → (Fin p → Trop) →
    (Slot h → UTrop (p + q)) → Slot h → List (Fin p → Trop)
  | 0, _, _, _, _ => []
  | h + 1, M, u, w, i =>
    let z := advance u (leftBlock p q (node h (fun j => w (Sum.inl j))))
    if M = ∅ then [] else
      combine z
        (prefixRows h (Finset.toLeft (α := Slot h) (β := Slot h) M)
          u (fun j => w (Sum.inl j)))
        (prefixRows h (Finset.toRight (α := Slot h) (β := Slot h) M)
          z (fun j => w (Sum.inr j))) i

/-- An active node records its cut row and both child transcripts. -/
lemma prefixRows_step (M : Finset (Slot h ⊕ Slot h)) (hm : M ≠ ∅)
    (u : Fin p → Trop) (w : Slot (h + 1) → UTrop (p + q)) :
    let z := advance u (leftBlock p q (node h (fun j => w (Sum.inl j))))
    prefixRows (h + 1) M u w =
      combine z (prefixRows h M.toLeft u (fun j => w (Sum.inl j)))
        (prefixRows h M.toRight z (fun j => w (Sum.inr j))) := by
  funext j
  simp only [prefixRows]
  split
  · exact (hm ‹_›).elim
  · rfl

/-- The transcript determines every requested starting row. -/
lemma prefixRows_det (h : ℕ) {M : Finset (Slot h)} (u : Fin p → Trop)
    {w v : Slot h → UTrop (p + q)} (he : prefixRows h M u w = prefixRows h M u v)
    {i : Slot h} (hi : i ∈ M) : beforeRow h u w i = beforeRow h u v i := by
  induction h generalizing u with
  | zero => rfl
  | succ h ih =>
    have : Nonempty (Slot h) := slot_exists h
    change Finset (Slot h ⊕ Slot h) at M
    have hm : M ≠ ∅ := Finset.ne_empty_of_mem hi
    have hs := (prefixRows_step M hm u w).symm.trans (he.trans (prefixRows_step M hm u v))
    obtain ⟨hz, hl, hr⟩ := combine_eq.mp hs
    change Slot h ⊕ Slot h at i
    cases i with
    | inl i => exact ih u hl (mem_toLeft.mpr hi)
    | inr i =>
      rw [hz] at hr
      simp only [beforeRow, Sum.elim_inr, hz]
      exact ih _ hr (mem_toRight.mpr hi)

/-- Normalized charge to collect rows strictly before the requested slots. -/
def prefixCost (h m : ℕ) (D : ℝ) := (h : ℝ) * duration h * √(m : ℝ) * D

private lemma prefix_bound {m l r : ℕ} (h : ℕ) (hm : 0 < m)
    (hnum : l + r = m) (hd : 0 ≤ D) :
    duration h * D + (prefixCost h l D + prefixCost h r D) ≤ prefixCost (h + 1) m D := by
  have ht := duration_pos h
  have hs : √(l : ℝ) + √(r : ℝ) ≤ √2 * √(m : ℝ) := by
    rw [← sqrt_mul (by norm_num)]
    refine (le_sqrt (by positivity) (by positivity)).mpr ?_
    have he : (l : ℝ) + r = m := by exact_mod_cast hnum
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) l), sq_sqrt (Nat.cast_nonneg (α := ℝ) r),
      sq_nonneg (√(l : ℝ) - √(r : ℝ))]
  have h1 : 1 ≤ √2 * √(m : ℝ) := one_le_mul_of_one_le_of_one_le
    (one_le_sqrt.mpr (by norm_num)) (one_le_sqrt.mpr (by exact_mod_cast hm))
  have he : duration (h + 1) = duration h * √2 := by
    unfold duration
    rw [pow_succ, sqrt_mul (by positivity)]
  unfold prefixCost
  rw [he]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg ht.le hd),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ (h : ℝ) * duration h * D by positivity)]

/-- Adaptive composition followed by a lossless change of transcript. -/
lemma adaptive_ker {O P Z : Type} [Fintype O] [DecidableEq O]
    [DecidableEq P] [DecidableEq Z] {d : X → O} {g : X → P} {f : X → Z} {a b c : ℝ}
    (hd : HasDualOn read d a)
    (ht : ∀ v, HasDualOn (fiberRead read d v) (fun x => g x.val) b)
    (hc : a + b ≤ c) (he : ∀ x y, (d x, g x) = (d y, g y) ↔ f x = f y) :
    HasDualOn read f c :=
  ((hd.descriptorCompose (T := g) ht).ofKer he).mono hc

/-- All requested prefix rows in one adaptive computation. -/
theorem prefix_budget (hb : RowBudget I σ H p D) (hd : 0 ≤ D)
    (hi : Function.Injective read) (hh : h ≤ H) {W : X → Slot h → UTrop (p + q)}
    (hw : LocalTree read W) (u : Fin p → Trop) (M : Finset (Slot h)) :
    HasDualOn read (fun x => prefixRows h M u (W x)) (prefixCost h M.card D) := by
  induction h generalizing X u with
  | zero =>
    rw [show prefixCost 0 M.card D = 0 by simp [prefixCost]]
    exact hasDualOn_of_const _ fun _ _ => rfl
  | succ h ih =>
    have : Nonempty (Slot h) := slot_exists h
    by_cases hm : M = ∅
    · subst M
      rw [show prefixCost (h + 1) (∅ : Finset (Slot (h + 1))).card D = 0 by simp [prefixCost]]
      exact hasDualOn_of_const _ fun x y => funext fun j => by simp [prefixRows]
    change Finset (Slot h ⊕ Slot h) at M
    let L (x : X) (i : Slot h) := W x (Sum.inl i)
    let R (x : X) (j : Slot h) := W x (Sum.inr j)
    let z (x : X) := advance u (leftBlock p q (node h (L x)))
    let T (x : X) := (prefixRows h M.toLeft u (L x), prefixRows h M.toRight (z x) (R x))
    have hl : LocalTree read L := fun i => hw (.inl i)
    have hz := finite_dual (row_block hb hi (by omega) hl (leftBlock p q) u)
    have ht (d : ↥(univ.image z)) :
        HasDualOn (fiberRead read (finiteLabel z) d) (fun x => T x.val)
          (prefixCost h M.toLeft.card D + prefixCost h M.toRight.card D) := by
      have hf := injective_fiber (g := finiteLabel z) hi d
      have ha : LocalTree (fiberRead read (finiteLabel z) d) (fun x => L x.val) := by
        intro j
        obtain ⟨i, he⟩ := hw (.inl j)
        exact ⟨i, fun x y e => he x.val y.val e⟩
      have hb' : LocalTree (fiberRead read (finiteLabel z) d) (fun x => R x.val) := by
        intro j
        obtain ⟨i, he⟩ := hw (.inr j)
        exact ⟨i, fun x y e => he x.val y.val e⟩
      apply (joint_dual (ih hf (by omega) ha u M.toLeft)
        (ih hf (by omega) hb' d.val M.toRight)).ofEq
      intro x
      have he : z x.val = d.val := congrArg Subtype.val x.property
      simp [T, he]
    refine adaptive_ker (d := finiteLabel z) (g := T) hz ht
      (prefix_bound h (card_pos.mpr (nonempty_iff_ne_empty.mpr hm))
        card_toLeft_add_card_toRight hd) ?_
    intro x y
    have ex := prefixRows_step M hm u (W x)
    have ey := prefixRows_step M hm u (W y)
    exact (show (finiteLabel z x, T x) = (finiteLabel z y, T y) ↔
      combine (z x) (T x).1 (T x).2 = combine (z y) (T y).1 (T y).2 by
      simp only [combine_eq, Prod.mk.injEq, Subtype.ext_iff, finiteLabel, T]).trans
      ⟨fun e => ex.trans (e.trans ey.symm), fun e => ex.symm.trans (e.trans ey)⟩

end MonoidProduct.Tropical.LongProduct
