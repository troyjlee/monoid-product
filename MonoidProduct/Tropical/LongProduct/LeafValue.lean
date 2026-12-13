import MonoidProduct.Tropical.LongProduct.Threshold
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# Numerical scores on specified leaves

Follow a single branch of the time recursion. Retain the entire boundary
history until the bottom, so that adaptive composition charges exactly
the sum of successive costs. Project to the numerical scores only once.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {X I σ : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype σ] [DecidableEq σ] {read : X → I → σ}
  {h H p q s : ℕ} {C : ℝ}

private abbrev History (p q : ℕ) := List ((Fin p → Trop) × (Fin q → Trop)) × Trop

private def cons (d : (Fin p → Trop) × (Fin q → Trop)) (z : History p q) : History p q :=
  (d :: z.1, z.2)

private def record : (h : ℕ) → (Fin p → Trop) → (Fin q → Trop) →
    (Slot h → UTrop (p + q)) → Slot h → History p q
  | 0, u, v, w, _ => ([], scalar u (across p q (w ())) v)
  | h + 1, u, v, w, i => cons (boundary u v h w)
    (Sum.elim
      (record h u (boundary u v h w).2 (fun j => w (Sum.inl j)))
      (record h (boundary u v h w).1 v (fun j => w (Sum.inr j))) i)

private lemma record_value (h : ℕ) (u : Fin p → Trop) (v : Fin q → Trop)
    (w : Slot h → UTrop (p + q)) (i : Slot h) :
    (record h u v w i).2 = candidate h u v w i := by
  induction h generalizing u v with
  | zero => rfl
  | succ h ih =>
    change Slot h ⊕ Slot h at i
    cases i <;> simp [record, cons, candidate, ih]

private lemma recode_after {O P Z : Type} [Fintype O] [DecidableEq O]
    [DecidableEq P] [DecidableEq Z] {D : X → O} {g : X → P} {f : X → Z} {a b c : ℝ}
    (hd : HasDualOn read D a)
    (ht : ∀ d, HasDualOn (fiberRead read D d) (fun x => g x.val) b)
    (hc : a + b ≤ c) (he : ∀ x y, (D x, g x) = (D y, g y) ↔ f x = f y) :
    HasDualOn read f c := by
  exact ((hd.descriptorCompose (T := g) ht).ofKer he).mono hc

private lemma record_dual (hl : ScalarBudget I σ H p C) (hr : ScalarBudget I σ H q C)
    (hC : 0 ≤ C) (hi : Function.Injective read) (hh : h ≤ H)
    {W : X → Slot h → UTrop (p + q)} (hw : LocalTree read W)
    (u : Fin p → Trop) (v : Fin q → Trop) (i : Slot h) :
    HasDualOn read (fun x => record h u v (W x) i)
      (duration h * (3 + h * boundaryCost p q C)) := by
  induction h generalizing X u v with
  | zero =>
    obtain ⟨j, hj⟩ := hw ()
    rw [show duration 0 * (3 + (↑(0 : ℕ) : ℝ) * boundaryCost p q C) = 3 * 1 by
      simp [duration]]
    apply output_dual hi zero_le_one (query_letter read j)
    intro x y hxy
    simp [record, hj x y hxy]
  | succ h ih =>
    let D := fun x => boundary u v h (W x)
    let T (x : X) : History p q := Sum.elim
      (record h u (D x).2 (fun j => W x (Sum.inl j)))
      (record h (D x).1 v (fun j => W x (Sum.inr j))) i
    have hd := finite_dual (boundary_budget hl hr hi (by omega) hw u v)
    have ht (d : ↥(univ.image D)) :
        HasDualOn (fiberRead read (finiteLabel D) d) (fun x => T x.val)
          (duration h * (3 + h * boundaryCost p q C)) := by
      let Y := Fiber (finiteLabel D) d
      have he (x : Y) : D x.val = d.val := congrArg Subtype.val x.property
      have hf := injective_fiber (g := finiteLabel D) hi d
      change Slot h ⊕ Slot h at i
      cases i with
      | inl j =>
        have hv : LocalTree (h := h) (fiberRead read (finiteLabel D) d)
            (fun x k => W x.val (Sum.inl k)) := by
          intro k
          obtain ⟨l, he'⟩ := hw (.inl k)
          exact ⟨l, fun x y e => he' x.val y.val e⟩
        apply (ih hf (by omega) hv u d.val.2 j).ofEq
        intro x
        simp [T, he x]
      | inr j =>
        have hv : LocalTree (h := h) (fiberRead read (finiteLabel D) d)
            (fun x k => W x.val (Sum.inr k)) := by
          intro k
          obtain ⟨l, he'⟩ := hw (.inr k)
          exact ⟨l, fun x y e => he' x.val y.val e⟩
        apply (ih hf (by omega) hv d.val.1 v j).ofEq
        intro x
        simp [T, he x]
    refine recode_after (g := T) hd ht ?_ ?_
    · unfold boundaryCost
      push_cast
      apply le_trans _ (mul_le_mul_of_nonneg_right (duration_mono (Nat.le_succ h))
        (by positivity))
      exact le_of_eq (by ring)
    · intro x y
      change (finiteLabel D x, T x) = (finiteLabel D y, T y) ↔
        cons (D x) (T x) = cons (D y) (T y)
      simp only [cons, Prod.mk.injEq, List.cons.injEq, Subtype.ext_iff, finiteLabel]
      simp [← Prod.ext_iff, and_assoc]

/-- The specified-list primitive for the scalar crossing algorithm.
The only dependence on the list size is linear. -/
theorem values_of_halves (hl : ScalarBudget I σ H p C) (hr : ScalarBudget I σ H q C)
    (hC : 0 ≤ C) (hi : Function.Injective read) (hh : h ≤ H)
    {W : X → Slot h → UTrop (p + q)} (hw : LocalTree read W)
    (u : Fin p → Trop) (v : Fin q → Trop) (s : ℕ) :
    ValueBudget read (oneColumn W u v) s
      (3 * (s * (duration h * (3 + h * boundaryCost p q C)))) := by
  intro U hU
  let g (x : X) (i : ↥(U ())) := record h u v (W x) i.val
  have hg := collect g (fun i => record_dual hl hr hC hi hh hw u v i.val)
  have hn : 0 ≤ duration h * (3 + h * boundaryCost p q C) := by
    have hd := duration_pos h
    unfold boundaryCost
    positivity
  have hc : (Fintype.card ↥(U ()) : ℝ) ≤ s := by
    rw [Fintype.card_coe]
    exact_mod_cast hU ()
  apply output_dual hi (by positivity) (hg.mono (mul_le_mul_of_nonneg_right hc hn))
  intro x y he
  funext j i
  cases j
  unfold requested
  split_ifs with hmem
  · have e := congrArg Prod.snd (congrFun he ⟨i, hmem⟩)
    simpa [g, record_value, oneColumn] using e
  · rfl

end MonoidProduct.Tropical.LongProduct
