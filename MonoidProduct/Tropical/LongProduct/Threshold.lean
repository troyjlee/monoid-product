import MonoidProduct.Tropical.LongProduct.TreeCost
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# Realization of the masked test tree

At each time split compute the two public contexts on the fibre.
The only remaining operation is a two-way OR. The mask can be an
arbitrary subset of time slots.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {X I σ : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype σ] [DecidableEq σ] {read : X → I → σ}
  {h H p q : ℕ} {C : ℝ}

/-- Cost of updating the two contexts, measured per square root of time. -/
def boundaryCost (p q : ℕ) (C : ℝ) := ((p : ℝ) + q) * C

/-- Accept if any selected crossing exceeds the threshold. -/
def detect (u : Fin p → Trop) (v : Fin q → Trop) (R : Slot h → Prop)
    (t : Trop) (w : Slot h → UTrop (p + q)) : Bool :=
  decide (∃ i, R i ∧ t < candidate h u v w i)

/-- Restriction to a descriptor fibre preserves read injectivity. -/
lemma injective_fiber {O : Type} [DecidableEq O] {g : X → O}
    (hr : Function.Injective read) (d : O) : Function.Injective (fiberRead read g d) :=
  fun _ _ he => Subtype.ext (hr he)

/-- Cost of both boundary vectors at every time cut. This permits
vector and componentwise implementations of the same masked test. -/
def CutBudget (I σ : Type) [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ]
    (H p q : ℕ) (C : ℝ) : Prop :=
  ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {r : Y → I → σ} {h : ℕ},
    Function.Injective r → h + 1 ≤ H → ∀ W : Y → Slot (h + 1) → UTrop (p + q),
    LocalTree r W → ∀ u v, HasDualOn r (fun y => boundary u v h (W y)) (duration h * C)

/-- All masked comparisons in the two-block construction have the
binary test decomposition, with no middle costs. -/
theorem detect_with
    (hC : 0 ≤ C) (hb : CutBudget I σ H p q C) (hi : Function.Injective read) (hh : h ≤ H)
    {W : X → Slot h → UTrop (p + q)} (hw : LocalTree read W)
    (u : Fin p → Trop) (v : Fin q → Trop) (R : Slot h → Prop) (t : Trop) :
    TestTree 0 C 1 h read (fun x => detect u v R t (W x)) := by
  induction h generalizing X u v with
  | zero =>
    rw [TestTree]
    obtain ⟨i, he⟩ := hw ()
    apply bool_of_determined (query_letter read i)
    intro x y hxy
    have he' : W x = W y := by
      funext j
      change Unit at j
      cases j
      exact he x y hxy
    rw [he']
  | succ h ih =>
    let D := fun x => boundary u v h (W x)
    have hd := finite_dual (hb hi hh W hw u v)
    rw [TestTree]
    refine ⟨_, inferInstance, inferInstance, finiteLabel D,
      hd.mono (mul_le_mul_of_nonneg_right (duration_mono (Nat.le_succ h)) (by positivity)), ?_⟩
    intro d
    let Y := Fiber (finiteLabel D) d
    let L : Y → Slot h → UTrop (p + q) := fun x i => W x.val (Sum.inl i)
    let U : Y → Slot h → UTrop (p + q) := fun x i => W x.val (Sum.inr i)
    let a := fun x => detect u d.val.2 (fun i => R (Sum.inl i)) t (L x)
    let b := fun x => detect d.val.1 v (fun i => R (Sum.inr i)) t (U x)
    let bits (x : Y) : Bool ⊕ Fin 0 → Bool :=
      Sum.elim (fun z => if z then a x else b x) Fin.elim0
    refine ⟨bits, ?_, ?_, fun i => Fin.elim0 i⟩
    · intro x
      have he : boundary u v h (W x.val) = d.val := congrArg Subtype.val x.property
      apply Bool.eq_iff_iff.mpr
      simp only [detect, anyBit, decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi', hv⟩
        change Slot h ⊕ Slot h at i
        rcases i with i | i
        · refine ⟨.inl true, ?_⟩
          change a x = true
          apply decide_eq_true
          exact ⟨i, hi', by simpa [candidate, he, L] using hv⟩
        · refine ⟨.inl false, ?_⟩
          change b x = true
          apply decide_eq_true
          exact ⟨i, hi', by simpa [candidate, he, U] using hv⟩
      · rintro ⟨(z | i), hz⟩
        · cases z
          · change b x = true at hz
            unfold b detect at hz
            obtain ⟨i, hi', hv⟩ := of_decide_eq_true hz
            exact ⟨Sum.inr i, hi', by simpa [candidate, he, U] using hv⟩
          · change a x = true at hz
            unfold a detect at hz
            obtain ⟨i, hi', hv⟩ := of_decide_eq_true hz
            exact ⟨Sum.inl i, hi', by simpa [candidate, he, L] using hv⟩
        · exact Fin.elim0 i
    · have hf := injective_fiber (g := finiteLabel D) hi d
      intro z
      cases z
      · have hv : LocalTree (fiberRead read (finiteLabel D) d) U := by
          intro j
          obtain ⟨i, hi'⟩ := hw (.inr j)
          exact ⟨i, fun x y h => hi' x.val y.val h⟩
        exact ih hf (by omega) hv d.val.1 v (fun i => R (Sum.inr i))
      · have hv : LocalTree (fiberRead read (finiteLabel D) d) L := by
          intro j
          obtain ⟨i, hi'⟩ := hw (.inl j)
          exact ⟨i, fun x y h => hi' x.val y.val h⟩
        exact ih hf (by omega) hv u d.val.2 (fun i => R (Sum.inl i))

/-- All masked comparisons in the two-block construction have the
binary test decomposition, with no middle costs. -/
theorem detect_tree (hl : ScalarBudget I σ H p C) (hr : ScalarBudget I σ H q C)
    (hC : 0 ≤ C) (hi : Function.Injective read) (hh : h ≤ H)
    {W : X → Slot h → UTrop (p + q)} (hw : LocalTree read W)
    (u : Fin p → Trop) (v : Fin q → Trop) (R : Slot h → Prop) (t : Trop) :
    TestTree 0 (boundaryCost p q C) 1 h read (fun x => detect u v R t (W x)) := by
  apply detect_with (H := H) (by unfold boundaryCost; positivity) _ hi hh hw
  intro Y inst dec r h hi hh W hw
  exact boundary_budget hl hr hi (by omega) hw

/-- One column of candidate values for use with numerical batching. -/
def oneColumn (W : X → Slot h → UTrop (p + q)) (u : Fin p → Trop) (v : Fin q → Trop)
    (x : X) (i : Slot h) (_ : Unit) := candidate h u v (W x) i

/-- The masked comparison budget on an actual product tree. -/
theorem masks_of_halves (hl : ScalarBudget I σ H p C) (hr : ScalarBudget I σ H q C)
    (hC : 0 ≤ C) (hi : Function.Injective read) (hh : h ≤ H)
    {W : X → Slot h → UTrop (p + q)} (hw : LocalTree read W)
    (u : Fin p → Trop) (v : Fin q → Trop) :
    MaskBudget read (oneColumn W u v) (duration h * (1 + h * boundaryCost p q C)) := by
  intro M c
  have ht := detect_tree hl hr hC hi hh hw u v (fun i => i ∈ M) (c ())
  have hd := ht.dual (by unfold boundaryCost; positivity) (by norm_num)
  have he : testCost 0 h (boundaryCost p q C) 1 =
      duration h * (1 + h * boundaryCost p q C) := by simp [testCost, duration]
  rw [he] at hd
  have e (x : X) :
      detect u v (fun i => i ∈ M) (c ()) (W x) =
        decide (c () < masked (oneColumn W u v) M x ()) := by
    apply Bool.eq_iff_iff.mpr
    simp [detect, oneColumn, masked, Finset.lt_sup_iff]
  apply hd.ofKer
  intro x y
  rw [e x, e y]
  exact ⟨fun h => funext fun j => by cases j; exact h, fun h => congrFun h ()⟩

end MonoidProduct.Tropical.LongProduct
