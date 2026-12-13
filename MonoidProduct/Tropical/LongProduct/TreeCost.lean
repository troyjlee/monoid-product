import MonoidProduct.Tropical.LongProduct.Batches
import MonoidProduct.Tropical.LongProduct.TimeTree
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# Query certificates for a complete product tree

The alphabet returned by a query is finite. Derived numerical outputs
need not have finite type, so descriptors use their actual range.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {X I σ O P : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype σ] [DecidableEq σ] [DecidableEq O] [DecidableEq P] {read : X → I → σ}
  {h H p q k : ℕ} {a b C : ℝ}

/-- A known coordinate has a unit-cost dual. -/
lemma query_letter (read : X → I → σ) (i : I) :
    HasDualOn read (fun x => read x i) 1 := by
  let u (_ : X) (j : I) (_ : Unit) : ℝ := if j = i then 1 else 0
  have hc (x : X) : ∑ j, ∑ k, u x j k * u x j k ≤ 1 := by simp [u]
  refine ⟨Unit, inferInstance, ⟨u, u, ?_⟩, hc, hc⟩
  intro x y
  rw [sum_eq_single i]
  · simp [u]
  · intro j _ hj; simp [u, hj]
  · simp

/-- Jointly compute a finite family without assuming a finite ambient output type. -/
lemma collect {J : Type} [Fintype J] [Nonempty O] (f : X → J → O)
    (hf : ∀ j, HasDualOn read (fun x => f x j) a) :
    HasDualOn read f (Fintype.card J * a) := by
  obtain ⟨o⟩ := ‹Nonempty O›
  let S := insert o (univ.image (fun p : X × J => f p.1 p.2))
  let e := Fintype.equivFin J
  let g (i : Fin (Fintype.card J)) (x : X) : ↥S :=
    ⟨f x (e.symm i), mem_insert_of_mem (mem_image.mpr ⟨(x, e.symm i), mem_univ _, rfl⟩)⟩
  have hg (i) : HasDualOn read (g i) a :=
    (hf (e.symm i)).ofKer fun x y => (Subtype.ext_iff (a1 := g i x) (a2 := g i y)).symm
  apply (hasDualOn_family g ⟨o, mem_insert_self _ _⟩ hg).ofKer
  intro x y
  constructor
  · intro he
    funext j
    have h : f x (e.symm (e j)) = f y (e.symm (e j)) :=
      congrArg Subtype.val (congrFun he (e j))
    simpa using h
  · intro he
    exact funext fun i => Subtype.ext (congrFun he _)

/-- Compress a descriptor to its finite range on the current input set. -/
def finiteLabel (g : X → O) (x : X) : ↥(univ.image g) := ⟨g x, mem_image_of_mem g (mem_univ x)⟩

/-- Restricting the output type to its actual finite range preserves cost. -/
lemma finite_dual {g : X → O} (hg : HasDualOn read g a) :
    HasDualOn read (finiteLabel g) a :=
  hg.ofKer fun x y => (Subtype.ext_iff (a1 := finiteLabel g x) (a2 := finiteLabel g y)).symm

/-- The joint output costs the sum, including for real-valued outputs. -/
lemma joint_dual {g : X → O} {f : X → P} (hg : HasDualOn read g a)
    (hf : HasDualOn read f b) :
    HasDualOn read (fun x => (g x, f x)) (a + b) := by
  apply ((finite_dual hg).pair hf).ofKer
  intro x y
  simp only [Prod.mk.injEq]
  exact and_congr (Subtype.ext_iff (a1 := finiteLabel g x) (a2 := finiteLabel g y)) Iff.rfl

/-- Time normalization for a dyadic interval. -/
def duration (h : ℕ) := √((2 : ℝ) ^ h)

/-- The square-root time normalization is always positive. -/
lemma duration_pos (h : ℕ) : 0 < duration h := by unfold duration; positivity

/-- Square-root time is monotone in the height of the tree. -/
lemma duration_mono {i j : ℕ} (h : i ≤ j) : duration i ≤ duration j :=
  sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) h)

/-- Scalar cost bound uniform over time heights, boundary vectors and
all finite read promises on a fixed physical query alphabet. -/
def ScalarBudget (I σ : Type) [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ]
    (H k : ℕ) (C : ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {read : X → I → σ},
    Function.Injective read → ∀ {h : ℕ}, h ≤ H → ∀ W : X → Slot h → UTrop k,
    LocalTree read W → ∀ u v : Fin k → Trop,
    HasDualOn read (fun x => scalar u (node h (W x)).val v) (duration h * C)

/-- Scalar calls on a homomorphic image keep the original read oracle. -/
lemma block_budget {r : ℕ} (hb : ScalarBudget I σ H r C)
    (hr : Function.Injective read) (hh : h ≤ H) {W : X → Slot h → UTrop k}
    (hw : LocalTree read W) (f : UTrop k →* UTrop r) (u v : Fin r → Trop) :
    HasDualOn read (fun x => scalar u (f (node h (W x))).val v) (duration h * C) := by
  let V (x : X) (i : Slot h) := f (W x i)
  have hv : LocalTree read V := by
    intro j
    obtain ⟨i, hi⟩ := hw j
    exact ⟨i, fun x y h => congrArg f (hi x y h)⟩
  exact (hb hr hh V hv u v).ofEq fun x => by simp [V, node_map]

/-- A single cut costs p + q narrower scalar calls. The two vectors
are used by the time recursion without learning the full subproducts. -/
lemma boundary_budget (hl : ScalarBudget I σ H p C) (hr : ScalarBudget I σ H q C)
    (hi : Function.Injective read) (hh : h ≤ H)
    {W : X → Slot (h + 1) → UTrop (p + q)} (hw : LocalTree read W)
    (u : Fin p → Trop) (v : Fin q → Trop) :
    HasDualOn read (fun x => boundary u v h (W x))
      (duration h * (((p : ℝ) + q) * C)) := by
  have h₁ : LocalTree read (h := h) (fun x i => W x (Sum.inl i)) := fun j => hw (.inl j)
  have h₂ : LocalTree read (h := h) (fun x i => W x (Sum.inr i)) := fun j => hw (.inr j)
  have hx := collect (fun x => (boundary u v h (W x)).1)
    (fun i => block_budget hl hi hh h₁ (leftBlock p q) u (point i))
  have hy := collect (fun x => (boundary u v h (W x)).2)
    (fun j => block_budget hr hi hh h₂ (rightBlock p q) (point j) v)
  refine (joint_dual hx hy).mono ?_
  rw [Fintype.card_fin, Fintype.card_fin]
  exact le_of_eq (by ring)

end MonoidProduct.Tropical.LongProduct
