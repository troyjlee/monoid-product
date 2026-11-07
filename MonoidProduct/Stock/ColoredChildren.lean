import MonoidProduct.Stock.ColoredGeometryErasure
import MonoidProduct.Infix.SeparatorChildren

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Concrete stochastic-weighted child vectors for colored inversion

The full shared preparation label fixes the two positive norm weights. On
negative inputs both physical children are used. On positive inputs the first
positive child is selected from the input and primary interval only, without
looking at the auxiliary sample. Reciprocal vector scales therefore cancel
exactly on each shared label.
-/
namespace MonoidProduct.ColoredInversion
open Matrix QuantumQueryComplexity
open MonoidProduct.Infix
open scoped Matrix BigOperators

/-- A finite one-family oriented dual on actual full-record inputs. -/
structure ColoredFamily (n : ℕ) (V : Type) where
  /-- Finite vector workspace. -/
  dim : Type
  /-- Enumeration of vector coordinates. -/
  fintypeDim : Fintype dim
  /-- Query vectors at physical positions. -/
  vec : CWord n V → Fin n → dim → ℝ

attribute [instance] ColoredFamily.fintypeDim

variable {V : Type} [Fintype V] [LinearOrder V] {n : ℕ}

/-- Squared inputwise load of one colored vector family. -/
def ColoredFamily.load (F : ColoredFamily n V) (x : CWord n V) : ℝ :=
  ∑ i, ∑ a, F.vec x i a * F.vec x i a

/-- Exact positive-negative adversary feasibility. -/
def ColoredFamily.Feasible (F : ColoredFamily n V) : Prop :=
  ∀ x y, CIP n x = true → CIP n y = false → filteredSum F.vec F.vec x y = 1

/-- Every actual vector load is nonnegative. -/
theorem ColoredFamily.load_nonneg (F : ColoredFamily n V) (x : CWord n V) : 0 ≤ F.load x :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))

/-- Physical embedding of the child strictly before the erased interval. -/
def childLeftIndex (l : ℕ) (hl : l ≤ n) (i : Fin l) : Fin n := ⟨i.val, by omega⟩

/-- Physical embedding of the child strictly after the erased interval. -/
def childRightIndex (r : ℕ) (i : Fin (n - r)) : Fin n := ⟨r + i.val, by omega⟩

/-- Both child embeddings are injective. -/
theorem childLeftIndex_injective (l : ℕ) (hl : l ≤ n) : Function.Injective (childLeftIndex l hl) := by
  intro i j h
  exact Fin.ext (congrArg (fun z : Fin n => z.val) h)

/-- The suffix child embedding is injective. -/
theorem childRightIndex_injective (r : ℕ) : Function.Injective (childRightIndex (n := n) r) := by
  intro i j h
  apply Fin.ext
  have hh := congrArg Fin.val h
  dsimp [childRightIndex] at hh
  omega

/-- The prefix child as a genuine smaller full-record input. -/
def childLeftWord (l : ℕ) (hl : l ≤ n) (x : CWord n V) : CWord l V := x ∘ childLeftIndex l hl

/-- The suffix child as a genuine smaller full-record input. -/
def childRightWord (r : ℕ) (x : CWord n V) : CWord (n - r) V := x ∘ childRightIndex r

/-- These concrete child coordinates agree with the geometry's actual subwords. -/
theorem childLeftWord_eq_subword (l : ℕ) (hl : l ≤ n) (x : CWord n V) :
    childLeftWord l hl x = subword x 0 l hl := by
  funext i
  simp [childLeftWord, childLeftIndex, subword]

/-- The concrete suffix agrees with the geometry's subword. -/
theorem childRightWord_eq_subword (r : ℕ) (x : CWord n V) :
    childRightWord r x = subword x r n le_rfl := rfl

/-- The chosen positive child depends on the primary interval, never the weights. -/
noncomputable def leftScale (l : ℕ) (hl : l ≤ n) (γ : ℝ) (x : CWord n V) : ℝ :=
  if CIP n x then if CIP l (childLeftWord l hl x) then 1 / Real.sqrt γ else 0
  else Real.sqrt γ

/-- The right child is chosen on a positive input only when the left is negative. -/
noncomputable def rightScale (l : ℕ) (hl : l ≤ n) (γ : ℝ) (x : CWord n V) : ℝ :=
  if CIP n x then if CIP l (childLeftWord l hl x) then 0 else 1 / Real.sqrt γ
  else Real.sqrt γ

/-- Explicit orthogonal sum of the two physically embedded child vector families. -/
noncomputable abbrev erasureFamily (l r : ℕ) (hl : l ≤ n) (γL γR : ℝ)
    (L : ColoredFamily l V) (R : ColoredFamily (n - r) V) : ColoredFamily n V where
  dim := L.dim ⊕ R.dim
  fintypeDim := inferInstance
  vec x i := Sum.elim
    (fun a => leftScale l hl γL x * liftFamily (childLeftIndex l hl) L.vec x i a)
    (fun a => rightScale l hl γR x * liftFamily (childRightIndex r) R.vec x i a)

/-- Orthogonal child workspaces add their scaled squared loads exactly. -/
theorem erasureFamily_load (l r : ℕ) (hl : l ≤ n) (γL γR : ℝ)
    (L : ColoredFamily l V) (R : ColoredFamily (n - r) V) (x : CWord n V) :
    (erasureFamily l r hl γL γR L R).load x =
      leftScale l hl γL x ^ 2 * L.load (childLeftWord l hl x) +
      rightScale l hl γR x ^ 2 * R.load (childRightWord r x) := by
  simp only [ColoredFamily.load, erasureFamily, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp_rw [show ∀ (c a : ℝ), c * a * (c * a) = c ^ 2 * (a * a) by intros; ring]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    load_liftFamily (childLeftIndex_injective l hl), load_liftFamily (childRightIndex_injective r)]
  rfl

/-- The physical query filters preserve the two exact child constraints. -/
theorem erasureFamily_filteredSum (l r : ℕ) (hl : l ≤ n) (γL γR : ℝ)
    (L : ColoredFamily l V) (R : ColoredFamily (n - r) V) (x y : CWord n V) :
    filteredSum (erasureFamily l r hl γL γR L R).vec (erasureFamily l r hl γL γR L R).vec x y =
      leftScale l hl γL x * leftScale l hl γL y * filteredSum L.vec L.vec
        (childLeftWord l hl x) (childLeftWord l hl y) +
      rightScale l hl γR x * rightScale l hl γR y * filteredSum R.vec R.vec
        (childRightWord r x) (childRightWord r y) := by
  have hterm (i : Fin n) :
      (if x i = y i then 0 else ∑ a,
        (erasureFamily l r hl γL γR L R).vec x i a * (erasureFamily l r hl γL γR L R).vec y i a) =
      leftScale l hl γL x * leftScale l hl γL y *
        (if x i = y i then 0 else ∑ a,
          liftFamily (childLeftIndex l hl) L.vec x i a * liftFamily (childLeftIndex l hl) L.vec y i a) +
      rightScale l hl γR x * rightScale l hl γR y *
        (if x i = y i then 0 else ∑ a,
          liftFamily (childRightIndex r) R.vec x i a * liftFamily (childRightIndex r) R.vec y i a) := by
    split_ifs
    · ring
    · simp only [erasureFamily, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro a _ <;> ring
  simp only [filteredSum, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  change _ * filteredSum (liftFamily (childLeftIndex l hl) L.vec) (liftFamily (childLeftIndex l hl) L.vec) x y +
    _ * filteredSum (liftFamily (childRightIndex r) R.vec) (liftFamily (childRightIndex r) R.vec) x y = _
  rw [filteredSum_liftFamily (childLeftIndex_injective l hl),
    filteredSum_liftFamily (childRightIndex_injective r)]
  rfl

/-- The actual erasure family satisfies the exact oriented constraint on every
common valid erasure label. The auxiliary weights only need to be positive. -/
theorem erasureFamily_constraint (l r : ℕ) (hl : l ≤ n) {γL γR : ℝ}
    (hγL : 0 < γL) (hγR : 0 < γR)
    {L : ColoredFamily l V} {R : ColoredFamily (n - r) V}
    (hL : L.Feasible) (hR : R.Feasible) {x y : CWord n V}
    (hxguard : Guarded x l r) (hyguard : Guarded y l r)
    (hx : CIP n x = true) (hy : CIP n y = false) :
    filteredSum (erasureFamily l r hl γL γR L R).vec (erasureFamily l r hl γL γR L R).vec x y = 1 := by
  have hxe := guarded_erasure_cip x hxguard
  have hye := guarded_erasure_cip y hyguard
  rw [← childLeftWord_eq_subword l hl, ← childRightWord_eq_subword r] at hxe hye
  have hyn : CIP l (childLeftWord l hl y) = false ∧ CIP (n - r) (childRightWord r y) = false := by
    rw [hy] at hye
    exact Bool.or_eq_false_iff.mp hye.symm
  rw [erasureFamily_filteredSum]
  by_cases hxl : CIP l (childLeftWord l hl x) = true
  · simp only [leftScale, rightScale, hx, hy, hxl, ite_true, Bool.false_eq_true, ite_false,
      zero_mul, add_zero]
    rw [hL _ _ hxl hyn.1]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hγL)]
  · have hxl' : CIP l (childLeftWord l hl x) = false := Bool.eq_false_iff.mpr hxl
    have hxr : CIP (n - r) (childRightWord r x) = true := by simpa [hx, hxl'] using hxe.symm
    simp only [leftScale, rightScale, hx, hy, hxl', ite_true, Bool.false_eq_true, ite_false,
      zero_mul, zero_add]
    rw [hR _ _ hxr hyn.2]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hγR)]

/-- Negative inputs incur the sum of the two norm-weighted child loads. -/
theorem erasureFamily_negative_load (l r : ℕ) (hl : l ≤ n) {γL γR : ℝ}
    (hγL : 0 ≤ γL) (hγR : 0 ≤ γR) (L : ColoredFamily l V) (R : ColoredFamily (n - r) V)
    (x : CWord n V) (hx : CIP n x = false) :
    (erasureFamily l r hl γL γR L R).load x =
      γL * L.load (childLeftWord l hl x) + γR * R.load (childRightWord r x) := by
  rw [erasureFamily_load]
  simp [leftScale, rightScale, hx, Real.sq_sqrt hγL, Real.sq_sqrt hγR]

/-- Positive inputs incur precisely the reciprocal norm-weight of the selected
child; the selected branch is independent of the auxiliary samples. -/
theorem erasureFamily_positive_load (l r : ℕ) (hl : l ≤ n) {γL γR : ℝ}
    (hγL : 0 ≤ γL) (hγR : 0 ≤ γR) (L : ColoredFamily l V) (R : ColoredFamily (n - r) V)
    (x : CWord n V) (hx : CIP n x = true) :
    (erasureFamily l r hl γL γR L R).load x =
      if CIP l (childLeftWord l hl x) then L.load (childLeftWord l hl x) / γL
      else R.load (childRightWord r x) / γR := by
  rw [erasureFamily_load]
  by_cases h : CIP l (childLeftWord l hl x) = true
  · simp [leftScale, rightScale, hx, h, div_pow, Real.sq_sqrt hγL, div_eq_mul_inv, mul_comm]
  · simp [leftScale, rightScale, hx, h, div_pow, Real.sq_sqrt hγR, div_eq_mul_inv, mul_comm]

/-- The explicit one-family query Gram matrix. -/
noncomputable def ColoredFamily.gram (F : ColoredFamily n V) :
    Matrix (GramIdxOn (CWord n V) (Fin n)) (GramIdxOn (CWord n V) (Fin n)) ℝ :=
  let M := Matrix.of fun (z : GramIdxOn (CWord n V) (Fin n)) (a : F.dim) => F.vec z.1 z.2.1 a
  M * Mᴴ

/-- Actual child-vector Grams are positive semidefinite. -/
theorem ColoredFamily.gram_posSemidef (F : ColoredFamily n V) : F.gram.PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

/-- Query-Gram entries are the finite child-vector inner products. -/
theorem ColoredFamily.gram_apply (F : ColoredFamily n V)
    (z w : GramIdxOn (CWord n V) (Fin n)) :
    F.gram z w = ∑ a, F.vec z.1 z.2.1 a * F.vec w.1 w.2.1 a := by
  simp [ColoredFamily.gram, Matrix.mul_apply]

/-- The query-filtered Gram is exactly the vector constraint. -/
theorem ColoredFamily.gramROn (F : ColoredFamily n V) (x y : CWord n V) :
    gramROn id F.gram x y = filteredSum F.vec F.vec x y := by
  simp only [gramROn_apply, ColoredFamily.gram_apply, filteredSum, id_eq]

/-- Both Gram-side costs are the same exact input-dependent family load. -/
theorem ColoredFamily.gramCostOn (F : ColoredFamily n V) (b : Bool) (x : CWord n V) :
    gramCostOn F.gram b x = F.load x := by
  simp only [QuantumQueryComplexity.gramCostOn, ColoredFamily.gram_apply, ColoredFamily.load]

/-- A checked oriented colored family gives a standard Boolean adversary dual. -/
theorem ColoredFamily.hasDual (F : ColoredFamily n V) (hF : F.Feasible)
    {c : ℝ} (hc : 0 ≤ c) (hload : ∀ x, F.load x ≤ c) : HasDual (CIP n (V := V)) c := by
  have h := hasDual_of_oriented (CIP n) F.vec F.vec hF hc hc
    (fun x _ => hload x) (fun x _ => hload x)
  simpa only [Real.sqrt_mul_self hc] using h

end MonoidProduct.ColoredInversion
