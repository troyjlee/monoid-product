import MonoidProduct.Tropical.ExactHistory
import MonoidProduct.Tropical.NeighborPotential

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Reciprocal child vectors for hidden-neighbor OR

This constructs the continuation in `constant.tex`, Lemma `ut-hidden-or`.
Children use the original observation map on a shared primary-label promise.
Their query supports may overlap: orthogonality is in workspace, not in the
physical oracle. Auxiliary outcomes affect weights but never child selection.
This is the vector step, not the recursive budget or locator construction.
-/

namespace MonoidProduct.Tropical.NeighborORContinuation
open scoped BigOperators

/-- A finite real workspace on the original input and physical query positions. -/
structure Family (X I : Type) where
  /-- Workspace index type. -/
  dim : Type
  /-- Finite workspace enumeration. -/
  fintypeDim : Fintype dim
  /-- Physical query vectors. -/
  vec : X → I → dim → ℝ

attribute [instance] Family.fintypeDim

variable {X I S P A : Type} [Fintype I] [DecidableEq S]

/-- Pointwise squared load, counting every physical query vector. -/
def Family.load (F : Family X I) (x : X) : ℝ :=
  ∑ i, ∑ k, F.vec x i k * F.vec x i k

/-- Filtered inner product for a common physical observation map. -/
def Family.cross (F : Family X I) (read : X → I → S) (x y : X) : ℝ :=
  ∑ i, if read x i = read y i then 0 else ∑ k, F.vec x i k * F.vec y i k

/-- Child feasibility is required only on the common primary-label fiber. -/
def Family.FeasibleOn (F : Family X I) (read : X → I → S)
    (valid : X → Prop) (g : X → Bool) : Prop :=
  ∀ x y, valid x → valid y → g x = true → g y = false → F.cross read x y = 1

/-- Every actual family load is nonnegative. -/
theorem Family.load_nonneg (F : Family X I) (x : X) : 0 ≤ F.load x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The positive child choice uses input and primary label only. -/
def selectedChild (left : P → X → Bool) (p : P) (x : X) : Fin 2 :=
  if left p x then 0 else 1

/-- Left reciprocal scale; negative inputs retain both children. -/
noncomputable def leftScale (f g : X → Bool) (γ : ℝ) (x : X) : ℝ :=
  if f x then if g x then 1 / Real.sqrt γ else 0 else Real.sqrt γ

/-- Right reciprocal scale, with no auxiliary-dependent branch choice. -/
noncomputable def rightScale (f g : X → Bool) (γ : ℝ) (x : X) : ℝ :=
  if f x then if g x then 0 else 1 / Real.sqrt γ else Real.sqrt γ

/-- Concrete orthogonal sum of two children on the same physical oracle.
No disjointness assumption on physical supports is used. -/
noncomputable abbrev continuation (f g : X → Bool) (γL γR : ℝ)
    (L R : Family X I) : Family X I where
  dim := L.dim ⊕ R.dim
  fintypeDim := inferInstance
  vec x i := Sum.elim
    (fun k => leftScale f g γL x * L.vec x i k)
    (fun k => rightScale f g γR x * R.vec x i k)

/-- Orthogonal workspaces give the exact squared-load decomposition. -/
theorem continuation_load (f g : X → Bool) (γL γR : ℝ)
    (L R : Family X I) (x : X) :
    (continuation f g γL γR L R).load x =
      leftScale f g γL x ^ 2 * L.load x + rightScale f g γR x ^ 2 * R.load x := by
  simp only [Family.load, continuation, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp_rw [show ∀ (c a : ℝ), c * a * (c * a) = c ^ 2 * (a * a) by intros; ring]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The physical disagreement filter respects orthogonal child summands even
when they query exactly the same positions. -/
theorem continuation_cross (f g : X → Bool) (γL γR : ℝ)
    (L R : Family X I) (read : X → I → S) (x y : X) :
    (continuation f g γL γR L R).cross read x y =
      leftScale f g γL x * leftScale f g γL y * L.cross read x y +
      rightScale f g γR x * rightScale f g γR y * R.cross read x y := by
  unfold Family.cross
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : read x i = read y i
  · simp [hi]
  · simp only [hi, ite_false, continuation, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;> ring

/-- Reciprocal scales cancel exactly on opposite outputs in a shared fiber.
Only the child OR decomposition and genuine child feasibility are hypotheses. -/
theorem continuation_constraint (f gL gR : X → Bool) (valid : X → Prop)
    (read : X → I → S) (L R : Family X I) {γL γR : ℝ}
    (hγL : 0 < γL) (hγR : 0 < γR)
    (hdec : ∀ x, valid x → f x = (gL x || gR x))
    (hL : L.FeasibleOn read valid gL) (hR : R.FeasibleOn read valid gR)
    {x y : X} (hxv : valid x) (hyv : valid y)
    (hx : f x = true) (hy : f y = false) :
    (continuation f gL γL γR L R).cross read x y = 1 := by
  have hyn : gL y = false ∧ gR y = false := by
    have h := hdec y hyv
    rw [hy] at h
    exact Bool.or_eq_false_iff.mp h.symm
  rw [continuation_cross]
  by_cases hxl : gL x = true
  · simp only [leftScale, rightScale, hx, hy, hxl, ite_true,
      Bool.false_eq_true, ite_false, zero_mul, add_zero]
    rw [hL x y hxv hyv hxl hyn.1]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hγL)]
  · have hxl' : gL x = false := Bool.eq_false_iff.mpr hxl
    have hxr : gR x = true := by simpa [hx, hxl'] using (hdec x hxv).symm
    simp only [leftScale, rightScale, hx, hy, hxl', ite_true,
      Bool.false_eq_true, ite_false, zero_mul, zero_add]
    rw [hR x y hxv hyv hxr hyn.2]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hγR)]

/-- Negative load is exactly the weighted sum of both child loads. -/
theorem continuation_negative_load (f g : X → Bool) {γL γR : ℝ}
    (hγL : 0 ≤ γL) (hγR : 0 ≤ γR) (L R : Family X I)
    (x : X) (hx : f x = false) :
    (continuation f g γL γR L R).load x = γL * L.load x + γR * R.load x := by
  rw [continuation_load]
  simp [leftScale, rightScale, hx, Real.sq_sqrt hγL, Real.sq_sqrt hγR]

/-- Positive load is exactly the reciprocal-weighted selected child load. -/
theorem continuation_positive_load (f g : X → Bool) {γL γR : ℝ}
    (hγL : 0 ≤ γL) (hγR : 0 ≤ γR) (L R : Family X I)
    (x : X) (hx : f x = true) :
    (continuation f g γL γR L R).load x =
      if g x then L.load x / γL else R.load x / γR := by
  rw [continuation_load]
  by_cases h : g x = true
  · simp [leftScale, rightScale, hx, h, Real.sq_sqrt hγL, div_eq_mul_inv, mul_comm]
  · simp [leftScale, rightScale, hx, h, Real.sq_sqrt hγR, div_eq_mul_inv, mul_comm]

/-- Complete shared labels determine weights and primary labels determine
children. The auxiliary label cannot change which positive child is selected. -/
noncomputable def labeledContinuation (f : X → Bool) (gL : P → X → Bool)
    (γ : P → A → Fin 2 → ℝ) (L R : P → Family X I) (p : P) (a : A) : Family X I :=
  continuation f (gL p) (γ p a 0) (γ p a 1) (L p) (R p)

/-- Every shared primary/auxiliary label gives the exact opposite-output identity. -/
theorem labeledContinuation_constraint (f : X → Bool) (gL gR : P → X → Bool)
    (valid : P → X → Prop) (read : X → I → S)
    (γ : P → A → Fin 2 → ℝ) (L R : P → Family X I)
    (hγ : ∀ p a j, 0 < γ p a j)
    (hdec : ∀ p x, valid p x → f x = (gL p x || gR p x))
    (hL : ∀ p, (L p).FeasibleOn read (valid p) (gL p))
    (hR : ∀ p, (R p).FeasibleOn read (valid p) (gR p))
    (p : P) (a : A) {x y : X} (hxv : valid p x) (hyv : valid p y)
    (hx : f x = true) (hy : f y = false) :
    (labeledContinuation f gL γ L R p a).cross read x y = 1 :=
  continuation_constraint f (gL p) (gR p) (valid p) read (L p) (R p)
    (hγ p a 0) (hγ p a 1) (hdec p) (hL p) (hR p) hxv hyv hx hy

/-- Actual negative continuation loads inherit any inputwise child budgets. -/
theorem labeledContinuation_negative_load_le (f : X → Bool) (gL : P → X → Bool)
    (γ : P → A → Fin 2 → ℝ) (L R : P → Family X I)
    (p : P) (a : A) (hγ : ∀ j, 0 ≤ γ p a j)
    (B : Fin 2 → ℝ) (x : X) (hx : f x = false)
    (hL : (L p).load x ≤ B 0) (hR : (R p).load x ≤ B 1) :
    (labeledContinuation f gL γ L R p a).load x ≤ ∑ j, γ p a j * B j := by
  rw [labeledContinuation, continuation_negative_load _ _ (hγ 0) (hγ 1) _ _ _ hx,
    Fin.sum_univ_two]
  exact add_le_add (mul_le_mul_of_nonneg_left hL (hγ 0))
    (mul_le_mul_of_nonneg_left hR (hγ 1))

/-- Positive continuation uses the same fixed primary-only index for every
auxiliary outcome; this is the interface for averaging correlated samples. -/
theorem labeledContinuation_positive_load_le (f : X → Bool) (gL : P → X → Bool)
    (γ : P → A → Fin 2 → ℝ) (L R : P → Family X I)
    (p : P) (a : A) (hγ : ∀ j, 0 ≤ γ p a j)
    (B : Fin 2 → ℝ) (x : X) (hx : f x = true)
    (hL : (L p).load x ≤ B 0) (hR : (R p).load x ≤ B 1) :
    (labeledContinuation f gL γ L R p a).load x ≤
      B (selectedChild gL p x) / γ p a (selectedChild gL p x) := by
  rw [labeledContinuation, continuation_positive_load _ _ (hγ 0) (hγ 1) _ _ _ hx]
  unfold selectedChild
  split_ifs
  · exact div_le_div_of_nonneg_right hL (hγ 0)
  · exact div_le_div_of_nonneg_right hR (hγ 1)

/-- Concrete path semantics provide the shared-fiber OR hypothesis after the
pivot vertex and both incident edges tested false. The right child starts after
the pivot; no edge is inserted across the erased block. -/
theorem path_decomposition {lo hi pivot : ℕ} (hl : lo ≤ pivot) (hh : pivot < hi)
    (v e : X → ℕ → Prop) (valid : X → Prop)
    (hv : ∀ x, valid x → ¬ v x pivot)
    (heL : ∀ x, valid x → lo < pivot → ¬ e x (pivot - 1))
    (heR : ∀ x, valid x → pivot + 1 < hi → ¬ e x pivot) :
    ∀ x, valid x →
      (NeighborPotential.pathFlag lo hi (v x) (e x) ↔
        NeighborPotential.pathFlag lo pivot (v x) (e x) ∨
          NeighborPotential.pathFlag (pivot + 1) hi (v x) (e x)) := by
  intro x hx
  exact NeighborPotential.pathFlag_erase hl hh (hv x hx) (heL x hx) (heR x hx)

section SharedLabels
variable {H : Type} [Fintype H]

/-- Purification retains each complete shared label as an orthogonal workspace
coordinate; label amplitudes can be arbitrary input-dependent real numbers. -/
noncomputable abbrev tagged (F : H → Family X I) (amp : X → H → ℝ) : Family X I where
  dim := Σ h, (F h).dim
  fintypeDim := inferInstance
  vec x i z := amp x z.1 * (F z.1).vec x i z.2

/-- The actual purified vector load is the amplitude-squared average of loads. -/
theorem tagged_load (F : H → Family X I) (amp : X → H → ℝ) (x : X) :
    (tagged F amp).load x = ∑ h, amp x h ^ 2 * (F h).load x := by
  simp only [Family.load, tagged, Fintype.sum_sigma]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  simp_rw [show ∀ (c a : ℝ), c * a * (c * a) = c ^ 2 * (a * a) by intros; ring]
  simp only [← Finset.mul_sum]

/-- Query filtering commutes with the dependent shared-label orthogonal sum. -/
theorem tagged_cross (F : H → Family X I) (amp : X → H → ℝ)
    (read : X → I → S) (x y : X) :
    (tagged F amp).cross read x y =
      ∑ h, amp x h * amp y h * (F h).cross read x y := by
  unfold Family.cross
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : read x i = read y i
  · simp [hi]
  · simp only [hi, ite_false, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

/-- On opposite outputs the concrete purified children contribute exactly the
preparation Gram entry. Unsupported labels vanish; feasibility is needed only
where the two inputs share a genuine promised child fiber. -/
theorem tagged_constraint (F : H → Family X I) (amp : X → H → ℝ)
    (read : X → I → S) (valid : H → X → Prop) (f : X → Bool)
    (hsupport : ∀ x h, ¬ valid h x → amp x h = 0)
    (hF : ∀ h, (F h).FeasibleOn read (valid h) f)
    {x y : X} (hx : f x = true) (hy : f y = false) :
    (tagged F amp).cross read x y = ∑ h, amp x h * amp y h := by
  classical
  rw [tagged_cross]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hxv : valid h x
  · by_cases hyv : valid h y
    · rw [hF h x y hxv hyv hx hy, mul_one]
    · simp [hsupport y h hyv]
  · simp [hsupport x h hxv]

/-- The actual prepared family is an orthogonal sum of preparation vectors and
shared-label continuation vectors, still using the same physical query map. -/
noncomputable abbrev prepared (Q : Family X I) (F : H → Family X I)
    (amp : X → H → ℝ) : Family X I where
  dim := Q.dim ⊕ (tagged F amp).dim
  fintypeDim := inferInstance
  vec x i := Sum.elim (Q.vec x i) ((tagged F amp).vec x i)

/-- Preparation and continuation loads add exactly, including shared queries. -/
theorem prepared_load (Q : Family X I) (F : H → Family X I)
    (amp : X → H → ℝ) (x : X) :
    (prepared Q F amp).load x = Q.load x + ∑ h, amp x h ^ 2 * (F h).load x := by
  rw [← tagged_load]
  simp only [Family.load, prepared, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Finset.sum_add_distrib]

/-- The concrete prepared vectors have exact opposite-output feasibility when
the preparation macro factors one minus its shared-label Gram matrix. -/
theorem prepared_constraint (Q : Family X I) (F : H → Family X I)
    (amp : X → H → ℝ) (read : X → I → S) (valid : H → X → Prop)
    (f : X → Bool) (hsupport : ∀ x h, ¬ valid h x → amp x h = 0)
    (hF : ∀ h, (F h).FeasibleOn read (valid h) f)
    (hQ : ∀ x y, f x = true → f y = false →
      Q.cross read x y = 1 - ∑ h, amp x h * amp y h) :
    (prepared Q F amp).FeasibleOn read (fun _ => True) f := by
  intro x y _ _ hx hy
  have hc : (prepared Q F amp).cross read x y =
      Q.cross read x y + (tagged F amp).cross read x y := by
    unfold Family.cross
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : read x i = read y i
    · simp [hi]
    · simp [hi, prepared, Fintype.sum_sum_type]
  rw [hc, tagged_constraint F amp read valid f hsupport hF hx hy, hQ x y hx hy]
  ring

end SharedLabels

end MonoidProduct.Tropical.NeighborORContinuation
