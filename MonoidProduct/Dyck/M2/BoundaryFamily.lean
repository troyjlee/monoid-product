import MonoidProduct.Dyck.M2.ResetGeometryCounts
import MonoidProduct.Dyck.M2.PhysicalSuccessor
import MonoidProduct.Infix.SeparatorChildren
import MonoidProduct.Infix.SeparatorAssembly

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Finite oriented families for the sixteen M₂ boundary predicates

Every child vector is indexed by an actual physical source coordinate. The
finite-word adapters below connect the concrete Nat-window reset semantics to
the fixed-length quantum query model.
-/
namespace MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix
open scoped Matrix

/-- The physical lazy word queried by the recursive boundary evaluator. -/
abbrev M2Word (n : ℕ) := Fin n → LazyLetter

/-- One of the sixteen boundary predicates on a fixed-length physical word. -/
def boundaryWordPredicate {n : ℕ} (A B : Boundary) (x : M2Word n) : Bool :=
  boundaryPredicate A B (lazyProduct n x)

/-- A signed pair label records physical endpoints and their purported common sign. -/
abbrev ResetLabel (n : ℕ) := Fin n × Fin n × Bool

/-- Full output alphabet: failure, signed reset, or purported exact full product. -/
abbrev ResetOutput (n : ℕ) := Option (ResetLabel n ⊕ DyckNF 2)

/-- Exact validity of a signed reset in the original physical word. -/
def resetLabelValid {n : ℕ} (x : M2Word n) (p : ResetLabel n) : Prop :=
  ConsecutiveActive (extendWord x) p.1.val p.2.1.val ∧
    x p.1 = some p.2.2 ∧ x p.2.1 = some p.2.2

/-- Physical strict-prefix word, before the left endpoint of the reset. -/
def resetLeftWord {n : ℕ} (x : M2Word n) (i : Fin n) : M2Word i.val := x ∘ leftEmb i

/-- Physical strict-suffix word, after the right endpoint of the reset. -/
def resetRightWord {n : ℕ} (x : M2Word n) (j : Fin n) : M2Word (n - (j.val + 1)) :=
  x ∘ rightEmb j

/-- The Nat-coordinate host product is exactly the finite physical lazy product. -/
theorem windowProduct_host {n : ℕ} (x : M2Word n) :
    windowProduct (extendWord x) (hostWindow n) = lazyProduct n x := by
  rw [windowProduct_eq_lazyProduct]
  simp only [hostWindow, Window.length, Nat.sub_zero, Nat.zero_add]
  congr 1
  funext i
  exact extendWord_fin x i

/-- The prefix window uses exactly the finite prefix oracle, with no query conversion. -/
theorem windowProduct_before {n : ℕ} (x : M2Word n) (i : Fin n) :
    windowProduct (extendWord x) ((hostWindow n).beforeReset i.val) =
      lazyProduct i.val (resetLeftWord x i) := by
  rw [windowProduct_eq_lazyProduct]
  simp only [Window.beforeReset, hostWindow, Window.length, Nat.sub_zero, Nat.zero_add]
  congr 1
  funext a
  exact extendWord_fin x (leftEmb i a)

/-- The suffix window uses exactly the finite suffix oracle, with no query conversion. -/
theorem windowProduct_after {n : ℕ} (x : M2Word n) (j : Fin n) :
    windowProduct (extendWord x) ((hostWindow n).afterReset j.val) =
      lazyProduct (n - (j.val + 1)) (resetRightWord x j) := by
  rw [windowProduct_eq_lazyProduct]
  congr 1
  funext a
  exact extendWord_fin x (rightEmb j a)

/-- The finite physical boundary predicate decomposes as the OR of its strict children. -/
theorem boundaryWord_reset {n : ℕ} (A B : Boundary) (x : M2Word n) (p : ResetLabel n)
    (hv : resetLabelValid x p) :
    boundaryWordPredicate A B x =
      (boundaryWordPredicate A (some (resetInput p.2.2)) (resetLeftWord x p.1) ||
        boundaryWordPredicate (some (resetOutput p.2.2)) B (resetRightWord x p.2.1)) := by
  have h := boundaryPredicate_physical_reset (x := extendWord x) (J := hostWindow n)
    A B (by simp [hostWindow]) (by simp [hostWindow]) hv.1
    (by simpa using hv.2.1) (by simpa using hv.2.2)
  simpa only [windowProduct_host, windowProduct_before, windowProduct_after,
    boundaryWordPredicate] using h

/-- A finite real vector family for one of the sixteen boundary predicates. -/
structure M2BoundaryFamily (n : ℕ) (A B : Boundary) where
  /-- Finite workspace coordinates. -/
  dim : Type
  /-- Enumeration of workspace coordinates. -/
  fintypeDim : Fintype dim
  /-- One family, choosing the correct oriented side on each input. -/
  vec : M2Word n → Fin n → dim → ℝ

attribute [instance] M2BoundaryFamily.fintypeDim

/-- Exact positive-to-negative filtered constraints. -/
def M2BoundaryFamily.Feasible {n : ℕ} {A B : Boundary} (F : M2BoundaryFamily n A B) : Prop :=
  ∀ x y, boundaryWordPredicate A B x = true → boundaryWordPredicate A B y = false →
    filteredSum F.vec F.vec x y = 1

/-- Actual squared query-vector load on one physical input. -/
def M2BoundaryFamily.load {n : ℕ} {A B : Boundary} (F : M2BoundaryFamily n A B)
    (x : M2Word n) : ℝ := ∑ i, ∑ a, F.vec x i a * F.vec x i a

/-- Every vector load is nonnegative. -/
theorem M2BoundaryFamily.load_nonneg {n : ℕ} {A B : Boundary} (F : M2BoundaryFamily n A B)
    (x : M2Word n) : 0 ≤ F.load x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- Empty-coordinate families have zero load for every public boundary pair. -/
theorem M2BoundaryFamily.load_empty {A B : Boundary} (F : M2BoundaryFamily 0 A B)
    (x : M2Word 0) : F.load x = 0 := by simp [M2BoundaryFamily.load]

/-- Opposite outputs of any fixed boundary predicate require a nonempty word. -/
theorem boundary_opposite_length_pos {n : ℕ} {A B : Boundary} {x y : M2Word n}
    (hx : boundaryWordPredicate A B x = true) (hy : boundaryWordPredicate A B y = false) :
    0 < n := by
  by_contra h
  have hn : n = 0 := by omega
  subst n
  have hxy : x = y := Subsingleton.elim _ _
  rw [hxy, hy] at hx
  contradiction

/-- The explicit Gram matrix of a one-family oriented witness. -/
noncomputable def M2BoundaryFamily.gram {n : ℕ} {A B : Boundary} (F : M2BoundaryFamily n A B) :
    Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ :=
  let V := Matrix.of fun (z : GramIdxOn (M2Word n) (Fin n)) (a : F.dim) => F.vec z.1 z.2.1 a
  V * Vᴴ

/-- Every explicit family Gram is positive semidefinite. -/
theorem M2BoundaryFamily.gram_posSemidef {n : ℕ} {A B : Boundary}
    (F : M2BoundaryFamily n A B) : F.gram.PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

/-- Gram entries are the finite workspace inner products. -/
theorem M2BoundaryFamily.gram_apply {n : ℕ} {A B : Boundary} (F : M2BoundaryFamily n A B)
    (z w : GramIdxOn (M2Word n) (Fin n)) :
    F.gram z w = ∑ a, F.vec z.1 z.2.1 a * F.vec w.1 w.2.1 a := by
  simp [M2BoundaryFamily.gram, Matrix.mul_apply]

/-- The filtered query Gram is exactly the vector feasibility expression. -/
theorem M2BoundaryFamily.gramROn {n : ℕ} {A B : Boundary} (F : M2BoundaryFamily n A B)
    (x y : M2Word n) : gramROn id F.gram x y = filteredSum F.vec F.vec x y := by
  simp only [gramROn_apply, M2BoundaryFamily.gram_apply, filteredSum, id_eq]

/-- Both Gram sides have exactly the input's vector load. -/
theorem M2BoundaryFamily.gramCostOn {n : ℕ} {A B : Boundary} (F : M2BoundaryFamily n A B)
    (b : Bool) (x : M2Word n) : gramCostOn F.gram b x = F.load x := by
  simp only [QuantumQueryComplexity.gramCostOn, M2BoundaryFamily.gram_apply,
    M2BoundaryFamily.load]

/-- A finite PSD oriented query Gram yields a boundary family without any input-load increase. -/
theorem exists_boundaryFamily_of_gram {n : ℕ} (A B : Boundary)
    {G : Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ}
    (hG : G.PosSemidef)
    (hfactor : ∀ x y, boundaryWordPredicate A B x = true →
      boundaryWordPredicate A B y = false → gramROn id G x y = 1) :
    ∃ F : M2BoundaryFamily n A B, F.Feasible ∧ ∀ x,
      F.load x = if boundaryWordPredicate A B x then gramCostOn G false x
        else gramCostOn G true x := by
  obtain ⟨d, u, v, hfactor', hu, hv⟩ := Purification.exists_kernel_vectors
    (id : M2Word n → Fin n → LazyLetter) hG
  let F : M2BoundaryFamily n A B :=
    ⟨Fin d, inferInstance, fun x i a => if boundaryWordPredicate A B x then u x i a else v x i a⟩
  refine ⟨F, ?_, ?_⟩
  · intro x y hx hy
    simpa only [F, filteredSum, hx, hy, ite_true, Bool.false_eq_true, ite_false, id_eq]
      using (hfactor' x y).trans (hfactor x y hx hy)
  · intro x
    cases hx : boundaryWordPredicate A B x
    · simpa only [F, M2BoundaryFamily.load, hx, Bool.false_eq_true, ite_false] using hv x
    · simpa only [F, M2BoundaryFamily.load, hx, ite_true] using hu x

/-- The zero family evaluates any constant empty-word boundary predicate. -/
noncomputable def emptyBoundaryFamily (A B : Boundary) : M2BoundaryFamily 0 A B :=
  ⟨Empty, inferInstance, fun _ _ a => nomatch a⟩

/-- Empty-word feasibility is vacuous even when the public constant is true. -/
theorem emptyBoundaryFamily_feasible (A B : Boundary) : (emptyBoundaryFamily A B).Feasible := by
  intro x y hx hy
  have := boundary_opposite_length_pos hx hy
  omega

/-- A uniformly bounded feasible family yields the usual exact Boolean dual. -/
theorem M2BoundaryFamily.hasDual {n : ℕ} {A B : Boundary} (F : M2BoundaryFamily n A B)
    (hF : F.Feasible) {c : ℝ} (hc : 0 ≤ c) (hload : ∀ x, F.load x ≤ c) :
    HasDual (boundaryWordPredicate A B : M2Word n → Bool) c := by
  have h := hasDual_of_oriented _ F.vec F.vec hF hc hc
    (fun x _ => hload x) (fun x _ => hload x)
  simpa only [Real.sqrt_mul_self hc] using h

end MonoidProduct.M2
