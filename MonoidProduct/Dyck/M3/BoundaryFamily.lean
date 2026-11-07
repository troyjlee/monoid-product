import MonoidProduct.Dyck.FixedHeight.Algebra
import MonoidProduct.Dyck.M2.ResetGeometry
import MonoidProduct.Dyck.M2.PhysicalSuccessor
import MonoidProduct.Infix.SeparatorChildren
import MonoidProduct.Infix.SeparatorAssembly

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Finite oriented families for the twenty-five M₃ boundary predicates

Every child vector is indexed by an actual physical source coordinate. The
finite-word adapters below connect the concrete Nat-window reset semantics to
the fixed-length quantum query model.
-/
namespace MonoidProduct.M3
open Matrix QuantumQueryComplexity MonoidProduct.Infix FixedHeight
open M2 (Window extendWord extendWord_fin hostWindow)

/-- Public singleton or unrestricted boundary at height three. -/
abbrev Boundary := FixedHeight.Boundary 3
open scoped Matrix

/-- The physical lazy word queried by the recursive boundary evaluator. -/
abbrev M3Word (n : ℕ) := Fin n → LazyLetter

/-- One of the twenty-five boundary predicates on a fixed-length physical word. -/
def boundaryWordPredicate {n : ℕ} (A B : Boundary) (x : M3Word n) : Bool :=
  boundaryPredicate A B (lazyProduct 3 n x)

/-- A hull label records physical endpoints and the two forced singleton states. -/
abbrev HullLabel (n : ℕ) := Fin n × Fin n × Fin 4 × Fin 4

/-- Full output alphabet: failure, certified singleton hull, or purported exact full product. -/
abbrev HullOutput (n : ℕ) := Option (HullLabel n ⊕ DyckNF 3)

/-- Physical strict-prefix word, before the left endpoint of the reset. -/
def hullLeftWord {n : ℕ} (x : M3Word n) (i : Fin n) : M3Word i.val := x ∘ leftEmb i

/-- Physical strict-suffix word, after the right endpoint of the reset. -/
def hullRightWord {n : ℕ} (x : M3Word n) (j : Fin n) : M3Word (n - (j.val + 1)) :=
  x ∘ rightEmb j

/-- Ordered product on the original physical coordinates of a half-open window. -/
def windowProduct (x : ℕ → LazyLetter) (J : Window) : DyckNF 3 :=
  ((List.range' J.lo J.length).map fun i => lazyLetter 3 (x i)).prod

/-- A physical cut factors the product without changing the source oracle. -/
theorem windowProduct_cut (x : ℕ → LazyLetter) (J : Window) (c : ℕ)
    (hlo : J.lo ≤ c) (hhi : c ≤ J.hi) :
    windowProduct x J = windowProduct x ⟨J.lo, c⟩ * windowProduct x ⟨c, J.hi⟩ := by
  unfold windowProduct Window.length
  have hlen : J.hi - J.lo = (c - J.lo) + (J.hi - c) := by omega
  have hstart : J.lo + (c - J.lo) = c := by omega
  rw [hlen, ← List.range'_append_1, hstart, List.map_append, List.prod_append]

/-- Window products use precisely the corresponding finite physical word. -/
theorem windowProduct_eq_lazyProduct (x : ℕ → LazyLetter) (J : Window) :
    windowProduct x J = lazyProduct 3 J.length (fun i => x (J.lo + i.val)) := by
  unfold windowProduct lazyProduct
  rw [orderedProd_eq_prod_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp

/-- A valid label certifies the exact singleton action of its physical middle interval.
It asserts neither that a search algorithm exists nor that a level-two event has this action. -/
def hullLabelValid {n : ℕ} (x : M3Word n) (p : HullLabel n) : Prop :=
  p.1.val ≤ p.2.1.val ∧ windowProduct (extendWord x) ⟨p.1.val, p.2.1.val + 1⟩ =
    singleton p.2.2.1 p.2.2.2

/-- The Nat-coordinate host product is exactly the finite physical lazy product. -/
theorem windowProduct_host {n : ℕ} (x : M3Word n) :
    windowProduct (extendWord x) (hostWindow n) = lazyProduct 3 n x := by
  rw [windowProduct_eq_lazyProduct]
  simp only [hostWindow, Window.length, Nat.sub_zero, Nat.zero_add]
  congr 1
  funext i
  exact extendWord_fin x i

/-- The prefix window uses exactly the finite prefix oracle, with no query conversion. -/
theorem windowProduct_before {n : ℕ} (x : M3Word n) (i : Fin n) :
    windowProduct (extendWord x) ((hostWindow n).beforeReset i.val) =
      lazyProduct 3 i.val (hullLeftWord x i) := by
  rw [windowProduct_eq_lazyProduct]
  simp only [Window.beforeReset, hostWindow, Window.length, Nat.sub_zero, Nat.zero_add]
  congr 1
  funext a
  exact extendWord_fin x (leftEmb i a)

/-- The suffix window uses exactly the finite suffix oracle, with no query conversion. -/
theorem windowProduct_after {n : ℕ} (x : M3Word n) (j : Fin n) :
    windowProduct (extendWord x) ((hostWindow n).afterReset j.val) =
      lazyProduct 3 (n - (j.val + 1)) (hullRightWord x j) := by
  rw [windowProduct_eq_lazyProduct]
  congr 1
  funext a
  exact extendWord_fin x (rightEmb j a)

/-- The finite physical boundary predicate decomposes as the OR of its strict children. -/
theorem boundaryWord_hull {n : ℕ} (A B : Boundary) (x : M3Word n) (p : HullLabel n)
    (hv : hullLabelValid x p) :
    boundaryWordPredicate A B x =
      (boundaryWordPredicate A (some p.2.2.1) (hullLeftWord x p.1) ||
        boundaryWordPredicate (some p.2.2.2) B (hullRightWord x p.2.1)) := by
  have hf : lazyProduct 3 n x = lazyProduct 3 p.1.val (hullLeftWord x p.1) *
      singleton p.2.2.1 p.2.2.2 *
      lazyProduct 3 (n - (p.2.1.val + 1)) (hullRightWord x p.2.1) := by
    rw [← windowProduct_host]
    rw [windowProduct_cut (extendWord x) (hostWindow n) p.1.val (by simp [hostWindow])
      (by exact p.1.isLt.le)]
    dsimp only [hostWindow]
    rw [windowProduct_cut (extendWord x) ⟨p.1.val, n⟩ (p.2.1.val + 1)
      (by have := hv.1; dsimp; omega) (by have := p.2.1.isLt; dsimp; omega), hv.2]
    change windowProduct (extendWord x) ((hostWindow n).beforeReset p.1.val) *
      (singleton p.2.2.1 p.2.2.2 *
        windowProduct (extendWord x) ((hostWindow n).afterReset p.2.1.val)) = _
    rw [windowProduct_before, windowProduct_after, mul_assoc]
  simp only [boundaryWordPredicate, hf, boundaryPredicate_rankOne]

/-- A finite real vector family for one of the twenty-five boundary predicates. -/
structure M3BoundaryFamily (n : ℕ) (A B : Boundary) where
  /-- Finite workspace coordinates. -/
  dim : Type
  /-- Enumeration of workspace coordinates. -/
  fintypeDim : Fintype dim
  /-- One family, choosing the correct oriented side on each input. -/
  vec : M3Word n → Fin n → dim → ℝ

attribute [instance] M3BoundaryFamily.fintypeDim

/-- Exact positive-to-negative filtered constraints. -/
def M3BoundaryFamily.Feasible {n : ℕ} {A B : Boundary} (F : M3BoundaryFamily n A B) : Prop :=
  ∀ x y, boundaryWordPredicate A B x = true → boundaryWordPredicate A B y = false →
    filteredSum F.vec F.vec x y = 1

/-- Actual squared query-vector load on one physical input. -/
def M3BoundaryFamily.load {n : ℕ} {A B : Boundary} (F : M3BoundaryFamily n A B)
    (x : M3Word n) : ℝ := ∑ i, ∑ a, F.vec x i a * F.vec x i a

/-- Every vector load is nonnegative. -/
theorem M3BoundaryFamily.load_nonneg {n : ℕ} {A B : Boundary} (F : M3BoundaryFamily n A B)
    (x : M3Word n) : 0 ≤ F.load x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- Empty-coordinate families have zero load for every public boundary pair. -/
theorem M3BoundaryFamily.load_empty {A B : Boundary} (F : M3BoundaryFamily 0 A B)
    (x : M3Word 0) : F.load x = 0 := by simp [M3BoundaryFamily.load]

/-- Opposite outputs of any fixed boundary predicate require a nonempty word. -/
theorem boundary_opposite_length_pos {n : ℕ} {A B : Boundary} {x y : M3Word n}
    (hx : boundaryWordPredicate A B x = true) (hy : boundaryWordPredicate A B y = false) :
    0 < n := by
  by_contra h
  have hn : n = 0 := by omega
  subst n
  have hxy : x = y := Subsingleton.elim _ _
  rw [hxy, hy] at hx
  contradiction

/-- The explicit Gram matrix of a one-family oriented witness. -/
noncomputable def M3BoundaryFamily.gram {n : ℕ} {A B : Boundary} (F : M3BoundaryFamily n A B) :
    Matrix (GramIdxOn (M3Word n) (Fin n)) (GramIdxOn (M3Word n) (Fin n)) ℝ :=
  let V := Matrix.of fun (z : GramIdxOn (M3Word n) (Fin n)) (a : F.dim) => F.vec z.1 z.2.1 a
  V * Vᴴ

/-- Every explicit family Gram is positive semidefinite. -/
theorem M3BoundaryFamily.gram_posSemidef {n : ℕ} {A B : Boundary}
    (F : M3BoundaryFamily n A B) : F.gram.PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

/-- Gram entries are the finite workspace inner products. -/
theorem M3BoundaryFamily.gram_apply {n : ℕ} {A B : Boundary} (F : M3BoundaryFamily n A B)
    (z w : GramIdxOn (M3Word n) (Fin n)) :
    F.gram z w = ∑ a, F.vec z.1 z.2.1 a * F.vec w.1 w.2.1 a := by
  simp [M3BoundaryFamily.gram, Matrix.mul_apply]

/-- The filtered query Gram is exactly the vector feasibility expression. -/
theorem M3BoundaryFamily.gramROn {n : ℕ} {A B : Boundary} (F : M3BoundaryFamily n A B)
    (x y : M3Word n) : gramROn id F.gram x y = filteredSum F.vec F.vec x y := by
  simp only [gramROn_apply, M3BoundaryFamily.gram_apply, filteredSum, id_eq]

/-- Both Gram sides have exactly the input's vector load. -/
theorem M3BoundaryFamily.gramCostOn {n : ℕ} {A B : Boundary} (F : M3BoundaryFamily n A B)
    (b : Bool) (x : M3Word n) : gramCostOn F.gram b x = F.load x := by
  simp only [QuantumQueryComplexity.gramCostOn, M3BoundaryFamily.gram_apply,
    M3BoundaryFamily.load]

/-- A finite PSD oriented query Gram yields a boundary family without any input-load increase. -/
theorem exists_boundaryFamily_of_gram {n : ℕ} (A B : Boundary)
    {G : Matrix (GramIdxOn (M3Word n) (Fin n)) (GramIdxOn (M3Word n) (Fin n)) ℝ}
    (hG : G.PosSemidef)
    (hfactor : ∀ x y, boundaryWordPredicate A B x = true →
      boundaryWordPredicate A B y = false → gramROn id G x y = 1) :
    ∃ F : M3BoundaryFamily n A B, F.Feasible ∧ ∀ x,
      F.load x = if boundaryWordPredicate A B x then gramCostOn G false x
        else gramCostOn G true x := by
  obtain ⟨d, u, v, hfactor', hu, hv⟩ := Purification.exists_kernel_vectors
    (id : M3Word n → Fin n → LazyLetter) hG
  let F : M3BoundaryFamily n A B :=
    ⟨Fin d, inferInstance, fun x i a => if boundaryWordPredicate A B x then u x i a else v x i a⟩
  refine ⟨F, ?_, ?_⟩
  · intro x y hx hy
    simpa only [F, filteredSum, hx, hy, ite_true, Bool.false_eq_true, ite_false, id_eq]
      using (hfactor' x y).trans (hfactor x y hx hy)
  · intro x
    cases hx : boundaryWordPredicate A B x
    · simpa only [F, M3BoundaryFamily.load, hx, Bool.false_eq_true, ite_false] using hv x
    · simpa only [F, M3BoundaryFamily.load, hx, ite_true] using hu x

/-- The zero family evaluates any constant empty-word boundary predicate. -/
noncomputable def emptyBoundaryFamily (A B : Boundary) : M3BoundaryFamily 0 A B :=
  ⟨Empty, inferInstance, fun _ _ a => nomatch a⟩

/-- Empty-word feasibility is vacuous even when the public constant is true. -/
theorem emptyBoundaryFamily_feasible (A B : Boundary) : (emptyBoundaryFamily A B).Feasible := by
  intro x y hx hy
  have := boundary_opposite_length_pos hx hy
  omega

/-- A uniformly bounded feasible family yields the usual exact Boolean dual. -/
theorem M3BoundaryFamily.hasDual {n : ℕ} {A B : Boundary} (F : M3BoundaryFamily n A B)
    (hF : F.Feasible) {c : ℝ} (hc : 0 ≤ c) (hload : ∀ x, F.load x ≤ c) :
    HasDual (boundaryWordPredicate A B : M3Word n → Bool) c := by
  have h := hasDual_of_oriented _ F.vec F.vec hF hc hc
    (fun x _ => hload x) (fun x _ => hload x)
  simpa only [Real.sqrt_mul_self hc] using h

end MonoidProduct.M3
