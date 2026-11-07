import MonoidProduct.Stock.ColoredGeometryErasure

/-!
# Primary erasure labels and exact validity

Section 5 of `colored_inversion_stock_root_proof.tex`, with half-open physical
intervals and zero-based Lean coordinates. A one-based central pivot satisfies
`3n/8 ≤ p+1 ≤ 5n/8`. Auxiliary child samples are added separately and do not
change this validity predicate.
-/
namespace MonoidProduct.ColoredInversion

/-- The central-pivot condition, expressed without rounded rational endpoints. -/
def CentralPivot (n : ℕ) (p : Fin n) : Prop :=
  3 * n ≤ 8 * (p.val + 1) ∧ 8 * (p.val + 1) ≤ 5 * n

/-- The finite primary labels before auxiliary child-radius samples are added. -/
inductive PrimaryLabel (n : ℕ) where
  | pair (i j : Fin n)
  | zero
  | erase (pivot : Fin n) (left right : Fin (n + 1))
  | fail
  deriving DecidableEq, Fintype, Inhabited

variable {V : Type*} [LinearOrder V] {n : ℕ}

/-- Exact validity of the primary classical output. The additional right-prefix
incompatibility check fixes the canonical right endpoint. -/
def PrimaryValid (x : CWord n V) : PrimaryLabel n → Prop
  | .pair i j => IsWitness x i j
  | .zero => Compatible x (interval n 0 n)
  | .erase p l r => CentralPivot n p ∧ l.val ≤ p.val ∧ p.val < r.val ∧
      (0 < l.val ∨ r.val < n) ∧ Guarded x l.val r.val ∧
      (r.val < n → ¬ Compatible x (interval n p.val (r.val + 1)))
  | .fail => False

/-- Boolean exact validity used by inputwise purification. -/
noncomputable def primaryValid (x : CWord n V) (label : PrimaryLabel n) : Bool := by
  classical
  exact decide (PrimaryValid x label)

/-- The square-root physical size charged to a primary label's exact verifier.
Invalid structurally empty erasures can be rejected without queries. -/
noncomputable def primaryVerifierScale : PrimaryLabel n → ℝ
  | .pair _ _ => 1
  | .zero => Real.sqrt n
  | .erase _ l r => Real.sqrt (r.val - l.val : ℕ)
  | .fail => 0

@[simp] theorem primaryValid_eq_true (x : CWord n V) (label : PrimaryLabel n) :
    primaryValid x label = true ↔ PrimaryValid x label := by
  classical
  simp [primaryValid]

/-- A valid erasure preserves the original colored-inversion decision. -/
theorem primaryValid_erasure_cip (x : CWord n V) {p : Fin n} {l r : Fin (n + 1)}
    (h : PrimaryValid x (.erase p l r)) :
    CIP n x = (CIP l.val (subword x 0 l.val (by have := l.isLt; omega)) ||
      CIP (n - r.val) (subword x r.val n le_rfl)) :=
  guarded_erasure_cip x h.2.2.2.2.1

end MonoidProduct.ColoredInversion
