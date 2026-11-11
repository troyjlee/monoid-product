import MonoidProduct.Tropical.ProperProductInterface
import MonoidProduct.Tropical.PureOptimizationSplit
import MonoidProduct.Tropical.WidthFourScalarValues

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Actual four-state crossing calls

The crossing value is the top entry of the ordered product of the child
matrices with their full tops erased. Every child proper matrix is computed
from the proved full canonical three-state solver. Shared-coordinate
composition charges repeated physical reads; no optimizer oracle is assumed.
-/
namespace MonoidProduct.Tropical.WidthFourScalar
open QuantumQueryComplexity MonoidProduct.Stock.Chan LocalQuery
open scoped BigOperators

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]

/-- The crossing-only optimum on the specified child words. All child words
use the same original full-record oracle, even when their addresses overlap. -/
noncomputable def crossingValue {b m : ℕ} (letter : S → TMat 4)
    (e : Fin b → Fin m → I) (x : I → S) : Trop :=
  linProd (fun a => properEntries (linProd letter m (fun i => x (e a i)))) b id 0 3

/-- A proper pure four-state child product on an arbitrary known physical map.
Duplicated addresses are permitted and charged by shared-input composition. -/
theorem mapped_proper_hasDual {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    {m : ℕ} (e : Fin m → I) :
    HasDual (fun x : I → S => properEntries (linProd letter m (fun i => x (e i))))
      (8 * WidthThree.fullDualConstant * Real.sqrt m) := by
  classical
  have h := ((hasDual_pureFour_proper hL m).weighted_const (c₀ := 2)
    (by norm_num)).composeShared (fun _ => by norm_num)
    (fun i => hasDual_ofCoord (e i) (id : S → S))
  convert h using 1 <;> try rfl
  ring

/-- Absolute crossing coefficient for a fixed number of children. There is no
alphabet-size or numerical-precision term. -/
noncomputable def crossingConstant (b : ℕ) : ℝ :=
  16 * b * WidthThree.fullDualConstant

/-- The crossing coefficient is nonnegative. -/
theorem crossingConstant_nonneg (b : ℕ) : 0 ≤ crossingConstant b := by
  unfold crossingConstant
  exact mul_nonneg (by positivity) WidthThree.fullDualConstant_nonneg

/-- The actual crossing scalar has an unconditional square-root clean dual,
constructed from the two canonical three-state products of each child. -/
theorem crossing_hasDual {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    {b m : ℕ} (e : Fin b → Fin m → I) :
    HasDual (crossingValue letter e) (crossingConstant b * Real.sqrt m) := by
  classical
  have h := HasDual.combine'
    (fun z : Fin b → TMat 4 => linProd z b id 0 3)
    (fun _ : Fin b => show 0 ≤ 8 * WidthThree.fullDualConstant * Real.sqrt m from
      mul_nonneg (mul_nonneg (by norm_num) WidthThree.fullDualConstant_nonneg)
        (Real.sqrt_nonneg _))
    (fun a => mapped_proper_hasDual hL (e a))
  convert h using 1 <;> try rfl
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold crossingConstant
  ring

/-- The native crossing call returns an exact tropical value from a finite
input-independent alphabet. The output alphabet contains all values of a
whole finite family of child layouts, enabling adaptive reuse. -/
theorem exists_crossing_call {P : Type} [Fintype P]
    {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a)) {b m : ℕ}
    (e : P → Fin b → Fin m → I) (p : P) (k : ℕ) :
    ∃ T : Call I S (ScalarValue (fun p => crossingValue letter (e p))),
      (T.cap : ℝ) ≤ (8 * (k + 1) : ℕ) * uniformExtractionConstant *
        (1 + crossingConstant b * Real.sqrt m) ∧
      ∀ x, (IdealCall.deterministic T
        (encodedScalar (fun p => crossingValue letter (e p)) p)).error x ≤
          (1 / 8 : ℝ) ^ (k + 1) := by
  classical
  exact exists_scalar_call _ p (crossing_hasDual hL (e p))
    (mul_nonneg (crossingConstant_nonneg b) (Real.sqrt_nonneg _)) k

/-- The exact local optimizer decomposition on child matrices: the larger
optimum is the maximum of the crossing call's target and the child tops. -/
theorem child_product_top_eq {letter : S → TMat 4} (hL : ∀ a, IsPure (letter a))
    {b m : ℕ} (e : Fin b → Fin m → I) (x : I → S) :
    linProd (fun a => linProd letter m (fun i => x (e a i))) b id 0 3 =
      crossingValue letter e x ⊔
        Finset.univ.sup (fun a => linProd letter m (fun i => x (e a i)) 0 3) := by
  exact PureOptimizationSplit.linProd_top_eq _
    (fun _ => isUtri_linProd (fun a => (hL a).toIsUtri) _ _) _ _

end MonoidProduct.Tropical.WidthFourScalar
