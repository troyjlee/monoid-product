import MonoidProduct.Dyck.FixedHeight.GeneralEventSearchNative
import MonoidProduct.Dyck.FixedHeight.GeneralEventLift
import MonoidProduct.Dyck.FixedHeight.GeneralProductNative

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Unconditional low-height physical product initialization

The established height-two theorem supplies a fixed absolute base. Literal
peeling gives heights one and zero, with explicit postprocessing factors.
No general-height lifting or higher product hypothesis occurs here.
-/
namespace MonoidProduct.FixedHeight.GeneralTerminal
open QuantumQueryComplexity

/-- Lowering the physical height retains the same word and costs the explicit
factor two of output postprocessing in the dual interface. -/
noncomputable def LowerProductDual.peel {q : ℕ} (D : LowerProductDual (q + 1)) :
    LowerProductDual q where
  coefficient := 2 * D.coefficient
  nonneg := mul_nonneg (by norm_num) D.nonneg
  dual := by
    intro n J hhi
    have hh := (D.dual J hhi).postcomp (D.dual J hhi).nonneg
      (MonoidProduct.peel : DyckNF (q + 1) → DyckNF q)
    have he := hh.ofEq (fun x => general_peel_physicalProduct q (M2.extendWord x) J)
    convert he using 1 <;> ring

/-- The previously proved height-two physical product is an absolute base. -/
noncomputable def productBaseTwo : LowerProductDual 2 where
  coefficient := 144 * M2.lazySqrtConstant
  nonneg := mul_nonneg (by norm_num) M2.lazySqrtConstant_pos.le
  dual := physicalProduct_two_hasDual

/-- Height one is the literal peel of the unconditional height-two base. -/
noncomputable def productBaseOne : LowerProductDual 1 := productBaseTwo.peel

/-- Height zero is initialized without any higher-level event oracle. -/
noncomputable def productBaseZero : LowerProductDual 0 := productBaseOne.peel

/-- The low-height initialization uses one height-independent coefficient. -/
theorem productBase_coefficients :
    productBaseZero.coefficient = 576 * M2.lazySqrtConstant ∧
    productBaseOne.coefficient = 288 * M2.lazySqrtConstant ∧
    productBaseTwo.coefficient = 144 * M2.lazySqrtConstant := by
  simp only [productBaseZero, productBaseOne, productBaseTwo, LowerProductDual.peel]
  constructor
  · ring
  · exact ⟨by ring, trivial⟩

/-- Concrete native low-height block circuits used at all subsequent levels. -/
noncomputable def blockBase (r : ℕ) (hr : r ≤ 2) : NativeBlockFamily r := by
  match r with
  | 0 => exact NativeBlockFamily.ofDual productBaseZero
  | 1 => exact NativeBlockFamily.ofDual productBaseOne
  | 2 => exact NativeBlockFamily.ofDual productBaseTwo
  | r + 3 => omega

end MonoidProduct.FixedHeight.GeneralTerminal
