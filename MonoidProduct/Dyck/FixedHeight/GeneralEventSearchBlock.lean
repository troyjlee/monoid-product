import MonoidProduct.Dyck.FixedHeight.EventTwoSearchBlock

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Explicit native block interface for height-parametric physical search

The interface exposes the actual preparation on original physical coordinates,
its all-input finite cost cap, and its canonical measured correctness. It must
be instantiated from lower-height native products in the height induction.
-/
namespace MonoidProduct.FixedHeight
open MonoidProduct.Infix.CappedQueryStopped

/-- Amplified native physical products at height `q`, with a uniform root-width
coefficient and geometric error. This is a visible induction hypothesis. -/
structure NativeBlockFamily (q : ℕ) where
  coefficient : ℝ
  nonneg : 0 ≤ coefficient
  block : ∀ {n : ℕ} (J : M2.Window), J.hi ≤ n → ℕ →
    Preparation (Fin n) M2.LazyLetter (DyckNF q)
  cost : ∀ {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n) (depth : ℕ) (x : Word n),
    (block J hhi depth).cost x ≤ coefficient * (depth+1) * Real.sqrt (J.length : ℝ)
  correct : ∀ {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n) (depth : ℕ) (x : Word n),
    1 - (1/8:ℝ)^(depth+1) ≤ (block J hhi depth).prob x
      (physicalProduct q (M2.extendWord x) J)

/-- The already proved native M₂ product instantiates the general interface. -/
noncomputable def NativeBlockFamily.two : NativeBlockFamily 2 where
  coefficient := eventTwoBlockConstant
  nonneg := eventTwoBlockConstant_pos.le
  block := eventTwoBlock
  cost := eventTwoBlock_cost
  correct := eventTwoBlock_correct

end MonoidProduct.FixedHeight
