import MonoidProduct.Dyck.FixedHeight.GeneralHeightDataBase

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Acyclic extension of the simultaneous physical height data

This constructor only joins already proved next-level objects. It does not
assume their existence or manufacture any query-bound hypotheses.
-/
namespace MonoidProduct.FixedHeight
open GeneralTerminal GeneralSamplerStage

/-- Native extraction increases the lower-product coefficient only linearly. -/
theorem NativeBlockFamily.ofDual_coefficient_le {q : ℕ} (D : LowerProductDual q)
    {H : ℝ} (hH : 1 ≤ H) (hD : D.coefficient ≤ H) :
    (NativeBlockFamily.ofDual D).coefficient ≤ 131072 * H := by
  change 8 * 8192 * (1 + D.coefficient) ≤ _
  nlinarith

/-- Extend all lower products and eligible witnesses with a proved next-level
product and same-dual witness, enlarging the common coefficient once. -/
noncomputable def HeightData.extend {h t : ℕ} {H K : ℝ} (P : HeightData h t H)
    (hHK : H ≤ K)
    (D : LowerProductDual (t + 1)) (hD : D.coefficient ≤ K)
    (hB : (NativeBlockFamily.ofDual D).coefficient ≤ K)
    (E : DetectorFamily (t + 1) (carrierTierLower h (t + 1))
      (carrierTierUpper h (t + 1)))
    (hN : E.negative = heightNegative K (t + 1))
    (hP : E.positive = heightPositive K (t + 1))
    (hε : E.exponent = heightDelta (t + 1)) : HeightData h (t + 1) K := by
  let old := P.enlarge hHK
  let product (r : ℕ) (hr : r ≤ t + 1) : LowerProductDual r := by
    by_cases ht : r ≤ t
    · exact old.product r ht
    · have he : r = t + 1 := by omega
      subst r
      exact D
  let block (r : ℕ) (hr : r ≤ t + 1) : NativeBlockFamily r := by
    by_cases ht : r ≤ t
    · exact old.block r ht
    · have he : r = t + 1 := by omega
      subst r
      exact NativeBlockFamily.ofDual D
  let eligible (r : ℕ) (h1 : 1 ≤ r) (hr : r ≤ t + 1) :
      DetectorFamily r (carrierTierLower h r) (carrierTierUpper h r) := by
    by_cases ht : r ≤ t
    · exact old.eligible r h1 ht
    · have he : r = t + 1 := by omega
      subst r
      exact E
  refine {
    coefficient_one := old.coefficient_one
    product := product
    product_bound := ?_
    block := block
    block_bound := ?_
    eligible := eligible
    negative := ?_
    positive := ?_
    exponent := ?_ }
  · intro r hr
    dsimp only [product]
    split_ifs with ht
    · exact old.product_bound r ht
    · have he : r = t + 1 := by omega
      subst r
      exact hD
  · intro r hr
    dsimp only [block]
    split_ifs with ht
    · exact old.block_bound r ht
    · have he : r = t + 1 := by omega
      subst r
      exact hB
  · intro r h1 hr
    dsimp only [eligible]
    split_ifs with ht
    · exact old.negative r h1 ht
    · have he : r = t + 1 := by omega
      subst r
      exact hN
  · intro r h1 hr
    dsimp only [eligible]
    split_ifs with ht
    · exact old.positive r h1 ht
    · have he : r = t + 1 := by omega
      subst r
      exact hP
  · intro r h1 hr
    dsimp only [eligible]
    split_ifs with ht
    · exact old.exponent r h1 ht
    · have he : r = t + 1 := by omega
      subst r
      exact hε

end MonoidProduct.FixedHeight
