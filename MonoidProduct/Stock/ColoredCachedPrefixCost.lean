import MonoidProduct.Stock.ColoredCachedPrefix
import MonoidProduct.Stock.ColoredGeometry

/-! Unconditional physical-query cost for the actual cached prefix preparation. -/
namespace MonoidProduct.ColoredInversion
open QuantumQueryComplexity
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation

variable {n : ℕ} {V : Type} [Fintype V] [LinearOrder V]

/-- The cached core costs square-root interval size, uniformly on every cache and
all error histories; no cache-validity assumption is needed. -/
theorem cachedPrefixCore_cost (fuel depth a b : ℕ) (hab : a < b) (hb : b ≤ n)
    (cache : PSSummary n V) (x : CWord n V) :
    (cachedPrefixCore fuel depth a b hab hb cache).cost x ≤
      256 * (49 * uniformExtractionConstant + 1) * (depth + 16) * Real.sqrt ((b-a : ℕ) : ℝ) := by
  classical
  let C : ℝ := 49 * uniformExtractionConstant + 1
  have hC : 0 ≤ C := by dsimp [C]; unfold uniformExtractionConstant; positivity
  induction fuel generalizing depth a b cache with
  | zero =>
      change 0 ≤ _
      change 0 ≤ 256 * C * (depth + 16) * Real.sqrt ((b-a : ℕ) : ℝ)
      positivity
  | succ fuel ih =>
      rw [cachedPrefixCore]
      split_ifs with ht
      · change 0 ≤ _
        change 0 ≤ 256 * C * (depth + 16) * Real.sqrt ((b-a : ℕ) : ℝ)
        positivity
      · let m := (a+b)/2
        have hm : a < m ∧ m < b := prefix_midpoint_bounds (by omega)
        have hcontract := prefix_midpoint_contract (a := a) (b := b) (by omega)
        have hleft : Real.sqrt ((m-a : ℕ) : ℝ) ≤ (7/8 : ℝ)*Real.sqrt ((b-a : ℕ) : ℝ) :=
          sqrt_three_quarters_le hcontract.1
        have hright : Real.sqrt ((b-m : ℕ) : ℝ) ≤ (7/8 : ℝ)*Real.sqrt ((b-a : ℕ) : ℝ) :=
          sqrt_three_quarters_le hcontract.2
        have hcoef : 0 ≤ 256*C*((depth : ℝ)+17) := by positivity
        have hsum : (psSummaryOnSet (interval n a m) (depth+2)).cost x ≤
            16*C*((depth : ℝ)+3)*Real.sqrt ((b-a : ℕ) : ℝ) := by
          have hh := psSummaryOnSet_cost (interval n a m) (depth+2) x
          rw [card_interval (hm.2.le.trans hb)] at hh
          have hs : Real.sqrt ((m-a : ℕ) : ℝ) ≤ Real.sqrt ((b-a : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast (show m-a ≤ b-a by omega))
          push_cast at hh
          nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 16*C*((depth : ℝ)+3) by positivity)]
        have hcont : ∀ half : PSSummary n V,
            (if psIncompatible (psMerge cache half) then
              cachedPrefixCore fuel (depth+1) a m hm.1 (hm.2.le.trans hb) cache
             else cachedPrefixCore fuel (depth+1) m b hm.2 hb (psMerge cache half)).cost x ≤
             256*C*((depth : ℝ)+17)*(7/8)*Real.sqrt ((b-a : ℕ) : ℝ) := by
          intro half
          split_ifs
          · have hh := ih (depth+1) a m hm.1 (hm.2.le.trans hb) cache
            push_cast at hh
            have hs := mul_le_mul_of_nonneg_left hleft hcoef
            dsimp [C] at hs ⊢
            nlinarith
          · have hh := ih (depth+1) m b hm.2 hb (psMerge cache half)
            push_cast at hh
            have hs := mul_le_mul_of_nonneg_left hright hcoef
            dsimp [C] at hs ⊢
            nlinarith
        have htotal := bind_cost_le (psSummaryOnSet (interval n a m) (depth+2)) _ x hsum hcont
        change _ ≤ 256*C*((depth : ℝ)+16)*Real.sqrt ((b-a : ℕ) : ℝ)
        apply htotal.trans
        have hn : 0 ≤ (depth : ℝ) := Nat.cast_nonneg depth
        nlinarith [mul_nonneg hC (Real.sqrt_nonneg ((b-a : ℕ) : ℝ)),
          mul_nonneg hn (mul_nonneg hC (Real.sqrt_nonneg ((b-a : ℕ) : ℝ)))]

/-- The full cached prefix preparation obeys the same unconditional cap. -/
theorem cachedPrefix_cost (depth a b : ℕ) (hab : a < b) (hb : b ≤ n)
    (cache : PSSummary n V) (x : CWord n V) :
    (cachedPrefix depth a b hab hb cache).cost x ≤
      256 * (49 * uniformExtractionConstant + 1) * (depth + 16) * Real.sqrt ((b-a : ℕ) : ℝ) :=
  cachedPrefixCore_cost (b-a) depth a b hab hb cache x

end MonoidProduct.ColoredInversion
