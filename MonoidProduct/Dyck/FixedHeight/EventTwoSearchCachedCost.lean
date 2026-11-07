import MonoidProduct.Dyck.FixedHeight.EventTwoSearchCached
import MonoidProduct.Stock.ColoredGeometry

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Root-cost cached boundary search on all physical histories -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.Infix.CappedQueryStopped MonoidProduct.ColoredInversion

/-- Either exposed half has at most the parent physical length. -/
theorem eventTwoHalf_length_le (right : Bool) {a m b : ℕ} (ham : a ≤ m) (hmb : m ≤ b) :
    (eventTwoHalf right a m b).length ≤ b-a := by
  cases right <;> simp [eventTwoHalf, M2.Window.length] <;> omega

/-- Every cache and every possible erroneous history obeys a root-width bound.
The depth multiplier pays for summable amplification, with no logarithmic loss. -/
theorem eventTwoCachedCore_cost {n : ℕ} (right : Bool) (fuel depth a b : ℕ)
    (hab : a < b) (hb : b ≤ n) (cache : DyckNF 2) (x : Word n) :
    (eventTwoCachedCore right fuel depth a b hab hb cache).cost x ≤
      16 * eventTwoBlockConstant * (depth+16) * Real.sqrt ((b-a : ℕ) : ℝ) := by
  classical
  let C := eventTwoBlockConstant
  have hC : 0 ≤ C := eventTwoBlockConstant_pos.le
  induction fuel generalizing depth a b cache with
  | zero => change 0 ≤ _; positivity
  | succ fuel ih =>
    rw [eventTwoCachedCore]
    split
    next ht =>
      change 0 ≤ _; positivity
    next ht =>
      let m := (a+b)/2
      have hm : a < m ∧ m < b := prefix_midpoint_bounds (by omega)
      have hcontract := prefix_midpoint_contract (a := a) (b := b) (by omega)
      have hleft : Real.sqrt ((m-a : ℕ) : ℝ) ≤ (7/8:ℝ)*Real.sqrt ((b-a : ℕ) : ℝ) :=
        sqrt_three_quarters_le hcontract.1
      have hright : Real.sqrt ((b-m : ℕ) : ℝ) ≤ (7/8:ℝ)*Real.sqrt ((b-a : ℕ) : ℝ) :=
        sqrt_three_quarters_le hcontract.2
      have hblockhi : (eventTwoHalf right a m b).hi ≤ n := by
        cases right <;> simp [eventTwoHalf] <;> omega
      have hstep : (eventTwoBlock (eventTwoHalf right a m b) hblockhi (depth+2)).cost x ≤
          C*((depth:ℝ)+3)*Real.sqrt ((b-a:ℕ):ℝ) := by
        have hc := eventTwoBlock_cost (eventTwoHalf right a m b) hblockhi (depth+2) x
        have hs := Real.sqrt_le_sqrt (show ((eventTwoHalf right a m b).length:ℝ) ≤
            ((b-a:ℕ):ℝ) by exact_mod_cast eventTwoHalf_length_le right hm.1.le hm.2.le)
        push_cast at hc
        have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ C*((depth:ℝ)+3) by positivity)
        dsimp [C] at hh
        nlinarith
      have hcont : ∀ half : DyckNF 2,
          (if eventTwoGoLeft right (eventTwoMerge right cache half) then
            eventTwoCachedCore right fuel (depth+1) a m hm.1 (hm.2.le.trans hb)
              (if right then eventTwoMerge right cache half else cache)
           else eventTwoCachedCore right fuel (depth+1) m b hm.2 hb
              (if right then cache else eventTwoMerge right cache half)).cost x ≤
          16*C*((depth:ℝ)+17)*(7/8)*Real.sqrt ((b-a:ℕ):ℝ) := by
        intro half
        split
        · have hc := ih (depth+1) a m hm.1 (hm.2.le.trans hb)
            (if right then eventTwoMerge right cache half else cache)
          push_cast at hc
          have hs := mul_le_mul_of_nonneg_left hleft (show 0 ≤ 16*C*((depth:ℝ)+17) by positivity)
          nlinarith
        · have hc := ih (depth+1) m b hm.2 hb
            (if right then cache else eventTwoMerge right cache half)
          push_cast at hc
          have hs := mul_le_mul_of_nonneg_left hright (show 0 ≤ 16*C*((depth:ℝ)+17) by positivity)
          nlinarith
      have hc := bind_cost_le _ _ x hstep hcont
      apply hc.trans
      change _ ≤ 16*C*((depth:ℝ)+16)*Real.sqrt ((b-a:ℕ):ℝ)
      nlinarith [mul_nonneg hC (Real.sqrt_nonneg ((b-a:ℕ):ℝ)),
        mul_nonneg (Nat.cast_nonneg depth (α:=ℝ)) (mul_nonneg hC (Real.sqrt_nonneg ((b-a:ℕ):ℝ)))]

/-- Sufficient-fuel cached search retains the same root-width cap. -/
theorem eventTwoCached_cost {n : ℕ} (right : Bool) (depth a b : ℕ)
    (hab : a < b) (hb : b ≤ n) (cache : DyckNF 2) (x : Word n) :
    (eventTwoCached right depth a b hab hb cache).cost x ≤
      16 * eventTwoBlockConstant * (depth+16) * Real.sqrt ((b-a:ℕ):ℝ) :=
  eventTwoCachedCore_cost right (b-a) depth a b hab hb cache x

end MonoidProduct.FixedHeight
