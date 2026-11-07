import MonoidProduct.Dyck.FixedHeight.GeneralEventSearchCached
import MonoidProduct.Stock.ColoredGeometry

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Root-cost cached boundary search on all physical histories -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.Infix.CappedQueryStopped MonoidProduct.ColoredInversion

/-- Either exposed half has at most the parent physical length. -/
theorem generalEventHalf_length_le (right : Bool) {a m b : ℕ} (ham : a ≤ m) (hmb : m ≤ b) :
    (generalEventHalf right a m b).length ≤ b-a := by
  cases right <;> simp [generalEventHalf, M2.Window.length] <;> omega

/-- Every cache and every possible erroneous history obeys a root-width bound.
The depth multiplier pays for summable amplification, with no logarithmic loss. -/
theorem generalEventCachedCore_cost {q : ℕ} (F : NativeBlockFamily q) {n : ℕ} (right : Bool) (fuel depth a b : ℕ)
    (hab : a < b) (hb : b ≤ n) (cache : DyckNF q) (x : Word n) :
    (generalEventCachedCore F right fuel depth a b hab hb cache).cost x ≤
      16 * F.coefficient * (depth+16) * Real.sqrt ((b-a : ℕ) : ℝ) := by
  classical
  let C := F.coefficient
  have hC : 0 ≤ C := F.nonneg
  induction fuel generalizing depth a b cache with
  | zero => change 0 ≤ _; positivity
  | succ fuel ih =>
    rw [generalEventCachedCore]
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
      have hblockhi : (generalEventHalf right a m b).hi ≤ n := by
        cases right <;> simp [generalEventHalf] <;> omega
      have hstep : (F.block (generalEventHalf right a m b) hblockhi (depth+2)).cost x ≤
          C*((depth:ℝ)+3)*Real.sqrt ((b-a:ℕ):ℝ) := by
        have hc := F.cost (generalEventHalf right a m b) hblockhi (depth+2) x
        have hs := Real.sqrt_le_sqrt (show ((generalEventHalf right a m b).length:ℝ) ≤
            ((b-a:ℕ):ℝ) by exact_mod_cast generalEventHalf_length_le right hm.1.le hm.2.le)
        push_cast at hc
        have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ C*((depth:ℝ)+3) by positivity)
        dsimp [C] at hh
        nlinarith
      have hcont : ∀ half : DyckNF q,
          (if generalEventGoLeft right (generalEventMerge right cache half) then
            generalEventCachedCore F right fuel (depth+1) a m hm.1 (hm.2.le.trans hb)
              (if right then generalEventMerge right cache half else cache)
           else generalEventCachedCore F right fuel (depth+1) m b hm.2 hb
              (if right then cache else generalEventMerge right cache half)).cost x ≤
          16*C*((depth:ℝ)+17)*(7/8)*Real.sqrt ((b-a:ℕ):ℝ) := by
        intro half
        split
        · have hc := ih (depth+1) a m hm.1 (hm.2.le.trans hb)
            (if right then generalEventMerge right cache half else cache)
          push_cast at hc
          have hs := mul_le_mul_of_nonneg_left hleft (show 0 ≤ 16*C*((depth:ℝ)+17) by positivity)
          nlinarith
        · have hc := ih (depth+1) m b hm.2 hb
            (if right then cache else generalEventMerge right cache half)
          push_cast at hc
          have hs := mul_le_mul_of_nonneg_left hright (show 0 ≤ 16*C*((depth:ℝ)+17) by positivity)
          nlinarith
      have hc := bind_cost_le _ _ x hstep hcont
      apply hc.trans
      change _ ≤ 16*C*((depth:ℝ)+16)*Real.sqrt ((b-a:ℕ):ℝ)
      nlinarith [mul_nonneg hC (Real.sqrt_nonneg ((b-a:ℕ):ℝ)),
        mul_nonneg (Nat.cast_nonneg depth (α:=ℝ)) (mul_nonneg hC (Real.sqrt_nonneg ((b-a:ℕ):ℝ)))]

/-- Sufficient-fuel cached search retains the same root-width cap. -/
theorem generalEventCached_cost {q : ℕ} (F : NativeBlockFamily q) {n : ℕ} (right : Bool) (depth a b : ℕ)
    (hab : a < b) (hb : b ≤ n) (cache : DyckNF q) (x : Word n) :
    (generalEventCached F right depth a b hab hb cache).cost x ≤
      16 * F.coefficient * (depth+16) * Real.sqrt ((b-a:ℕ):ℝ) :=
  generalEventCachedCore_cost F right (b-a) depth a b hab hb cache x

end MonoidProduct.FixedHeight
