import MonoidProduct.Dyck.FixedHeight.EventTwoSearch

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # All-input physical root cost of canonical level-two hull search -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.Infix.CappedQueryStopped MonoidProduct.ColoredInversion

/-- Candidate authentication costs at most one physical query, even for bad endpoints. -/
theorem eventTwoReadHull_cost {n : ℕ} (a b : Fin (n+1)) (x : Word n) :
    (eventTwoReadHull a b).cost x ≤ 1 := by
  rw [eventTwoReadHull]
  split
  next h =>
    change (M2.readPhysical ⟨a.val,by have := b.isLt; omega⟩).cost x ≤ 1
    rw [M2.readPhysical_cost]
  next h => change (0:ℝ) ≤ 1; norm_num

/-- The suffix search and final authentication have a uniform public-window cap. -/
theorem eventTwoFinish_cost {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n) (depth : ℕ)
    (b : Fin (n+1)) (x : Word n) :
    (eventTwoFinish J hhi depth b).cost x ≤
      16*eventTwoBlockConstant*(depth+16)*Real.sqrt (J.length:ℝ)+1 := by
  have hC := eventTwoBlockConstant_pos.le
  rw [eventTwoFinish]
  split
  next hg =>
    have hc := eventTwoCached_cost true depth J.lo b.val hg.1 (hg.2.trans hhi) 1 x
    have hs : Real.sqrt ((b.val-J.lo:ℕ):ℝ) ≤ Real.sqrt (J.length:ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show b.val-J.lo ≤ J.length by dsimp [M2.Window.length]; omega))
    have hh := hc.trans (mul_le_mul_of_nonneg_left hs (show 0 ≤ 16*eventTwoBlockConstant*(depth+16) by positivity))
    exact bind_cost_le _ _ x hh (fun a => eventTwoReadHull_cost a b x)
  next hg => change 0 ≤ _; positivity

/-- Absolute native-query multiplier for whole-window first level-two search. -/
noncomputable def eventTwoSearchConstant : ℝ := 40*(eventTwoBlockConstant+1)

/-- The multiplier is positive and independent of the input length. -/
theorem eventTwoSearchConstant_pos : 0 < eventTwoSearchConstant := by
  unfold eventTwoSearchConstant
  positivity [eventTwoBlockConstant_pos]

/-- Every branch, including all erroneous cached histories, has root physical cost. -/
theorem eventTwoSearch_cost {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n) (depth : ℕ)
    (x : Word n) : (eventTwoSearch J hhi depth).cost x ≤
      eventTwoSearchConstant*(depth+16)*Real.sqrt (J.length:ℝ) := by
  have hC := eventTwoBlockConstant_pos.le
  rw [eventTwoSearch]
  split
  next hJ =>
    have hL : 1 ≤ Real.sqrt (J.length:ℝ) := Real.one_le_sqrt.mpr (by
      exact_mod_cast (show 1 ≤ J.length by dsimp [M2.Window.length]; omega))
    have hp := eventTwoCached_cost false depth J.lo J.hi hJ hhi 1 x
    have hboth := bind_cost_le _ _ x hp (fun b => eventTwoFinish_cost J hhi depth b x)
    have hcont : ∀ p : DyckNF 2,
        (if p = DyckNF.zero then
          (eventTwoCached false depth J.lo J.hi hJ hhi 1).bind (eventTwoFinish J hhi depth)
         else Preparation.pure none).cost x ≤
        32*eventTwoBlockConstant*(depth+16)*Real.sqrt (J.length:ℝ)+1 := by
      intro p
      split
      · change _ ≤ _ at hboth
        dsimp only [M2.Window.length] at hboth ⊢
        linarith
      · change 0 ≤ _; positivity
    have hc := bind_cost_le _ _ x (eventTwoBlock_cost J hhi (depth+2) x) hcont
    apply hc.trans
    unfold eventTwoSearchConstant
    push_cast
    have hd : (0:ℝ) ≤ depth := Nat.cast_nonneg _
    nlinarith [mul_nonneg hC (Real.sqrt_nonneg (J.length:ℝ)),
      mul_nonneg hd (mul_nonneg hC (Real.sqrt_nonneg (J.length:ℝ))),
      mul_nonneg hd (Real.sqrt_nonneg (J.length:ℝ))]
  next hJ =>
    change 0 ≤ _
    have := eventTwoSearchConstant_pos
    positivity

end MonoidProduct.FixedHeight
