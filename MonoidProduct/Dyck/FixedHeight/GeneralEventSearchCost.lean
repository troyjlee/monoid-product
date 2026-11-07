import MonoidProduct.Dyck.FixedHeight.GeneralEventSearch

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # All-input physical root cost of canonical level-two hull search -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.Infix.CappedQueryStopped MonoidProduct.ColoredInversion

/-- Candidate authentication costs at most one physical query, even for bad endpoints. -/
theorem generalEventReadHull_cost {n : ℕ} (a b : Fin (n+1)) (x : Word n) :
    (generalEventReadHull a b).cost x ≤ 1 := by
  rw [generalEventReadHull]
  split
  next h =>
    change (M2.readPhysical ⟨a.val,by have := b.isLt; omega⟩).cost x ≤ 1
    rw [M2.readPhysical_cost]
  next h => change (0:ℝ) ≤ 1; norm_num

/-- The suffix search and final authentication have a uniform public-window cap. -/
theorem generalEventFinish_cost {q : ℕ} (F : NativeBlockFamily q) {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n) (depth : ℕ)
    (b : Fin (n+1)) (x : Word n) :
    (generalEventFinish F J hhi depth b).cost x ≤
      16*F.coefficient*(depth+16)*Real.sqrt (J.length:ℝ)+1 := by
  have hC := F.nonneg
  rw [generalEventFinish]
  split
  next hg =>
    have hc := generalEventCached_cost F true depth J.lo b.val hg.1 (hg.2.trans hhi) 1 x
    have hs : Real.sqrt ((b.val-J.lo:ℕ):ℝ) ≤ Real.sqrt (J.length:ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show b.val-J.lo ≤ J.length by dsimp [M2.Window.length]; omega))
    have hh := hc.trans (mul_le_mul_of_nonneg_left hs (show 0 ≤ 16*F.coefficient*(depth+16) by positivity))
    exact bind_cost_le _ _ x hh (fun a => generalEventReadHull_cost a b x)
  next hg => change 0 ≤ _; positivity

/-- Absolute native-query multiplier for whole-window first level-two search. -/
noncomputable def generalEventSearchConstant {q : ℕ} (F : NativeBlockFamily q) : ℝ := 40*(F.coefficient+1)

/-- The multiplier is positive and independent of the input length. -/
theorem generalEventSearchConstant_pos {q : ℕ} (F : NativeBlockFamily q) : 0 < generalEventSearchConstant F := by
  unfold generalEventSearchConstant
  positivity [F.nonneg]

/-- Every branch, including all erroneous cached histories, has root physical cost. -/
theorem generalEventSearch_cost {q : ℕ} (F : NativeBlockFamily q) {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n) (depth : ℕ)
    (x : Word n) : (generalEventSearch F J hhi depth).cost x ≤
      generalEventSearchConstant F *(depth+16)*Real.sqrt (J.length:ℝ) := by
  have hC := F.nonneg
  rw [generalEventSearch]
  split
  next hJ =>
    have hL : 1 ≤ Real.sqrt (J.length:ℝ) := Real.one_le_sqrt.mpr (by
      exact_mod_cast (show 1 ≤ J.length by dsimp [M2.Window.length]; omega))
    have hp := generalEventCached_cost F false depth J.lo J.hi hJ hhi 1 x
    have hboth := bind_cost_le _ _ x hp (fun b => generalEventFinish_cost F J hhi depth b x)
    have hcont : ∀ p : DyckNF q,
        (if p = DyckNF.zero then
          (generalEventCached F false depth J.lo J.hi hJ hhi 1).bind (generalEventFinish F J hhi depth)
         else Preparation.pure none).cost x ≤
        32*F.coefficient*(depth+16)*Real.sqrt (J.length:ℝ)+1 := by
      intro p
      split
      · change _ ≤ _ at hboth
        dsimp only [M2.Window.length] at hboth ⊢
        linarith
      · change 0 ≤ _; positivity
    have hc := bind_cost_le _ _ x (F.cost J hhi (depth+2) x) hcont
    apply hc.trans
    unfold generalEventSearchConstant
    push_cast
    have hd : (0:ℝ) ≤ depth := Nat.cast_nonneg _
    nlinarith [mul_nonneg hC (Real.sqrt_nonneg (J.length:ℝ)),
      mul_nonneg hd (mul_nonneg hC (Real.sqrt_nonneg (J.length:ℝ))),
      mul_nonneg hd (Real.sqrt_nonneg (J.length:ℝ))]
  next hJ =>
    change 0 ≤ _
    have := generalEventSearchConstant_pos F
    positivity

end MonoidProduct.FixedHeight
