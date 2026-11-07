import MonoidProduct.Dyck.FixedHeight.GeneralFinderLocalCost

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

/-! # All-input fourth-root cost of the nested general physical finder -/
namespace MonoidProduct.FixedHeight.GeneralFinder
open MonoidProduct.M2 CarrierBase MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.ColoredInversion

/-- The actual nested finder has a finite fourth-root query bound on every
input and every erroneous measured history. Inherited height coefficients occur
linearly in `workCoefficient`; physical bisection adds no logarithmic degree. -/
theorem extremal_cost {Q G D n : ℕ}
    (B : ∀ q, q ≤ Q → NativeBlockFamily q)
    (F : ∀ q, q ≤ Q → GeneralNativeDetector q G D)
    (q : ℕ) (hq : q ≤ Q) (right : Bool) (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : GeneralCarrier G D b J S)
    (hKW : carrierSize J S ≤ W) (t : ℕ) (x : Word n) :
    (extremal B F q hq right b W J S hJ hhi hD t).cost x ≤
      workCoefficient B F b q hq*((t:ℝ)+64)*finderRoot J.length W := by
  let C := generalEventSearchConstant (B q hq)
  let T := ∑ r : Fin q, workCoefficient B F b r.val (r.isLt.le.trans hq)
  let A := (2*D+q)*C+T+detectorCoefficient (F q hq) b
  let R := finderRoot J.length W
  have hC : 0 ≤ C := (generalEventSearchConstant_pos _).le
  have hT : 0 ≤ T := Finset.sum_nonneg (fun r _ => workCoefficient_nonneg B F b _ _)
  have hN := detectorCoefficient_nonneg (F q hq) b
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hR : 0 ≤ R := finderRoot_nonneg _ _
  have hW : workCoefficient B F b q hq = 32*A := by rw [workCoefficient]
  rw [hW]
  by_cases hk : carrierSize J S = 0
  · rw [extremal, dite_eq_left hk]
    change (0:ℝ) ≤ _
    positivity
  · have hkpos := Nat.pos_of_ne_zero hk
    by_cases hn : J.length ≤ b
    · rw [extremal, dite_eq_right hk, dite_eq_left hn]
      have hc := scan_cost (B q hq) right J S hhi W t (cappedBaseList J S hhi) x
      have hlist : ((cappedBaseList J S hhi).length:ℝ) ≤ 2*D := by
        exact_mod_cast (cappedBaseList_length J S hhi hJ).trans
          (hD.small (show J.Within J from ⟨le_rfl,le_rfl⟩) hn)
      have hp := mul_le_mul_of_nonneg_left (sqrt_min_le_finderRoot J.length W)
        (show 0 ≤ C*((t:ℝ)+16) by positivity)
      have hh := mul_le_mul hlist hp (by positivity :
        0 ≤ C*((t:ℝ)+16)*Real.sqrt ((min J.length W:ℕ):ℝ)) (by positivity)
      have hbase : (2*D:ℝ)*C ≤ A := by dsimp [A]; nlinarith [Nat.cast_nonneg q (α:=ℝ)]
      have hm := mul_le_mul_of_nonneg_right hbase (show 0 ≤ ((t:ℝ)+16)*R by positivity)
      change _ ≤ 32*A*((t:ℝ)+64)*R
      dsimp only [C, R] at hp hh
      nlinarith [mul_nonneg hA hR, mul_nonneg (Nat.cast_nonneg t (α:=ℝ)) (mul_nonneg hA hR)]
    · have hL := firstHalf_within J hJ
      have hRt := secondHalf_within J hJ
      let left := extremal B F q hq right b W J.firstHalf S (firstHalf_ordered J)
        (hL.2.trans hhi) (hD.restrict hL) (t+1)
      let rightChild := extremal B F q hq right b W J.secondHalf S (secondHalf_ordered J hJ)
        (hRt.2.trans hhi) (hD.restrict hRt) (t+1)
      let Z := 32*A*((t:ℝ)+65)*(15/16)*R
      have hZ : 0 ≤ Z := by dsimp [Z]; positivity
      have hcontract (H : Window) (hs : 4*H.length ≤ 3*J.length) :
          finderRoot H.length W ≤ (15/16:ℝ)*R :=
        finderRoot_contract (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (Nat.cast_nonneg _) (by exact_mod_cast hs) le_rfl
      have hl : left.cost x ≤ Z := by
        have hh := extremal_cost B F q hq right b W J.firstHalf S (firstHalf_ordered J)
          (hL.2.trans hhi) (hD.restrict hL) ((carrierSize_restrict hL).trans hKW) (t+1) x
        have hs := hcontract J.firstHalf
          (cappedFinder_three_quarters (by have := hD.scale_pos; omega)).1
        have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 32*A*((t:ℝ)+65) by positivity)
        rw [hW] at hh
        push_cast at hh
        dsimp only [Z]
        nlinarith
      have hr : rightChild.cost x ≤ Z := by
        have hh := extremal_cost B F q hq right b W J.secondHalf S (secondHalf_ordered J hJ)
          (hRt.2.trans hhi) (hD.restrict hRt) ((carrierSize_restrict hRt).trans hKW) (t+1) x
        have hs := hcontract J.secondHalf
          (cappedFinder_three_quarters (by have := hD.scale_pos; omega)).2
        have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 32*A*((t:ℝ)+65) by positivity)
        rw [hW] at hh
        push_cast at hh
        dsimp only [Z]
        nlinarith
      let Ps := List.ofFn fun r : Fin q =>
        extremal B F r.val (r.isLt.le.trans hq) true b W J.firstHalf S (firstHalf_ordered J)
          (hL.2.trans hhi) (hD.restrict hL) (t+1)
      have hlow (r : Fin q) :
          (extremal B F r.val (r.isLt.le.trans hq) true b W J.firstHalf S (firstHalf_ordered J)
            (hL.2.trans hhi) (hD.restrict hL) (t+1)).cost x ≤
          workCoefficient B F b r.val (r.isLt.le.trans hq)*((t:ℝ)+65)*R := by
        have hh := extremal_cost B F r.val (r.isLt.le.trans hq) true b W J.firstHalf S
          (firstHalf_ordered J) (hL.2.trans hhi) (hD.restrict hL)
          ((carrierSize_restrict hL).trans hKW) (t+1) x
        have hlen : J.firstHalf.length ≤ J.length :=
          (finderHalf_bounds J hD.scale_pos hn).1.le
        have hs := finderRoot_mono (Nat.cast_nonneg _) (Nat.cast_nonneg W)
          (show (J.firstHalf.length:ℝ) ≤ J.length by exact_mod_cast hlen) le_rfl
        have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤
          workCoefficient B F b r.val (r.isLt.le.trans hq)*((t:ℝ)+65) by
            positivity [workCoefficient_nonneg B F b r.val (r.isLt.le.trans hq)])
        push_cast at hh
        have hh' : (extremal B F r.val (r.isLt.le.trans hq) true b W J.firstHalf S
            (firstHalf_ordered J) (hL.2.trans hhi) (hD.restrict hL) (t+1)).cost x ≤
            workCoefficient B F b r.val (r.isLt.le.trans hq)*((t:ℝ)+65)*finderRoot J.firstHalf.length W := by
          convert hh using 1 <;> ring
        exact hh'.trans hm
      have hsum : (Ps.map (fun P => P.cost x)).sum ≤ T*((t:ℝ)+65)*R := by
        dsimp only [Ps, T]
        simp only [List.map_ofFn, List.sum_ofFn]
        calc
          _ ≤ ∑ r : Fin q, workCoefficient B F b r.val (r.isLt.le.trans hq)*((t:ℝ)+65)*R :=
            Finset.sum_le_sum (fun r _ => hlow r)
          _ = _ := by rw [Finset.sum_mul, Finset.sum_mul]
      let X := crossingList (B q hq) right J S hhi W t Ps
      have hx : X.cost x ≤ (T+q*C)*((t:ℝ)+65)*R := by
        have hc := crossingList_cost (B q hq) right J S hhi W t Ps x
        have hp := mul_le_mul_of_nonneg_left (sqrt_min_le_finderRoot J.length W)
          (show 0 ≤ C*((t:ℝ)+16) by positivity)
        have hlen : Ps.length = q := List.length_ofFn
        rw [hlen] at hc
        have hm := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg q (α:=ℝ))
        change _ ≤ _ at hc
        nlinarith [mul_nonneg (Nat.cast_nonneg q (α:=ℝ)) (mul_nonneg hC hR)]
      let detect := if right then
        (F q hq).decision J.secondHalf S (hRt.2.trans hhi) (hD.restrict hRt) W t
        else (F q hq).decision J.firstHalf S (hL.2.trans hhi) (hD.restrict hL) W t
      have hd : detect.cost x ≤ detectorCoefficient (F q hq) b*t*R := by
        cases right
        · exact decision_cost_root (F q hq) J J.firstHalf S hL hhi hD W t (by omega) hkpos hKW x
        · exact decision_cost_root (F q hq) J J.secondHalf S hRt hhi hD W t (by omega) hkpos hKW x
      let first := if right then rightChild else left
      let last := if right then left else rightChild
      have hf : first.cost x ≤ Z := by cases right <;> assumption
      have he : last.cost x ≤ Z := by cases right <;> assumption
      let after := fun found : Option (SourceHull n) => match found with
        | some e => Preparation.pure (some e)
        | none => last
      have ha : ∀ found, (after found).cost x ≤ Z := by
        intro found; cases found with
        | none => exact he
        | some e => exact hZ
      have hcross := bind_cost_le X after x (le_refl _) ha
      let next := fun yes : Bool => if yes then first else X.bind after
      have hnext : ∀ yes, (next yes).cost x ≤ X.cost x+Z := by
        intro yes; cases yes with
        | false => exact hcross
        | true => change first.cost x ≤ _; linarith [X.cost_nonneg x]
      have hall := bind_cost_le detect next x hd hnext
      rw [extremal, dite_eq_right hk, dite_eq_right hn]
      change (detect.bind next).cost x ≤ 32*A*((t:ℝ)+64)*R
      have hlocal : detectorCoefficient (F q hq) b*t*R+X.cost x ≤ A*((t:ℝ)+65)*R := by
        dsimp only [A]
        nlinarith [mul_nonneg hN hR, mul_nonneg (Nat.cast_nonneg D (α:=ℝ)) (mul_nonneg hC hR),
          mul_nonneg (Nat.cast_nonneg t (α:=ℝ))
            (mul_nonneg (Nat.cast_nonneg D (α:=ℝ)) (mul_nonneg hC hR))]
      dsimp only [Z] at hall
      nlinarith [mul_nonneg hA hR,
        mul_nonneg (Nat.cast_nonneg t (α:=ℝ)) (mul_nonneg hA hR)]
termination_by (q, J.length)
decreasing_by
  · exact Prod.Lex.right q (finderHalf_bounds J hD.scale_pos hn).1
  · exact Prod.Lex.right q (finderHalf_bounds J hD.scale_pos hn).2.1
  · exact Prod.Lex.left _ _ r.isLt

end MonoidProduct.FixedHeight.GeneralFinder
