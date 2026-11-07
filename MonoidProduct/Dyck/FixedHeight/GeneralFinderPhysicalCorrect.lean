import MonoidProduct.Dyck.FixedHeight.GeneralFinderError

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

/-! # Canonical measured correctness of the nested physical extremal finder -/
namespace MonoidProduct.FixedHeight.GeneralFinder
open MonoidProduct.M2 CarrierBase MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.ColoredInversion

/-- Cumulative physical volume is monotone in event height. -/
theorem liftVolume_mono_level {n r q : ℕ} (hr : r ≤ q) (J : Window) (S : PublicMask)
    (x : Word n) : liftVolume r J S x ≤ liftVolume q J S x := by
  unfold liftVolume lowerEventVolume
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr)
    (fun _ _ _ => Nat.zero_le _)

/-- Physical restriction decreases the same cumulative volume at every height. -/
theorem liftVolume_restrict {n q : ℕ} {J H : Window} {S : PublicMask}
    (hH : H.Within J) (x : Word n) : liftVolume q H S x ≤ liftVolume q J S x :=
  lowerEventVolume_restrict hH (Finset.Subset.refl _) q

/-- The actual nested finder attains its canonical finite specification under
the single public U_q allowance, with a depth-summable error independent of
physical length and carrier size. No hidden event oracle is used. -/
theorem extremal_correct {Q G D n : ℕ}
    (B : ∀ q, q ≤ Q → NativeBlockFamily q)
    (F : ∀ q, q ≤ Q → GeneralNativeDetector q G D)
    (q : ℕ) (hq : q ≤ Q) (right : Bool) (b W : ℕ) (J : Window) (S : PublicMask)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : GeneralCarrier G D b J S)
    (t : ℕ) (x : Word n) (hV : liftVolume q J S x ≤ W) :
    1-errorCoefficient D q*(1/4:ℝ)^t ≤
      (extremal B F q hq right b W J S hJ hhi hD t).prob x
        (extremalSpec q right b W J S hJ hhi hD x) := by
  let A := errorCoefficient D q
  let T := ∑ r : Fin q, errorCoefficient D r.val
  let p : ℝ := (1/4)^t
  have hA : 0 ≤ A := errorCoefficient_nonneg D q
  have hT : 0 ≤ T := Finset.sum_nonneg (fun r _ => errorCoefficient_nonneg D r.val)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hrec : (1/4:ℝ)^(t+1) = p/4 := by dsimp [p]; rw [pow_succ]; ring
  have hAe : A = 4*(2*D+q+1+T) := by dsimp [A]; rw [errorCoefficient]
  by_cases hk : carrierSize J S = 0
  · rw [extremal, dite_eq_left hk, extremalSpec, dite_eq_left hk,
      Preparation.pure_prob]
    simp only [ite_true]
    exact sub_le_self _ (mul_nonneg hA hp)
  · by_cases hn : J.length ≤ b
    · rw [extremal, dite_eq_right hk, dite_eq_left hn,
        extremalSpec, dite_eq_right hk, dite_eq_left hn]
      have hc := scan_correct (B q hq) right J S hhi W t (cappedBaseList J S hhi) x
      have hlist : ((cappedBaseList J S hhi).length:ℝ) ≤ 2*D := by
        exact_mod_cast (cappedBaseList_length J S hhi hJ).trans
          (hD.small (show J.Within J from ⟨le_rfl,le_rfl⟩) hn)
      have hep := pivotError_le t
      have hm := mul_le_mul hlist hep (by positivity : 0 ≤ 5*(1/8:ℝ)^(t+3)) (by positivity)
      have hbase : (2*D:ℝ) ≤ A := by rw [hAe]; nlinarith [Nat.cast_nonneg D (α:=ℝ), Nat.cast_nonneg q (α:=ℝ)]
      have hpay := mul_le_mul_of_nonneg_right hbase hp
      change 1-A*p ≤ _
      linarith
    · have hL := firstHalf_within J hJ
      have hR := secondHalf_within J hJ
      let left := extremal B F q hq right b W J.firstHalf S (firstHalf_ordered J)
        (hL.2.trans hhi) (hD.restrict hL) (t+1)
      let rightChild := extremal B F q hq right b W J.secondHalf S (secondHalf_ordered J hJ)
        (hR.2.trans hhi) (hD.restrict hR) (t+1)
      let ls := extremalSpec q right b W J.firstHalf S (firstHalf_ordered J)
        (hL.2.trans hhi) (hD.restrict hL) x
      let rs := extremalSpec q right b W J.secondHalf S (secondHalf_ordered J hJ)
        (hR.2.trans hhi) (hD.restrict hR) x
      have hl : 1-A*(p/4) ≤ left.prob x ls := by
        have hh := extremal_correct B F q hq right b W J.firstHalf S (firstHalf_ordered J)
          (hL.2.trans hhi) (hD.restrict hL) (t+1) x ((liftVolume_restrict hL x).trans hV)
        rwa [hrec] at hh
      have hr : 1-A*(p/4) ≤ rightChild.prob x rs := by
        have hh := extremal_correct B F q hq right b W J.secondHalf S (secondHalf_ordered J hJ)
          (hR.2.trans hhi) (hD.restrict hR) (t+1) x ((liftVolume_restrict hR x).trans hV)
        rwa [hrec] at hh
      let Ps := fun r : Fin q =>
        extremal B F r.val (r.isLt.le.trans hq) true b W J.firstHalf S (firstHalf_ordered J)
          (hL.2.trans hhi) (hD.restrict hL) (t+1)
      let ss := fun r : Fin q =>
        extremalSpec r.val true b W J.firstHalf S (firstHalf_ordered J)
          (hL.2.trans hhi) (hD.restrict hL) x
      let errs := fun r : Fin q => errorCoefficient D r.val*(p/4)
      have hlow (r : Fin q) : 1-errs r ≤ (Ps r).prob x (ss r) := by
        have hv := (liftVolume_restrict (q:=r.val) hL x).trans
          ((liftVolume_mono_level r.isLt.le J S x).trans hV)
        have hh := extremal_correct B F r.val (r.isLt.le.trans hq) true b W J.firstHalf S
          (firstHalf_ordered J) (hL.2.trans hhi) (hD.restrict hL) (t+1) x hv
        rwa [hrec] at hh
      let X := crossingList (B q hq) right J S hhi W t (List.ofFn Ps)
      let cs := crossingListSpec q right J S hhi W x (List.ofFn ss)
      let E := (T/4+q)*p
      have hE : 0 ≤ E := by dsimp [E]; positivity
      have hx : 1-E ≤ X.prob x cs := by
        have hh := crossingList_correct_ofFn (B q hq) right J S hhi W t x Ps ss errs
          (fun r => mul_nonneg (errorCoefficient_nonneg D r.val) (by positivity)) hlow
        have he : (∑ r, errs r) = T*(p/4) := by dsimp [errs, T]; rw [Finset.sum_mul]
        rw [he] at hh
        have hm := mul_le_mul_of_nonneg_left (pivotError_le t) (Nat.cast_nonneg q (α:=ℝ))
        dsimp only [E]
        linarith
      let first := if right then rightChild else left
      let last := if right then left else rightChild
      let fs := if right then rs else ls
      let es := if right then ls else rs
      have hf : 1-A*(p/4) ≤ first.prob x fs := by cases right <;> assumption
      have he : 1-A*(p/4) ≤ last.prob x es := by cases right <;> assumption
      let after := fun found : Option (SourceHull n) => match found with
        | some e => Preparation.pure (some e)
        | none => last
      have ha : 1-A*(p/4) ≤ (after cs).prob x (cs.or es) := by
        cases hcs : cs with
        | none => simpa only [after, Option.or] using he
        | some e =>
          simp only [after, Option.or, Preparation.pure_prob, ite_true]
          exact sub_le_self _ (mul_nonneg hA (by positivity))
      have hcross := bind_correct_of_label X after x cs (cs.or es)
        (mul_nonneg hA (by positivity)) hx ha
      let detect := if right then
        (F q hq).decision J.secondHalf S (hR.2.trans hhi) (hD.restrict hR) W t
        else (F q hq).decision J.firstHalf S (hL.2.trans hhi) (hD.restrict hL) W t
      let ds := if right then eventPredicate q J.secondHalf S x else eventPredicate q J.firstHalf S x
      have hd : 1-p ≤ detect.prob x ds := by
        cases right
        · exact (F q hq).decision_correct _ _ _ _ W t x (Or.inr ((liftVolume_restrict hL x).trans hV))
        · exact (F q hq).decision_correct _ _ _ _ W t x (Or.inr ((liftVolume_restrict hR x).trans hV))
      let next := fun yes : Bool => if yes then first else X.bind after
      have hnext : 1-(E+A*(p/4)) ≤ (next ds).prob x (if ds then fs else cs.or es) := by
        cases ds
        · simpa only [next, Bool.false_eq_true, ite_false, sub_add_eq_sub_sub] using hcross
        · simp only [next, ite_true]; linarith
      have hall := bind_correct_of_label detect next x ds _ (add_nonneg hE (by positivity)) hd hnext
      rw [extremal, dite_eq_right hk, dite_eq_right hn,
        extremalSpec, dite_eq_right hk, dite_eq_right hn]
      change 1-A*p ≤ (detect.bind next).prob x (if ds then fs else cs.or es)
      have hpay : p+(E+A*(p/4)) ≤ A*p := by
        dsimp [E]
        rw [hAe]
        nlinarith [mul_nonneg (Nat.cast_nonneg D (α:=ℝ)) hp,
          mul_nonneg (Nat.cast_nonneg q (α:=ℝ)) hp, mul_nonneg hT hp]
      exact (sub_le_sub_left hpay 1).trans (by simpa only [sub_add_eq_sub_sub] using hall)
termination_by (q, J.length)
decreasing_by
  · exact Prod.Lex.right q (finderHalf_bounds J hD.scale_pos hn).1
  · exact Prod.Lex.right q (finderHalf_bounds J hD.scale_pos hn).2.1
  · exact Prod.Lex.left _ _ r.isLt

end MonoidProduct.FixedHeight.GeneralFinder
