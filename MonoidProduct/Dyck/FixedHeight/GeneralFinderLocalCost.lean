import MonoidProduct.Dyck.FixedHeight.GeneralFinderCrossingCost

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Explicit local fourth-root coefficients for general physical finding -/
namespace MonoidProduct.FixedHeight.GeneralFinder
open MonoidProduct.M2 CarrierBase MonoidProduct.Infix.CappedQueryStopped

/-- Exact threshold-one form of the same-dual native query cap. -/
theorem detectorDualCap_one {q G D : ℕ} (F : GeneralNativeDetector q G D) (b k W : ℕ) :
    liftDetectorDualCap (F.negative b) (F.positive b) F.exponent b k 1 W =
      Real.sqrt (F.positive b*F.negative b) * finderRoot ((b:ℝ)*k) ((k:ℝ)+W) := by
  unfold liftDetectorDualCap multiplicityEnvelope
  simp only [Nat.cast_one, Real.one_rpow, mul_one]
  rw [show F.positive b * Real.sqrt ((b:ℝ)*k) *
      (F.negative b * Real.sqrt ((k:ℝ)+W)) =
    (F.positive b*F.negative b) *
      (Real.sqrt ((b:ℝ)*k)*Real.sqrt ((k:ℝ)+W)) by ring]
  rw [Real.sqrt_mul (mul_nonneg (F.positive_pos b).le (F.negative_pos b).le)]
  rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ (b:ℝ)*k)]
  rfl

/-- The public spacing constant appears explicitly in the native decision coefficient. -/
noncomputable def detectorCoefficient {q G D : ℕ} (F : GeneralNativeDetector q G D)
    (b : ℕ) : ℝ :=
  16384*(1+Real.sqrt (F.positive b*F.negative b)*finderRoot (2*D) 2)

/-- The decision coefficient is nonnegative for every physical scale. -/
theorem detectorCoefficient_nonneg {q G D : ℕ} (F : GeneralNativeDetector q G D) (b : ℕ) :
    0 ≤ detectorCoefficient F b := by
  unfold detectorCoefficient
  positivity [finderRoot_nonneg (2*D) 2]

/-- A native decision on any subwindow pays the parent's fourth-root potential.
This estimate is independent of the event height and uses the one same-dual cap. -/
theorem decision_cost_root {q G D n b : ℕ} (F : GeneralNativeDetector q G D)
    (J H : Window) (S : PublicMask) (hH : H.Within J) (hhi : J.hi ≤ n)
    (hD : GeneralCarrier G D b J S) (W t : ℕ) (hn : b ≤ J.length)
    (hk : 0 < carrierSize J S) (hKW : carrierSize J S ≤ W) (x : Word n) :
    (F.decision H S (hH.2.trans hhi) (hD.restrict hH) W t).cost x ≤
      detectorCoefficient F b*t*finderRoot J.length W := by
  have hkH := carrierSize_restrict (S:=S) hH
  have hbk : (b:ℝ)*carrierSize H S ≤ (2*D:ℝ)*J.length := by
    exact_mod_cast (Nat.mul_le_mul_left b hkH).trans
      (hD.large (show J.Within J from ⟨le_rfl, le_rfl⟩) hn)
  have hr := finderRoot_mono (show 0 ≤ (b:ℝ)*carrierSize H S by positivity)
    (show 0 ≤ (carrierSize H S:ℝ)+W by positivity) hbk
    (show (carrierSize H S:ℝ)+W ≤ 2*W by exact_mod_cast
      (show carrierSize H S + W ≤ 2*W by omega))
  rw [finderRoot_mul (by positivity) (by norm_num) (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hr
  have hc := F.decision_cost H S (hH.2.trans hhi) (hD.restrict hH) W t x
  rw [detectorDualCap_one] at hc
  have hroot : 1 ≤ finderRoot (J.length:ℝ) (W:ℝ) := one_le_finderRoot
    (by exact_mod_cast hk.trans_le (carrierSize_le_length J S))
    (by exact_mod_cast hk.trans_le hKW)
  have hm := mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg (F.positive b*F.negative b))
  have ht : (0:ℝ) ≤ t := Nat.cast_nonneg _
  have hc0 : 0 ≤ Real.sqrt (F.positive b*F.negative b)*finderRoot (2*D) 2 := by
    positivity [finderRoot_nonneg (2*D) 2]
  unfold detectorCoefficient
  nlinarith

/-- Height recurrence for the actual finder. Every inherited lower-finder
coefficient occurs linearly, with no extra logarithmic power at this layer. -/
noncomputable def workCoefficient {Q G D : ℕ}
    (B : ∀ q, q ≤ Q → NativeBlockFamily q)
    (F : ∀ q, q ≤ Q → GeneralNativeDetector q G D) (b q : ℕ) (hq : q ≤ Q) : ℝ :=
  32*((2*D+q)*generalEventSearchConstant (B q hq) +
    (∑ r : Fin q, workCoefficient B F b r.val (r.isLt.le.trans hq)) +
    detectorCoefficient (F q hq) b)
termination_by q
decreasing_by exact r.isLt

/-- Every term of the height recurrence is nonnegative. -/
theorem workCoefficient_nonneg {Q G D : ℕ}
    (B : ∀ q, q ≤ Q → NativeBlockFamily q)
    (F : ∀ q, q ≤ Q → GeneralNativeDetector q G D) (b q : ℕ) (hq : q ≤ Q) :
    0 ≤ workCoefficient B F b q hq := by
  rw [workCoefficient]
  have hs : 0 ≤ ∑ r : Fin q, workCoefficient B F b r.val (r.isLt.le.trans hq) :=
    Finset.sum_nonneg (fun r _ => workCoefficient_nonneg B F b r.val (r.isLt.le.trans hq))
  positivity [generalEventSearchConstant_pos (B q hq), detectorCoefficient_nonneg (F q hq) b]
termination_by q
decreasing_by exact r.isLt

end MonoidProduct.FixedHeight.GeneralFinder
