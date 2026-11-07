import MonoidProduct.Dyck.FixedHeight.EligibleLiftRecursionConstruction
import MonoidProduct.Dyck.M2.EligiblePromiseDetectorBalance

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact arbitrary-height eligible-event promise detectors

The positive promise is only a target-multiplicity threshold. Volume is bounded
only on negative inputs. Balancing uses one fixed public scale for this promise.
-/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2 QuantumQueryComplexity

/-- Positive inputs have at least R eligible events without any volume restriction.
Only zero-event negatives are required to have lower-event volume at most W. -/
def EligibleLiftDetectorPromise {n : ℕ} (q : ℕ) (J : Window) (S : PublicMask)
    (R W : ℕ) (x : M2Word n) : Prop :=
  R ≤ liftCount q J S x ∨ liftCount q J S x = 0 ∧ liftVolume q J S x ≤ W

/-- Finite promise domain retaining exactly the original physical oracle. -/
abbrev EligibleLiftDetectorInput (n q : ℕ) (J : Window) (S : PublicMask) (R W : ℕ) :=
  {x : M2Word n // EligibleLiftDetectorPromise q J S R W x}

noncomputable instance eligibleLiftDetectorInputFintype (n q : ℕ) (J : Window)
    (S : PublicMask) (R W : ℕ) : Fintype (EligibleLiftDetectorInput n q J S R W) := by
  classical
  exact inferInstanceAs (Fintype {x : M2Word n // EligibleLiftDetectorPromise q J S R W x})

/-- Exact geometric-mean cap for the two public asymmetric promise loads. -/
noncomputable def liftDetectorDualCap (N P ε : ℝ) (b k R W : ℕ) : ℝ :=
  Real.sqrt ((P * Real.sqrt ((b : ℝ) * k) * multiplicityEnvelope ε R) *
    (N * Real.sqrt ((k : ℝ) + W)))

/-- Restrict and globally balance the same physical family on the explicit promise.
The multiplicity exponent and both public scale prefactors remain arbitrary. -/
theorem liftDetector_hasDualOn {n q b R W : ℕ} {J : Window} {S : PublicMask}
    (F : EligibleLiftFamily n q J S) (hF : F.Feasible) (N P ε : ℝ)
    (hN : 0 < N) (hP : 0 < P) (hε : 0 ≤ ε)
    (hb : 0 < b) (hk : 0 < carrierSize J S) (hR : 0 < R)
    (hneg : ∀ x, eventPredicate q J S x = false →
      F.load x ≤ N * Real.sqrt ((carrierSize J S : ℝ) + liftVolume q J S x))
    (hpos : ∀ x, eventPredicate q J S x = true →
      F.load x ≤ P * Real.sqrt ((b : ℝ) * carrierSize J S) *
        multiplicityEnvelope ε (liftCount q J S x)) :
    HasDualOn (fun x : EligibleLiftDetectorInput n q J S R W => x.val)
      (fun x => eventPredicate q J S x.val)
      (liftDetectorDualCap N P ε b (carrierSize J S) R W) := by
  classical
  apply hasDualOn_of_oriented_pos
    (u := fun x i a => F.vec x.val i a) (v := fun x i a => F.vec x.val i a)
  · intro x y hx hy
    exact hF x.val y.val hx hy
  · exact mul_pos (mul_pos hP (Real.sqrt_pos.mpr (by positivity)))
      (multiplicityEnvelope_pos ε hR)
  · positivity
  · intro x hx
    change F.load x.val ≤ _
    have hxR : R ≤ liftCount q J S x.val := by
      rcases x.property with h | h
      · exact h
      · have hh : 0 < liftCount q J S x.val := eventPredicate_true.mp hx
        omega
    apply (hpos x.val hx).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hR)
      (by exact_mod_cast hxR) (by linarith : -ε ≤ 0)
  · intro x hx
    change F.load x.val ≤ _
    have hxW : liftVolume q J S x.val ≤ W := by
      rcases x.property with h | h
      · have hh : liftCount q J S x.val = 0 := eventPredicate_false.mp hx
        omega
      · exact h.2
    apply (hneg x.val hx).trans
    apply mul_le_mul_of_nonneg_left _ hN.le
    apply Real.sqrt_le_sqrt
    have hc : (liftVolume q J S x.val : ℝ) ≤ W := by exact_mod_cast hxW
    linarith

/-- Raising the multiplicity threshold never raises the promised dual cap. -/
theorem liftDetectorDualCap_antitone {N P ε : ℝ} (hN : 0 ≤ N) (hP : 0 ≤ P)
    (hε : 0 ≤ ε) (b k W : ℕ) {R T : ℕ} (hR : 0 < R) (hRT : R ≤ T) :
    liftDetectorDualCap N P ε b k T W ≤ liftDetectorDualCap N P ε b k R W := by
  unfold liftDetectorDualCap
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hR)
    (by exact_mod_cast hRT) (by linarith : -ε ≤ 0)

/-- Public detector scale before the threshold's multiplicity saving. -/
noncomputable def liftDetectorScale (N P : ℝ) (b k W : ℕ) : ℝ :=
  Real.sqrt ((P * Real.sqrt ((b : ℝ) * k)) * (N * Real.sqrt ((k : ℝ) + W)))

/-- Promise balancing halves the multiplicity decay exponent exactly. -/
theorem liftDetectorDualCap_eq_scale {N P : ℝ} (hN : 0 ≤ N) (hP : 0 ≤ P)
    (ε : ℝ) (b k R W : ℕ) :
    liftDetectorDualCap N P ε b k R W =
      liftDetectorScale N P b k W * multiplicityEnvelope (ε / 2) R := by
  unfold liftDetectorDualCap liftDetectorScale multiplicityEnvelope
  rw [show (P * Real.sqrt ((b : ℝ) * k) * (R : ℝ) ^ (-ε)) *
      (N * Real.sqrt ((k : ℝ) + W)) =
      (P * Real.sqrt ((b : ℝ) * k) * (N * Real.sqrt ((k : ℝ) + W))) *
        (R : ℝ) ^ (-ε) by ring]
  rw [Real.sqrt_mul (by positivity)]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ R)]
  congr 1
  ring

/-- The geometric dyadic ratio for an arbitrary positive multiplicity exponent. -/
noncomputable def liftThresholdRatio (ε : ℝ) : ℝ := (2 : ℝ) ^ (-ε / 2)

/-- Every positive exponent yields a strictly contracting dyadic schedule. -/
theorem liftThresholdRatio_mem {ε : ℝ} (hε : 0 < ε) :
    0 < liftThresholdRatio ε ∧ liftThresholdRatio ε < 1 := by
  exact ⟨Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)⟩

/-- Threshold powers have the exact geometric cap required by descending searches. -/
theorem liftDetectorDualCap_dyadic {N P : ℝ} (hN : 0 ≤ N) (hP : 0 ≤ P)
    (ε : ℝ) (b k W h : ℕ) :
    liftDetectorDualCap N P ε b k (2 ^ h) W =
      liftDetectorScale N P b k W * liftThresholdRatio ε ^ h := by
  rw [liftDetectorDualCap_eq_scale hN hP]
  congr 1
  unfold multiplicityEnvelope liftThresholdRatio
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_pow_comm (by norm_num)]
  congr 1
  ring

end MonoidProduct.FixedHeight
