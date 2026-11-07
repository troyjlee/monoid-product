import MonoidProduct.Dyck.FixedHeight.EligibleLiftChildren

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Both asymmetric profiles of one concrete eligible-lift continuation -/
namespace MonoidProduct.FixedHeight
open CarrierBase MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix
open scoped Matrix

/-- Actual target proportions are nonnegative and sum to one by exact conservation. -/
theorem liftWeights_sum {n q : ℕ} {ι : Type} [Fintype ι]
    (J : Window) (S : PublicMask) (H : ι → Window) (T : ι → PublicMask) (x : M2Word n)
    (hx : eventPredicate q J S x = true)
    (hc : ∑ a, liftCount q (H a) (T a) x = liftCount q J S x) :
    (∀ a, 0 ≤ (liftCount q (H a) (T a) x : ℝ) / liftCount q J S x) ∧
      (∑ a, (liftCount q (H a) (T a) x : ℝ) / liftCount q J S x) = 1 := by
  refine ⟨fun a => by positivity, ?_⟩
  rw [← Finset.sum_div]
  have he : (∑ a, (liftCount q (H a) (T a) x : ℝ)) = liftCount q J S x := by
    exact_mod_cast hc
  rw [he]
  apply div_self
  exact_mod_cast (eventPredicate_true.mp hx).ne'

/-- Negative child profiles contract at any common improved source envelope. -/
theorem liftChildFamily_negative_profile {n q b : ℕ} {ι : Type} [Fintype ι]
    (J : Window) (S : PublicMask) (H : ι → Window) (T : ι → PublicMask)
    (F : ∀ a, EligibleLiftFamily n (q + 1) (H a) (T a)) (x : M2Word n)
    (hx : eventPredicate (q + 1) J S x = false) (hk : 0 < carrierSize J S)
    (hc : ∑ a, liftCount (q + 1) (H a) (T a) x = liftCount (q + 1) J S x)
    (hlen : ∑ a, carrierSize (H a) (T a) ≤ carrierSize J S)
    (hvol : ∑ a, liftVolume (q + 1) (H a) (T a) x ≤ liftVolume (q + 1) J S x)
    (N P ε A B c : ℝ) (hN : 0 ≤ N) (hB : 0 ≤ B)
    (hK : 0 ≤ countProfile ε A B (liftCount q J S x) -
      B * (c - 1) * countEnvelope ε (liftCount q J S x))
    (hcounts : ∀ a, c * countEnvelope ε (liftCount q J S x) ≤
      countEnvelope ε (liftCount q (H a) (T a) x))
    (hF : ∀ a, (F a).Profile b N P ε A B) :
    (liftChildFamily J S H T F).load x ≤
      N * Real.sqrt ((carrierSize J S : ℝ)+liftVolume (q + 1) J S x) *
        (countProfile ε A B (liftCount q J S x) -
      B * (c - 1) * countEnvelope ε (liftCount q J S x)) := by
  have hy (a : ι) : eventPredicate (q + 1) (H a) (T a) x = false := by
    apply eventPredicate_false.mpr
    have ha := Finset.single_le_sum (f := fun a => liftCount (q + 1) (H a) (T a) x)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have hz : liftCount (q + 1) J S x = 0 := eventPredicate_false.mp hx
    change liftCount (q + 1) (H a) (T a) x = 0
    omega
  have hb (a : ι) : countProfile ε A B (liftCount q (H a) (T a) x) ≤
      countProfile ε A B (liftCount q J S x) -
        B * (c - 1) * countEnvelope ε (liftCount q J S x) := by
    have h := mul_le_mul_of_nonneg_left (hcounts a) hB
    unfold countProfile
    nlinarith
  have h := liftChildFamily_negative_bound J S H T F x hx hk hlen hvol
    (mul_nonneg hN hK) (fun a => (hF a).1 x (hy a) |>.trans (by
      have hh := mul_le_mul_of_nonneg_left (hb a)
        (mul_nonneg hN (Real.sqrt_nonneg
          ((carrierSize (H a) (T a) : ℝ) + liftVolume (q + 1) (H a) (T a) x)))
      convert hh using 1; ring))
  convert h using 1; ring

/-- Positive child loads have the exact arbitrary-power multiplicity expression. -/
theorem liftChildFamily_positive_profile {n q b : ℕ} {ι : Type} [Fintype ι]
    (J : Window) (S : PublicMask) (H : ι → Window) (T : ι → PublicMask)
    (F : ∀ a, EligibleLiftFamily n (q + 1) (H a) (T a)) (x : M2Word n)
    (hx : eventPredicate (q + 1) J S x = true)
    (hc : ∑ a, liftCount (q + 1) (H a) (T a) x = liftCount (q + 1) J S x)
    (N P ε A B c : ℝ) (hP : 0 ≤ P) (hε : 0 < ε) (hε1 : ε < 1)
    (hB : 0 ≤ B) (hc1 : 1 ≤ c) (hA : c * B ≤ A * (1 - ε))
    (hcounts : ∀ a, c * countEnvelope ε (liftCount q J S x) ≤
      countEnvelope ε (liftCount q (H a) (T a) x))
    (hF : ∀ a, (F a).Profile b N P ε A B) :
    (liftChildFamily J S H T F).load x ≤
      P * Real.sqrt ((b: ℝ) * carrierSize J S) *
        (multiplicityProfile ε A B (liftCount q J S x) (liftCount (q + 1) J S x) -
          B * (c - 1) * countEnvelope ε (liftCount q J S x)) := by
  have hw := liftWeights_sum J S H T x hx hc
  have hr := eventPredicate_true.mp hx
  have hrs := eventCount_succ_le (extendWord x) J S.starts q
  have hscalar := multiplicityContinuation_saving hε hε1 hB hc1 hA hr hrs
    (fun a => (liftCount (q + 1) (H a) (T a) x : ℝ) / liftCount (q + 1) J S x)
    hw.1 hw.2 (fun a => liftCount q (H a) (T a) x) hcounts
  have hid := multiplicityProfile_weighted_sum hε hε1 A B hr
    (fun a => liftCount q (H a) (T a) x) (fun a => liftCount (q + 1) (H a) (T a) x)
  have hvec := liftChildFamily_positive_bound J S H T F x hx b
    (fun a => P * multiplicityProfile ε A B (liftCount q (H a) (T a) x)
      (liftCount (q + 1) (H a) (T a) x)) (fun a ha => by
        simpa only [mul_left_comm, mul_assoc] using (hF a).2 x ha)
  have hs := mul_le_mul_of_nonneg_left (hid.trans_le hscalar)
    (mul_nonneg hP (Real.sqrt_nonneg ((b: ℝ) * carrierSize J S)))
  calc
    _ ≤ _ := hvec
    _ ≤ _ := by
      simpa only [Finset.mul_sum, mul_left_comm, mul_assoc] using hs

end MonoidProduct.FixedHeight
