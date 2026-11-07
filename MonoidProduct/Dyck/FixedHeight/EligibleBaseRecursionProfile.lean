import MonoidProduct.Dyck.FixedHeight.EligibleBaseRecursion

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Closing both asymmetric eligible-family profiles from concrete local Gram data -/
namespace MonoidProduct.FixedHeight.CarrierBase
open MonoidProduct.M2
open Matrix QuantumQueryComplexity MonoidProduct.Infix Purification
open scoped Matrix

/-- Public density converts any local preparation bound to the positive-input scale. -/
theorem eligible_positive_scale_bound {n b : ℕ} {J : Window} {S : PublicMask}
    (hD : EligibleDensity b J S) (hk : 0 < carrierSize J S) (x : M2Word n)
    {C W : ℝ} (hC : 0 ≤ C)
    (hW : W ≤ C * Real.sqrt (((carrierSize J S : ℝ) + localVolume x J S) /
      ((localActiveCount x J S : ℝ) + 1))) :
    W ≤ (5 * C) * Real.sqrt ((b : ℝ) * carrierSize J S) /
      Real.sqrt ((localActiveCount x J S : ℝ) + 1) := by
  rw [Real.sqrt_div (by positivity)] at hW
  have h := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (eligible_density_sqrt hD hk x) hC)
    (Real.sqrt_nonneg ((localActiveCount x J S : ℝ) + 1))
  calc
    W ≤ C * Real.sqrt ((carrierSize J S : ℝ) + localVolume x J S) /
        Real.sqrt ((localActiveCount x J S : ℝ) + 1) := by
      convert hW using 1 <;> ring
    _ ≤ _ := by convert h using 1; ring

/-- The exact parent Gram satisfies the negative expected-progress recurrence. -/
theorem eligibleStepGram_negative_large {n b M : ℕ} {J : Window} {S : PublicMask} {C g : ℝ}
    (D : EligibleSeparatorGramData n J S M C g)
    (child : ∀ H : Window, EligibleFamily n H S) (A B : ℝ) (hB : 0 ≤ B) (hAB : B ≤ A)
    (hload : ∀ H, H.Within J → H.length < J.length → (child H).Profile b A B)
    (side : Bool) (x : M2Word n) (hx : eligiblePredicate J S x = false)
    (hs : M ≤ localActiveCount x J S) :
    gramCostOn (eligibleStepGram D child) side x ≤
      C * Real.sqrt (((carrierSize J S : ℝ) + localVolume x J S) /
        ((localActiveCount x J S : ℝ) + 1)) +
      Real.sqrt ((carrierSize J S : ℝ) + localVolume x J S) *
        ((1 - g) * separatorProfile A B (localActiveCount x J S) +
          g * separatorProfile A B (9 * localActiveCount x J S / 10)) := by
  rw [eligibleStepGram, separator_assembly_load]
  apply add_le_add (D.prep_load side x)
  have hord := mul_le_mul_of_nonneg_left
    (separatorProfile_mono A B hB
      (by omega : 9 * localActiveCount x J S / 10 ≤ localActiveCount x J S))
    (Real.sqrt_nonneg ((carrierSize J S : ℝ) + localVolume x J S))
  have h := weighted_progress_bound
    (fun p => D.mass p x x)
    (fun p => D.mass p x x * gramCostOn (eligibleContinuationGram J S child p) side x)
    (EligibleProgress J S x) (D.normalized x) hord
    (fun p => eligibleContinuation_negative_bound D child A B hB hAB hload p side x hx
      (localActiveCount x J S) (fun i j _ hv => by
        have he := (eligibleSplit_geometry hv).2.1
        omega))
    (fun p hp => eligibleContinuation_negative_bound D child A B hB hAB hload p side x hx
      (9 * localActiveCount x J S / 10) (fun i j he _ => by subst p; exact hp))
    (D.progress x hs)
  convert h using 1; ring

/-- The exact parent Gram satisfies the positive expected-progress recurrence. -/
theorem eligibleStepGram_positive_large {n b M : ℕ} {J : Window} {S : PublicMask} {C g : ℝ}
    (D : EligibleSeparatorGramData n J S M C g)
    (child : ∀ H : Window, EligibleFamily n H S) (A B : ℝ) (hB : 0 ≤ B) (hAB : 2 * B ≤ A)
    (hC : 0 ≤ C) (hM : 128 ≤ M) (hD : EligibleDensity b J S) (hk : 0 < carrierSize J S)
    (hload : ∀ H, H.Within J → H.length < J.length → (child H).Profile b A B)
    (side : Bool) (x : M2Word n) (hx : eligiblePredicate J S x = true)
    (hs : M ≤ localActiveCount x J S) :
    gramCostOn (eligibleStepGram D child) side x ≤
      (5 * C) * Real.sqrt ((b : ℝ) * carrierSize J S) /
        Real.sqrt ((localActiveCount x J S : ℝ) + 1) +
      Real.sqrt ((b : ℝ) * carrierSize J S) *
        ((1 - g) * eligiblePositiveProfile A B (localActiveCount x J S) (localResetCount x J S) +
          g * (eligiblePositiveProfile A B (localActiveCount x J S) (localResetCount x J S) -
            B / (200 * Real.sqrt ((localActiveCount x J S : ℝ) + 1)))) := by
  rw [eligibleStepGram, separator_assembly_load]
  apply add_le_add (eligible_positive_scale_bound hD hk x hC (D.prep_load side x))
  have hord := mul_le_mul_of_nonneg_left
    (sub_le_self (eligiblePositiveProfile A B (localActiveCount x J S) (localResetCount x J S))
      (by positivity : 0 ≤ B / (200 * Real.sqrt ((localActiveCount x J S : ℝ) + 1))))
    (Real.sqrt_nonneg ((b : ℝ) * carrierSize J S))
  have h := weighted_progress_bound
    (fun p => D.mass p x x)
    (fun p => D.mass p x x * gramCostOn (eligibleContinuationGram J S child p) side x)
    (EligibleProgress J S x) (D.normalized x) hord
    (fun p => eligibleContinuation_positive_bound D child A B hB hAB hload p side x hx)
    (fun p hp => eligibleContinuation_positive_good D child A B hB hAB hload p side x hx
      (hM.trans hs) hp) (D.progress x hs)
  convert h using 1; ring

/-- Both exact parent Gram sides satisfy the negative volume profile on negative inputs. -/
theorem eligibleStepGram_negative_profile {n b M : ℕ} {J : Window} {S : PublicMask} {C g : ℝ}
    (D : EligibleSeparatorGramData n J S M C g)
    (child : ∀ H : Window, EligibleFamily n H S) (A B : ℝ)
    (hM : 128 ≤ M) (hB : 0 ≤ B) (hC : 0 ≤ C) (hg : 0 ≤ g)
    (hA : B + C ≤ A) (hpay : 100 * C ≤ g * B)
    (hload : ∀ H, H.Within J → H.length < J.length → (child H).Profile b A B)
    (side : Bool) (x : M2Word n) (hx : eligiblePredicate J S x = false) :
    gramCostOn (eligibleStepGram D child) side x ≤
      Real.sqrt ((carrierSize J S : ℝ) + localVolume x J S) *
        separatorProfile A B (localActiveCount x J S) := by
  by_cases hs : localActiveCount x J S < M
  · have h := separatorProfile_base_length A B C
      (gramCostOn (eligibleStepGram D child) side x)
      (carrierSize J S + localVolume x J S) (localActiveCount x J S) hB hC hA
      (by simpa only [Nat.cast_add] using eligibleStepGram_small D child side x hs)
    simpa only [Nat.cast_add] using h
  · have hs' : M ≤ localActiveCount x J S := by omega
    have h := separatorProfile_close_length A B C g
      (gramCostOn (eligibleStepGram D child) side x)
      (carrierSize J S + localVolume x J S) (localActiveCount x J S)
      (9 * localActiveCount x J S / 10) hB hg hpay (hM.trans hs') (separator_contract _)
      (by simpa only [Nat.cast_add] using
        eligibleStepGram_negative_large D child A B hB (by linarith) hload side x hx hs')
    simpa only [Nat.cast_add] using h

/-- Both exact parent Gram sides satisfy the positive inverse-root-reset profile. -/
theorem eligibleStepGram_positive_profile {n b M : ℕ} {J : Window} {S : PublicMask} {C g : ℝ}
    (D : EligibleSeparatorGramData n J S M C g)
    (child : ∀ H : Window, EligibleFamily n H S) (A B : ℝ)
    (hM : 128 ≤ M) (hB : 0 ≤ B) (hC : 0 ≤ C) (hAB : 2 * B ≤ A)
    (hA : B + 5 * C ≤ A) (hpay : 1000 * C ≤ g * B)
    (hD : EligibleDensity b J S) (hk : 0 < carrierSize J S)
    (hload : ∀ H, H.Within J → H.length < J.length → (child H).Profile b A B)
    (side : Bool) (x : M2Word n) (hx : eligiblePredicate J S x = true) :
    gramCostOn (eligibleStepGram D child) side x ≤
      Real.sqrt ((b : ℝ) * carrierSize J S) *
        eligiblePositiveProfile A B (localActiveCount x J S) (localResetCount x J S) := by
  have hrs := (reset_active_public_bounds (extendWord x) J S).1
  by_cases hs : localActiveCount x J S < M
  · have hsmall := eligible_positive_scale_bound hD hk x hC
      (eligibleStepGram_small D child side x hs)
    have hterm := mul_le_mul_of_nonneg_left
      (eligiblePositiveProfile_terminal A B (5 * C) (localActiveCount x J S)
        (localResetCount x J S) hB (by positivity) hA (eligiblePredicate_true.mp hx) hrs)
      (Real.sqrt_nonneg ((b : ℝ) * carrierSize J S))
    exact hsmall.trans (by convert hterm using 1; ring)
  · have hlarge := eligibleStepGram_positive_large D child A B hB hAB hC hM hD hk
      hload side x hx (by omega)
    have hc := mul_le_mul_of_nonneg_left
      (eligiblePositiveProfile_close A B (5 * C) g (localActiveCount x J S)
        (localResetCount x J S) (by nlinarith))
      (Real.sqrt_nonneg ((b : ℝ) * carrierSize J S))
    exact hlarge.trans (by convert hc using 1; ring)

end MonoidProduct.FixedHeight.CarrierBase
