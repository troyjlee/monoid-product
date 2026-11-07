import MonoidProduct.Dyck.FixedHeight.GeneralSamplerEmptyChargeScalar

set_option linter.style.header false

/-! # Actual sampler EMPTY charges retain the original exact witness -/
namespace MonoidProduct.FixedHeight.GeneralFinish
open MonoidProduct.M2 CarrierBase CarrierThinning GeneralSamplerStage GeneralIsolation
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
variable {q G D n : ℕ}

/-- A positive original source's witness, even when a different dense carrier
runs the sampler, pays its actual probability-weighted EMPTY verification
charge. The inverse original-scale saving is retained explicitly. -/
theorem sampler_original_empty_charge
    (A : DetectorFamily q (4 * G) (D + 2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4 * G) (D + 2))
    (p : Parameters G D n) (hJ : p.J.lo ≤ p.J.hi)
    {J₀ : Window} {S₀ : PublicMask} (E : EligibleLiftFamily n q J₀ S₀)
    (cap b k W s t d : ℕ) (hb : 0 < b) (hs : 0 < s) (ht : 1 ≤ t)
    (H : ℝ) (hH : 0 ≤ H) (he : p.e = samplerAccuracy b) (ha : p.a = 8)
    (x : Word n) (hsource : s ≤ liftCount q p.J p.S x)
    (hload : E.load x ≤ H * (1 + Real.log (b : ℝ)) ^ d *
      Real.sqrt ((b : ℝ) * k) * (s : ℝ) ^ (-heightDelta t)) :
    (sampler A B F p hJ cap).prob x .empty * (2 * E.load x) ≤
      (8 * H / (b : ℝ)) * (b : ℝ) ^ (heightTheta t / 2 + 1 / 4) *
      ((k : ℝ) * (k + W)) ^ (1 / 4 : ℝ) *
      (1 + Real.log (b : ℝ)) ^ (d + 1) *
      (1 + Real.log ((s : ℝ) + 1)) ^ (d + 2) * countEnvelope (samplerNu t) s :=
  original_empty_charge_profile ((sampler A B F p hJ cap).prob_nonneg x .empty)
    hH hb hs ht (sampler_false_empty_probability A B F p hJ cap b s hb hs he ha x hsource) hload

/-- The actual original exact witness supplies the positive load premise
itself. No new verifier is substituted for the original one in a dense branch. -/
theorem sampler_original_witness_empty_charge
    (A : DetectorFamily q (4 * G) (D + 2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4 * G) (D + 2))
    (p : Parameters G D n) (hJ : p.J.lo ≤ p.J.hi)
    {G₀ D₀ : ℕ} (E : GeneralEligibleWitness q G₀ D₀)
    (b : ℕ) (J₀ : Window) (S₀ : PublicMask) (hhi : J₀.hi ≤ n)
    (hcarrier : GeneralCarrier G₀ D₀ b J₀ S₀) (cap W t d : ℕ) (ht : 1 ≤ t)
    (H : ℝ) (hH : 0 ≤ H) (he : p.e = samplerAccuracy b) (ha : p.a = 8)
    (hpositive : E.positive b = H * (1 + Real.log (b : ℝ)) ^ d)
    (hδ : E.exponent = heightDelta t) (x : Word n)
    (hs : 0 < liftCount q J₀ S₀ x)
    (hsource : liftCount q J₀ S₀ x ≤ liftCount q p.J p.S x) :
    (sampler A B F p hJ cap).prob x .empty * (2 * (E.witness n b J₀ S₀ hhi hcarrier).load x) ≤
      (8 * H / (b : ℝ)) * (b : ℝ) ^ (heightTheta t / 2 + 1 / 4) *
      ((carrierSize J₀ S₀ : ℝ) * (carrierSize J₀ S₀ + W)) ^ (1 / 4 : ℝ) *
      (1 + Real.log (b : ℝ)) ^ (d + 1) *
      (1 + Real.log ((liftCount q J₀ S₀ x : ℝ) + 1)) ^ (d + 2) *
      countEnvelope (samplerNu t) (liftCount q J₀ S₀ x) := by
  apply sampler_original_empty_charge A B F p hJ (E.witness n b J₀ S₀ hhi hcarrier)
    cap b (carrierSize J₀ S₀) W (liftCount q J₀ S₀ x) t d hcarrier.scale_pos hs ht
    H hH he ha x hsource
  have hh := E.positive_load n b J₀ S₀ hhi hcarrier x (eventPredicate_true.mpr hs)
  simpa only [hpositive, hδ, multiplicityEnvelope] using hh

/-- The configured dense outer weight cannot spoil the rare-EMPTY charge
bound, while retaining precisely the same original witness and verifier. -/
theorem sampler_original_empty_charge_weighted
    (A : DetectorFamily q (4 * G) (D + 2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4 * G) (D + 2))
    (p : Parameters G D n) (hJ : p.J.lo ≤ p.J.hi)
    {J₀ : Window} {S₀ : PublicMask} (E : EligibleLiftFamily n q J₀ S₀)
    (cap b k W s t d : ℕ) (hb : 0 < b) (hs : 0 < s) (ht : 1 ≤ t)
    (H : ℝ) (hH : 0 ≤ H) (he : p.e = samplerAccuracy b) (ha : p.a = 8)
    (x : Word n) (hsource : s ≤ liftCount q p.J p.S x)
    (hload : E.load x ≤ H * (1 + Real.log (b : ℝ)) ^ d *
      Real.sqrt ((b : ℝ) * k) * (s : ℝ) ^ (-heightDelta t)) :
    (b : ℝ) ^ (-samplerAlpha t) * (sampler A B F p hJ cap).prob x .empty *
      (2 * E.load x) ≤
      (8 * H / (b : ℝ)) * (b : ℝ) ^ (heightTheta t / 2 + 1 / 4) *
      ((k : ℝ) * (k + W)) ^ (1 / 4 : ℝ) *
      (1 + Real.log (b : ℝ)) ^ (d + 1) *
      (1 + Real.log ((s : ℝ) + 1)) ^ (d + 2) * countEnvelope (samplerNu t) s := by
  have hw : (b : ℝ) ^ (-samplerAlpha t) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hb)
      (by linarith [samplerAlpha_pos t])
  have hp := (sampler A B F p hJ cap).prob_nonneg x .empty
  have hp' := mul_le_mul_of_nonneg_right hw hp
  simp only [one_mul] at hp'
  apply original_empty_charge_profile (mul_nonneg (by positivity) hp) hH hb hs ht _ hload
  exact hp'.trans (sampler_false_empty_probability A B F p hJ cap b s hb hs he ha x hsource)

end MonoidProduct.FixedHeight.GeneralFinish
