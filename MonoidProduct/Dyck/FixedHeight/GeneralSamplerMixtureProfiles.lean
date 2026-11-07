import MonoidProduct.Dyck.FixedHeight.GeneralSamplerMixtureFunding

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Explicit normalization of physical fourth-root per-W charge profiles -/
namespace MonoidProduct.FixedHeight.GeneralMixture
open MonoidProduct.M2 CarrierBase MonoidProduct.Infix.CappedQueryStopped

/-- Quarter-root public weights exactly cancel fourth-root dyadic allowance growth. -/
theorem root_dyadic_exact (L k j : ℕ) :
    finderRoot L (2^j*k:ℕ) = finderRoot L k/ratio^j := by
  have hr : 0 < ratio^j := pow_pos ratio_mem.1 _
  apply (eq_div_iff hr.ne').mpr
  apply (pow_left_inj₀ (mul_nonneg (finderRoot_nonneg _ _) hr.le)
    (finderRoot_nonneg _ _) (by decide : 4≠0)).mp
  rw [mul_pow, finderRoot_fourth (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    finderRoot_fourth (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  push_cast
  calc
    _ = ((ratio^j)^4*(2:ℝ)^j)*((L:ℝ)*k) := by ring
    _ = _ := by rw [ratio_pow_fourth, one_mul]

/-- A carrier-plus-allowance root costs at most twice its common baseline
root divided by the public weight, also when the public carrier is empty. -/
theorem root_dyadic_le (L k j : ℕ) :
    finderRoot L (k+2^j*k:ℕ) ≤ 2*finderRoot L k/ratio^j := by
  have hp : 1 ≤ 2^j := Nat.one_le_pow _ _ (by decide)
  have hk : k ≤ 2^j*k := by nlinarith
  have htwo : finderRoot L (k+2^j*k:ℕ) ≤ 2*finderRoot L (2^j*k:ℕ) := by
    apply finderRoot_two (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hsum : (k+2^j*k:ℕ) ≤ 2*(2^j*k) := by omega
    have hm := Nat.mul_le_mul_left L hsum
    have hh : L*(k+2^j*k) ≤ 16*(L*(2^j*k)) := by nlinarith
    exact_mod_cast hh
  rw [root_dyadic_exact] at htwo
  convert htwo using 1 <;> ring

/-- Actual per-W physical-root charge profiles imply a complete finite-mixture
bound, with only the explicit number of public volume guesses as overhead. -/
theorem sampler_charge_root_profile {n : ℕ} (q G b k L : ℕ)
    (P : ℕ → Preparation (Fin n) LazyLetter (EligibleLiftOutput n))
    (x : M2Word n) (V : EligibleLiftOutput n → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hprofile : ∀ j : Fin (budgetDepth q G b+1),
      preparationCharge (P (2^j.val*k)) x V ≤ C*finderRoot L (k+2^j.val*k:ℕ)) :
    preparationCharge (sampler q G b k P) x V ≤
      2*(budgetDepth q G b+1:ℕ)*C*finderRoot L k := by
  have hp (j : Fin (budgetDepth q G b+1)) := (hprofile j).trans
    (mul_le_mul_of_nonneg_left (root_dyadic_le L k j.val) hC)
  have hh := sampler_charge_le q G b k P x V
    (show 0 ≤ 2*C*finderRoot L k by positivity [finderRoot_nonneg L k])
    (fun j => by convert hp j using 1 <;> ring)
  nlinarith only [hh]

/-- Explicit logarithmic budget overhead preserves physical square-root scaling. -/
theorem sampler_charge_root_profile_log {n : ℕ} (q G b k L : ℕ)
    (P : ℕ → Preparation (Fin n) LazyLetter (EligibleLiftOutput n))
    (x : M2Word n) (V : EligibleLiftOutput n → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hG : 0 < G) (hb : 0 < b)
    (hprofile : ∀ j : Fin (budgetDepth q G b+1),
      preparationCharge (P (2^j.val*k)) x V ≤ C*finderRoot L (k+2^j.val*k:ℕ)) :
    preparationCharge (sampler q G b k P) x V ≤
      2*(Nat.log 2 (volumeFactor q*G)+3:ℕ)*(Nat.log 2 b+1:ℕ)*C*finderRoot L k := by
  have hh := sampler_charge_root_profile q G b k L P x V hC hprofile
  have hlog : ((budgetDepth q G b+1:ℕ):ℝ) ≤
      (Nat.log 2 (volumeFactor q*G)+3:ℕ)*(Nat.log 2 b+1:ℕ) := by
    exact_mod_cast budgetDepth_log hG hb
  have hm := mul_le_mul_of_nonneg_right hlog
    (show 0 ≤ 2*C*finderRoot L k by positivity [finderRoot_nonneg L k])
  nlinarith only [hh, hm]

end MonoidProduct.FixedHeight.GeneralMixture
