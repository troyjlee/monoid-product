import MonoidProduct.Dyck.FixedHeight.GeneralSamplerMixture

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Raw D/g funding from explicit per-allowance profiles

These are assembly theorems for the actual finite preparation. They assume
precise all-input branch charges and adequate-allowance good mass, which must
be discharged by the concrete sampler. Purification pays exactly one g.
-/
namespace MonoidProduct.FixedHeight.GeneralMixture
open MonoidProduct.M2 CarrierBase MonoidProduct.Infix.CappedQueryStopped

/-- Quarter-root good mass funds a quarter-root actual-volume charge with one
reciprocal success factor and the desired square-root negative profile. -/
theorem quarter_good_funds {D C c g k U : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hk : 0 < k) (hU : 0 ≤ U)
    (hD : D ≤ C*finderRoot k (k+U))
    (hg : c*finderRoot k 1/finderRoot (k+U) 1 ≤ g) :
    D ≤ g*((C/c)*Real.sqrt (k+U)) := by
  have hv : 0 < finderRoot (k+U) 1 := by unfold finderRoot; positivity
  have hsplit : finderRoot k (k+U) = finderRoot k 1*finderRoot (k+U) 1 := by
    unfold finderRoot
    simp only [mul_one]
    rw [Real.sqrt_mul hk.le, Real.sqrt_mul (Real.sqrt_nonneg _)]
  have hs : finderRoot (k+U) 1^2 = Real.sqrt (k+U) := by
    unfold finderRoot
    simp only [mul_one, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hgood := (div_le_iff₀ hv).mp hg
  have hm := mul_le_mul_of_nonneg_right hgood
    (show 0 ≤ (C/c)*finderRoot (k+U) 1 by positivity)
  have hleft : (c*finderRoot k 1)*((C/c)*finderRoot (k+U) 1) = C*finderRoot k (k+U) := by
    rw [hsplit]
    field_simp
  have hright : (g*finderRoot (k+U) 1)*((C/c)*finderRoot (k+U) 1) =
      g*((C/c)*Real.sqrt (k+U)) := by
    calc
      _ = g*(C/c)*(finderRoot (k+U) 1)^2 := by ring
      _ = _ := by rw [hs]; ring
  rw [hleft, hright] at hm
  exact hD.trans hm

/-- The real finite volume mixture funds its negative square-root profile from
explicit reciprocal-weight branch profiles and adequate-guess success. -/
theorem sampler_negative_funding {n : ℕ} (q G b k U : ℕ)
    (P : ℕ → Preparation (Fin n) LazyLetter (EligibleLiftOutput n))
    (x : M2Word n) (E : EligibleLiftOutput n → Prop) (V : EligibleLiftOutput n → ℝ)
    (hk : 0 < k) (hU : U ≤ 2^budgetDepth q G b*k)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hcharge : ∀ j : Fin (budgetDepth q G b+1),
      preparationCharge (P (2^j.val*k)) x V ≤ C*finderRoot k (k+U:ℕ)/ratio^j.val)
    (hgood : ∀ j : Fin (budgetDepth q G b+1), U ≤ 2^j.val*k →
      c ≤ prepEventMass (P (2^j.val*k)) x E) :
    preparationCharge (sampler q G b k P) x V ≤
      prepEventMass (sampler q G b k P) x E *
        (((budgetDepth q G b+1:ℕ)*C)/(c*(1-ratio)/2)*Real.sqrt (k+U:ℕ)) := by
  have hd := sampler_charge_le q G b k P x V
    (show 0 ≤ C*finderRoot k (k+U:ℕ) by positivity [finderRoot_nonneg k (k+U:ℕ)]) hcharge
  have hg := sampler_good q G b k U P x E hk hU hc.le hgood
  have hc' : 0 < c*(1-ratio)/2 := by have := ratio_mem.2; positivity
  have hh := quarter_good_funds
    (D:=preparationCharge (sampler q G b k P) x V)
    (g:=prepEventMass (sampler q G b k P) x E)
    (C:=((budgetDepth q G b+1:ℕ):ℝ)*C) (c:=c*(1-ratio)/2)
    (k:=(k:ℝ)) (U:=(U:ℝ)) (by positivity) hc'
    (by exact_mod_cast hk) (Nat.cast_nonneg U)
    (by simpa only [Nat.cast_add, mul_assoc] using hd) (by simpa only [Nat.cast_add] using hg)
  simpa only [Nat.cast_add] using hh

/-- Raw funding is equivalent to a D/g bound, not a D/g² bound. -/
theorem funded_div_le {D g N : ℝ} (hg : 0 < g) (h : D ≤ g*N) : D/g ≤ N :=
  (div_le_iff₀ hg).mpr (by nlinarith only [h])

/-- On zero-source inputs the exact same good mass cancels the original EMPTY
load only once, so it simply adds to the final negative profile. -/
theorem zero_empty_funding {D D₀ g N E : ℝ} (he : D = D₀+g*E)
    (hd : D₀ ≤ g*N) : D ≤ g*(N+E) := by
  rw [he]
  nlinarith only [hd]

end MonoidProduct.FixedHeight.GeneralMixture
