import MonoidProduct.Dyck.FixedHeight.GeneralSamplerDense
import MonoidProduct.Dyck.FixedHeight.GeneralSamplerMixtureFunding

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Simultaneous raw funding of the actual sparse/dense preparation -/
namespace MonoidProduct.FixedHeight.GeneralDense
open MonoidProduct.M2 CarrierBase MonoidProduct.Infix.CappedQueryStopped

/-- An explicit all-input dense charge profile is weighted at the original
carrier scale. The original final verifier V is used without replacement. -/
theorem sampler_weighted_charge {n q G b k : ℕ} (J : Window) (S : PublicMask)
    (P : PublicMask → ℕ → Preparation (Fin n) LazyLetter (EligibleLiftOutput n))
    (x : M2Word n) (V : EligibleLiftOutput n → ℝ) {c α C H : ℝ}
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hH : 0 ≤ H) (hb : 0 < b)
    (hL : J.length ≤ G*b*k)
    (hprofile : preparationCharge (sampler q J S P) x V ≤ C*Real.sqrt J.length*H) :
    probability c α b*preparationCharge (sampler q J S P) x V ≤
      (c*Real.sqrt G*C)*(b:ℝ)^(1/2-α)*Real.sqrt k*H := by
  have hp : 0 ≤ probability c α b := by unfold probability; positivity
  have hh := mul_le_mul_of_nonneg_left hprofile hp
  have hw := mul_le_mul_of_nonneg_right (weighted_sqrt_length (α:=α) hc hb hL)
    (show 0 ≤ C*H by positivity)
  nlinarith only [hh, hw]

/-- One actual preparation simultaneously funds negative and positive loads.
Every branch profile is explicit, and both conclusions use the same raw good
mass g exactly once. No final dual or successful-history condition is assumed. -/
theorem augmented_funding {n : ℕ} (q G b k U : ℕ)
    (P : ℕ → Preparation (Fin n) LazyLetter (EligibleLiftOutput n))
    (dense : Preparation (Fin n) LazyLetter (EligibleLiftOutput n))
    (x : M2Word n) (E : EligibleLiftOutput n → Prop) (V : EligibleLiftOutput n → ℝ)
    {c α β H cs cd CN DN CP DP : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1/2) (hα : 0 ≤ α) (hb : 1 ≤ (b:ℝ))
    (hH : 0 ≤ H) (hcs : 0 < cs) (hcd : 0 < cd)
    (hCN : 0 ≤ CN) (hDN : 0 ≤ DN) (hCP : 0 ≤ CP) (hDP : 0 ≤ DP)
    (hk : 0 < k) (hU : U ≤ 2^GeneralMixture.budgetDepth q G b*k)
    (hgood : ∀ j : Fin (GeneralMixture.budgetDepth q G b+1), U ≤ 2^j.val*k →
      cs ≤ prepEventMass (P (2^j.val*k)) x E)
    (hdgood : cd ≤ prepEventMass dense x E)
    (hneg : ∀ j : Fin (GeneralMixture.budgetDepth q G b+1),
      preparationCharge (P (2^j.val*k)) x V ≤
        CN*finderRoot k (k+U:ℕ)/GeneralMixture.ratio^j.val)
    (hdneg : probability c α b*preparationCharge dense x V ≤ DN*finderRoot k (k+U:ℕ))
    (hpos : ∀ j : Fin (GeneralMixture.budgetDepth q G b+1),
      preparationCharge (P (2^j.val*k)) x V ≤
        (CP*(b:ℝ)^β*Real.sqrt k*H)/GeneralMixture.ratio^j.val)
    (hdpos : probability c α b*preparationCharge dense x V ≤ DP*(b:ℝ)^β*Real.sqrt k*H) :
    let A := augmented c α b hc hc1 hα hb (GeneralMixture.sampler q G b k P) dense
    let g := prepEventMass A x E
    preparationCharge A x V ≤ g*
      ((((GeneralMixture.budgetDepth q G b+1:ℕ)*CN+DN)/(cs*(1-GeneralMixture.ratio)/4))*
        Real.sqrt (k+U:ℕ)) ∧
    preparationCharge A x V ≤ g*
      ((((GeneralMixture.budgetDepth q G b+1:ℕ)*CP+DP)/(c*cd))*
        (b:ℝ)^(α+β)*Real.sqrt k*H) := by
  let sparse := GeneralMixture.sampler q G b k P
  let A := augmented c α b hc hc1 hα hb sparse dense
  let N : ℝ := (GeneralMixture.budgetDepth q G b+1:ℕ)
  have hs := GeneralMixture.sampler_good q G b k U P x E hk hU hcs.le hgood
  have hboth := augmented_good hc hc1 hα hb sparse dense x E hs hdgood
  have hnegative : preparationCharge A x V ≤ (N*CN+DN)*finderRoot k (k+U:ℕ) := by
    have hraw := GeneralMixture.sampler_charge_le q G b k P x V
      (show 0 ≤ CN*finderRoot k (k+U:ℕ) by positivity [finderRoot_nonneg k (k+U:ℕ)]) hneg
    have hh := augmented_charge_le hc hc1 hα hb sparse dense x V
      (show 0 ≤ N*(CN*finderRoot k (k+U:ℕ)) by dsimp [N]; positivity [finderRoot_nonneg k (k+U:ℕ)])
      hraw hdneg
    change preparationCharge A x V ≤ _ at hh
    nlinarith only [hh]
  have hpositive : preparationCharge A x V ≤ (N*CP+DP)*(b:ℝ)^β*Real.sqrt k*H := by
    have hraw := GeneralMixture.sampler_charge_le q G b k P x V
      (show 0 ≤ CP*(b:ℝ)^β*Real.sqrt k*H by positivity) hpos
    have hh := augmented_charge_le hc hc1 hα hb sparse dense x V
      (show 0 ≤ N*(CP*(b:ℝ)^β*Real.sqrt k*H) by dsimp [N]; positivity) hraw hdpos
    change preparationCharge A x V ≤ _ at hh
    nlinarith only [hh]
  constructor
  · have hc' : 0 < cs*(1-GeneralMixture.ratio)/4 := by
      have := GeneralMixture.ratio_mem.2
      positivity
    have hg : (cs*(1-GeneralMixture.ratio)/4)*finderRoot k 1/finderRoot (k+U:ℕ) 1 ≤
        prepEventMass A x E := by
      have hh := hboth.1
      change _ ≤ prepEventMass A x E at hh
      convert hh using 1 <;> ring
    have hh := GeneralMixture.quarter_good_funds
      (D:=preparationCharge A x V) (g:=prepEventMass A x E)
      (C:=N*CN+DN) (c:=cs*(1-GeneralMixture.ratio)/4)
      (k:=(k:ℝ)) (U:=(U:ℝ)) (by dsimp [N]; positivity) hc'
      (by exact_mod_cast hk) (Nat.cast_nonneg U)
      (by simpa only [Nat.cast_add] using hnegative)
      (by simpa only [Nat.cast_add] using hg)
    simpa only [N, A, sparse, Nat.cast_add] using hh
  · have hg : (c*cd)*(b:ℝ)^(-α) ≤ prepEventMass A x E := hboth.2
    have hh := dense_good_funds (C:=N*CP+DP)
      (by dsimp [N]; positivity) hH (mul_pos hc hcd)
      (by linarith : (0:ℝ) < b) (Nat.cast_nonneg k) hpositive hg
    simpa only [N, A, sparse, Nat.cast_add] using hh

/-- Exact original EMPTY charge is retained also after dense augmentation. -/
theorem augmented_zero_empty {n q M : ℕ} {c α b : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1/2) (hα : 0 ≤ α) (hb : 1 ≤ b)
    (sparse dense : Preparation (Fin n) LazyLetter (EligibleLiftOutput n))
    (J : Window) (S : PublicMask) (x : M2Word n) (V : EligibleLiftOutput n → ℝ)
    (emptyLoad : ℝ) (hs : liftCount q J S x = 0) :
    let A := augmented c α b hc hc1 hα hb sparse dense
    preparationCharge A x (GeneralMixture.addEmpty V emptyLoad) =
      preparationCharge A x V+
      prepEventMass A x (fun o => o.Valid q J S x ∧ EligibleLiftProgress q M J S x o)*emptyLoad := by
  dsimp only
  rw [GeneralMixture.charge_addEmpty,
    EligibleOneIsolation.prepEventMass_good_source_zero J S _ x hs]

end MonoidProduct.FixedHeight.GeneralDense
