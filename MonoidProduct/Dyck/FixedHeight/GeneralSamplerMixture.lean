import MonoidProduct.Dyck.FixedHeight.GeneralSamplerMixtureBudget
import MonoidProduct.Dyck.FixedHeight.EligibleOneSamplerChargeZero

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual generic finite volume mixture, retaining the original verifier

The per-allowance preparation is explicit input to this assembly theorem. Its
promised success and all-input charge profiles remain visible until supplied
by the actual finished sampler; they are not postulated existence principles.
-/
namespace MonoidProduct.FixedHeight.GeneralMixture
open MonoidProduct.M2 CarrierBase MonoidProduct.Infix.CappedQueryStopped

/-- An actual finite mixture of public W_j=2^j*k allowances. All branches retain
the original physical oracle and the same final output alphabet. -/
noncomputable def sampler {n : ℕ} (q G b k : ℕ)
    (P : ℕ → Preparation (Fin n) LazyLetter (EligibleLiftOutput n)) :
    Preparation (Fin n) LazyLetter (EligibleLiftOutput n) :=
  volumeMixture ratio ratio_mem.1.le (budgetDepth q G b)
    (fun j => P (2^j.val*k))

/-- Exact query work averages all branches, including inadequate allowances. -/
theorem sampler_cost {n : ℕ} (q G b k : ℕ)
    (P : ℕ → Preparation (Fin n) LazyLetter (EligibleLiftOutput n)) (x : M2Word n) :
    (sampler q G b k P).cost x = ∑ j : Fin (budgetDepth q G b+1),
      budgetWeight ratio (budgetDepth q G b) j*(P (2^j.val*k)).cost x :=
  volumeMixture_cost _ _ _ _ _

/-- One original final verifier is used by every allowance, including EMPTY. -/
theorem sampler_charge {n : ℕ} (q G b k : ℕ)
    (P : ℕ → Preparation (Fin n) LazyLetter (EligibleLiftOutput n))
    (x : M2Word n) (V : EligibleLiftOutput n → ℝ) :
    preparationCharge (sampler q G b k P) x V = ∑ j : Fin (budgetDepth q G b+1),
      budgetWeight ratio (budgetDepth q G b) j*preparationCharge (P (2^j.val*k)) x V :=
  mixture_charge _ _ _ _ _ _

/-- Every off-promise branch remains charged before averaging. -/
theorem sampler_charge_le {n : ℕ} (q G b k : ℕ)
    (P : ℕ → Preparation (Fin n) LazyLetter (EligibleLiftOutput n))
    (x : M2Word n) (V : EligibleLiftOutput n → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ j : Fin (budgetDepth q G b+1),
      preparationCharge (P (2^j.val*k)) x V ≤ C/ratio^j.val) :
    preparationCharge (sampler q G b k P) x V ≤ (budgetDepth q G b+1:ℕ)*C :=
  volumeMixture_charge_le ratio_mem.1 hC _ _ _ _ hc

/-- Adequacy is used only in this proof, never as input-dependent mixture advice. -/
theorem sampler_good {n : ℕ} (q G b k U : ℕ)
    (P : ℕ → Preparation (Fin n) LazyLetter (EligibleLiftOutput n))
    (x : M2Word n) (E : EligibleLiftOutput n → Prop) (hk : 0 < k)
    (hU : U ≤ 2^budgetDepth q G b*k) {c : ℝ} (hc : 0 ≤ c)
    (hgood : ∀ j : Fin (budgetDepth q G b+1), U ≤ 2^j.val*k →
      c ≤ prepEventMass (P (2^j.val*k)) x E) :
    (c*(1-ratio)/2)*finderRoot k 1/finderRoot (k+U:ℕ) 1 ≤
      prepEventMass (sampler q G b k P) x E := by
  obtain ⟨j, ha, hm⟩ := exists_adequate_volume_budget hk hU
  have hw := adequate_weight hk j hm
  have hh := mul_le_mul hw (hgood j ha) hc (budgetWeight_nonneg ratio_mem.1.le _ j)
  have hp := mixture_event_ge (budgetWeight ratio (budgetDepth q G b))
    (budgetWeight_nonneg ratio_mem.1.le _) (budgetWeight_sum ratio_mem.1.le _)
    (fun i => P (2^i.val*k)) x E j
  apply le_trans _ hp
  convert hh using 1 <;> ring

/-- The exact height/density allowance supplies good mass on every physical input. -/
theorem sampler_good_physical {q G D b n : ℕ} (J : Window) (S : PublicMask)
    (hD : GeneralCarrier G D b J S) (hk : 0 < carrierSize J S)
    (P : ℕ → Preparation (Fin n) LazyLetter (EligibleLiftOutput n))
    (x : M2Word n) (E : EligibleLiftOutput n → Prop) {c : ℝ} (hc : 0 ≤ c)
    (hgood : ∀ j : Fin (budgetDepth q G b+1),
      lowerEventVolume (extendWord x) J S.starts (q+1) ≤ 2^j.val*carrierSize J S →
      c ≤ prepEventMass (P (2^j.val*carrierSize J S)) x E) :
    (c*(1-ratio)/2)*finderRoot (carrierSize J S) 1/
      finderRoot (carrierSize J S+lowerEventVolume (extendWord x) J S.starts (q+1):ℕ) 1 ≤
      prepEventMass (sampler q G b (carrierSize J S) P) x E :=
  sampler_good q G b _ _ P x E hk (budgetDepth_covers hD hk _) hc hgood

/-- Add only the original host's EMPTY verification load to a common base charge. -/
noncomputable def addEmpty {n : ℕ} (V : EligibleLiftOutput n → ℝ) (emptyLoad : ℝ)
    (o : EligibleLiftOutput n) : ℝ := V o + if o = .empty then emptyLoad else 0

/-- Exact EMPTY weighting uses its actual measured probability, not an error bound. -/
theorem charge_addEmpty {n : ℕ}
    (P : Preparation (Fin n) LazyLetter (EligibleLiftOutput n)) (x : M2Word n)
    (V : EligibleLiftOutput n → ℝ) (emptyLoad : ℝ) :
    preparationCharge P x (addEmpty V emptyLoad) =
      preparationCharge P x V + P.prob x .empty*emptyLoad := by
  classical
  unfold preparationCharge addEmpty
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  simp
  ring

/-- On zero-source inputs the original useful mass is exactly original EMPTY mass. -/
theorem sampler_good_zero {n q M : ℕ} (G b k : ℕ) (J : Window) (S : PublicMask)
    (P : ℕ → Preparation (Fin n) LazyLetter (EligibleLiftOutput n)) (x : M2Word n)
    (hs : liftCount q J S x = 0) :
    prepEventMass (sampler q G b k P) x
      (fun o => o.Valid q J S x ∧ EligibleLiftProgress q M J S x o) =
      (sampler q G b k P).prob x .empty :=
  EligibleOneIsolation.prepEventMass_good_source_zero J S _ x hs

/-- Zero-source raw charge retains the exact same useful mass multiplying the
original EMPTY verifier. No reciprocal success factor is paid twice. -/
theorem sampler_charge_zero {n q M : ℕ} (G b k : ℕ) (J : Window) (S : PublicMask)
    (P : ℕ → Preparation (Fin n) LazyLetter (EligibleLiftOutput n)) (x : M2Word n)
    (V : EligibleLiftOutput n → ℝ) (emptyLoad : ℝ) (hs : liftCount q J S x = 0) :
    preparationCharge (sampler q G b k P) x (addEmpty V emptyLoad) =
      preparationCharge (sampler q G b k P) x V +
      prepEventMass (sampler q G b k P) x
        (fun o => o.Valid q J S x ∧ EligibleLiftProgress q M J S x o)*emptyLoad := by
  rw [charge_addEmpty, sampler_good_zero G b k J S P x hs]

end MonoidProduct.FixedHeight.GeneralMixture
