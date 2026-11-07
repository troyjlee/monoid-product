import MonoidProduct.Dyck.FixedHeight.GeneralSamplerAugmentedAllCounts

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Actual augmented raw-funding adapter with the original witness verifier

Actual good mass is proved, not supplied. Only the explicit per-W and dense
raw-charge profiles remain quantitative hypotheses for the parent induction.
-/
namespace MonoidProduct.FixedHeight.GeneralAugmented
open MonoidProduct.M2 CarrierBase GeneralSamplerStage
open MonoidProduct.Infix.CappedQueryStopped

/-- Both load profiles of the same actual configured raw preparation are funded
with one factor of its useful mass. The original E supplies EMPTY verification
in every sparse and dense branch. Charge-profile assumptions are explicit. -/
theorem sampler_funding_of_profiles {q G Δ n M : ℕ}
    (A : DetectorFamily q (4*G) (Δ+2))
    (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4*G) (Δ+2))
    (J : Window) (S : PublicMask) (b : ℕ) (hG : 1 ≤ G) (hΔ : 1 ≤ Δ)
    (hJ : J.lo ≤ J.hi) (hhi : J.hi ≤ n) (hD : GeneralCarrier G Δ b J S)
    (E : EligibleLiftFamily n q J S) (H : GeneralTerminal.LowerProductDual q)
    (c α β envelope : ℝ) (hc : 0 < c) (hc1 : c ≤ 1/2) (hα : 0 ≤ α)
    (henvelope : 0 ≤ envelope) (hM : 4 ≤ M) (hk : 0 < carrierSize J S) (x : M2Word n)
    {CN DN CP DP : ℝ} (hCN : 0 ≤ CN) (hDN : 0 ≤ DN) (hCP : 0 ≤ CP) (hDP : 0 ≤ DP)
    (hneg : ∀ j : Fin (GeneralMixture.budgetDepth q G b+1),
      preparationCharge (branch A B F J S b b (2^j.val*carrierSize J S) hJ hhi hD) x
        (validity E H x) ≤
      CN*finderRoot (carrierSize J S) (carrierSize J S+liftVolume (q+1) J S x:ℕ)/GeneralMixture.ratio^j.val)
    (hdneg : GeneralDense.probability c α b*
      preparationCharge (dense A B F J S b hG hΔ hJ hhi) x (validity E H x) ≤
      DN*finderRoot (carrierSize J S) (carrierSize J S+liftVolume (q+1) J S x:ℕ))
    (hpos : ∀ j : Fin (GeneralMixture.budgetDepth q G b+1),
      preparationCharge (branch A B F J S b b (2^j.val*carrierSize J S) hJ hhi hD) x
        (validity E H x) ≤
      (CP*(b:ℝ)^β*Real.sqrt (carrierSize J S)*envelope)/GeneralMixture.ratio^j.val)
    (hdpos : GeneralDense.probability c α b*
      preparationCharge (dense A B F J S b hG hΔ hJ hhi) x (validity E H x) ≤
      DP*(b:ℝ)^β*Real.sqrt (carrierSize J S)*envelope) :
    let P := sampler A B F J S b hG hΔ hJ hhi hD c α hc hc1 hα
    let g := prepEventMass P x (fun o => o.Valid q J S x ∧ EligibleLiftProgress q M J S x o)
    preparationCharge P x (validity E H x) ≤ g*
      ((((GeneralMixture.budgetDepth q G b+1:ℕ)*CN+DN)/
        ((1/10000000:ℝ)*(1-GeneralMixture.ratio)/4))*
        Real.sqrt (carrierSize J S+liftVolume (q+1) J S x:ℕ)) ∧
    preparationCharge P x (validity E H x) ≤ g*
      ((((GeneralMixture.budgetDepth q G b+1:ℕ)*CP+DP)/(c*(1/10000000:ℝ)))*
        (b:ℝ)^(α+β)*Real.sqrt (carrierSize J S)*envelope) := by
  have hb : (1:ℝ) ≤ b := by exact_mod_cast hD.scale_pos
  have hh := GeneralDense.augmented_funding q G b (carrierSize J S) (liftVolume (q+1) J S x)
    (fun W => branch A B F J S b b W hJ hhi hD)
    (dense A B F J S b hG hΔ hJ hhi) x
    (fun o => o.Valid q J S x ∧ EligibleLiftProgress q M J S x o) (validity E H x)
    hc hc1 hα hb henvelope (by norm_num : (0:ℝ) < 1/10000000)
    (by norm_num : (0:ℝ) < 1/10000000) hCN hDN hCP hDP hk
    (GeneralMixture.budgetDepth_covers hD hk (extendWord x))
    (fun j hv => branch_good_all A B F J S b b _ hJ hhi hD hM (by omega) x hv)
    (dense_good_all A B F J S b hG hΔ hJ hhi hM
      (hk.trans_le (carrierSize_le_length J S)) x)
    hneg hdneg hpos hdpos
  exact hh

/-- The common nonempty-label ledger, with EMPTY removed and nothing else changed. -/
noncomputable def nonemptyValidity {n q : ℕ} (J : Window)
    (H : GeneralTerminal.LowerProductDual q) (o : EligibleLiftOutput n) : ℝ :=
  if o = .empty then 0 else generalLiftValidityConstant H*Real.sqrt (eventOneOutputSpan J o:ℝ)

/-- Exact original-family EMPTY separation for every actual preparation. -/
theorem validity_charge_split {n q : ℕ} {J : Window} {S : PublicMask}
    (E : EligibleLiftFamily n q J S) (H : GeneralTerminal.LowerProductDual q)
    (P : Preparation (Fin n) LazyLetter (EligibleLiftOutput n)) (x : M2Word n) :
    preparationCharge P x (validity E H x) =
      preparationCharge P x (nonemptyValidity J H)+P.prob x .empty*(2*E.load x) := by
  have he : validity E H x = GeneralMixture.addEmpty (nonemptyValidity J H) (2*E.load x) := by
    funext o
    unfold validity generalSamplerValidityCost GeneralMixture.addEmpty nonemptyValidity
    split_ifs <;> ring
  rw [he, GeneralMixture.charge_addEmpty]

/-- On source-zero inputs, the original EMPTY load is multiplied by precisely
the same useful mass used for purification, so it is never charged as D/g². -/
theorem validity_charge_zero {n q M : ℕ} {J : Window} {S : PublicMask}
    (E : EligibleLiftFamily n q J S) (H : GeneralTerminal.LowerProductDual q)
    (P : Preparation (Fin n) LazyLetter (EligibleLiftOutput n)) (x : M2Word n)
    (hs : liftCount q J S x = 0) :
    preparationCharge P x (validity E H x) = preparationCharge P x (nonemptyValidity J H)+
      prepEventMass P x (fun o => o.Valid q J S x ∧ EligibleLiftProgress q M J S x o)*(2*E.load x) := by
  rw [validity_charge_split, EligibleOneIsolation.prepEventMass_good_source_zero J S P x hs]

end MonoidProduct.FixedHeight.GeneralAugmented
