import MonoidProduct.Dyck.FixedHeight.M3FinalSamplerPhysical
import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderPhysicalCost
import MonoidProduct.Dyck.FixedHeight.EligibleTwoFinderSupport
import MonoidProduct.Dyck.M2.RootResetBudget
import MonoidProduct.Dyck.FixedHeight.EligibleTwoStopWeights

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Public-scale normalization of the actual M₃ hull-finder costs -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.M2 CarrierBase CarrierThinning EligibleOneIsolation EligibleTwoPhysicalStage
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped
open MonoidProduct.ColoredInversion

/-- The coefficient of the fixed constructed native level-two detector family. -/
noncomputable def m3NativeCoefficient : ℝ := exists_eligibleTwoNativeFamily.choose

/-- The constructed native coefficient is at least one. -/
theorem m3NativeCoefficient_ge_one : 1 ≤ m3NativeCoefficient :=
  exists_eligibleTwoNativeFamily.choose_spec.1

/-- Exact public negative factor of the constructed native family. -/
theorem m3Native_negative (b : ℕ) : eligibleTwoNativeFamily.negative b =
    m3NativeCoefficient * ((b : ℝ) + 1) ^ (1 / 4 : ℝ) * levelTwoLog b :=
  congrFun exists_eligibleTwoNativeFamily.choose_spec.2.choose_spec.1 b

/-- Exact public positive factor of the same constructed native family. -/
theorem m3Native_positive (b : ℕ) : eligibleTwoNativeFamily.positive b =
    m3NativeCoefficient * levelTwoLog b :=
  congrFun exists_eligibleTwoNativeFamily.choose_spec.2.choose_spec.2.1 b

/-- Balanced native factors have only an eighth-power physical-scale overhead. -/
theorem m3Native_balanced (b : ℕ) :
    Real.sqrt (eligibleTwoNativeFamily.positive b * eligibleTwoNativeFamily.negative b) =
      m3NativeCoefficient * levelTwoLog b * ((b : ℝ) + 1) ^ (1 / 8 : ℝ) := by
  have hK : 0 ≤ m3NativeCoefficient := le_trans (by norm_num) m3NativeCoefficient_ge_one
  rw [m3Native_positive,m3Native_negative,
    show (m3NativeCoefficient * levelTwoLog b) *
      (m3NativeCoefficient * ((b : ℝ)+1) ^ (1 / 4 : ℝ) * levelTwoLog b) =
        (m3NativeCoefficient * levelTwoLog b)^2 * ((b : ℝ)+1) ^ (1 / 4 : ℝ) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hK (levelTwoLog_pos b).le)]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  norm_num

/-- Fixed nonnegative coefficient for all physical local finder work. -/
noncomputable def m3HullLocalCoefficient : ℝ :=
  32*EligibleTwoFinder.pivotCoefficient + EligibleTwoFinder.crossingCoefficient +
    16384 + 32768*m3NativeCoefficient*finderRoot 32 2

/-- The local coefficient is nonnegative. -/
theorem m3HullLocalCoefficient_nonneg : 0 ≤ m3HullLocalCoefficient := by
  have := EligibleTwoFinder.pivotCoefficient_nonneg
  have := EligibleTwoFinder.crossingCoefficient_nonneg
  have := m3NativeCoefficient_ge_one
  have := finderRoot_nonneg (32:ℝ) 2
  unfold m3HullLocalCoefficient
  positivity

/-- All nonrecursive native finder work is bounded by the explicit public
squared logarithm times one eighth power of its physical mask scale. -/
theorem m3HullLocal_le {b : ℕ} (hb : 0 < b) :
    EligibleTwoFinder.physicalLocalConstant eligibleTwoNativeFamily b ≤
      m3HullLocalCoefficient * levelTwoLog b * (b : ℝ) ^ (1 / 8 : ℝ) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hpow : ((b : ℝ)+1) ^ (1 / 8 : ℝ) ≤ 2 * (b : ℝ) ^ (1 / 8 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (b : ℝ)+1)
      (by linarith : (b : ℝ)+1 ≤ 2*b) (by norm_num : (0:ℝ) ≤ 1/8)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hb0] at h
    have h2 : (2:ℝ) ^ (1/8:ℝ) ≤ 2 := by
      calc
        _ ≤ (2:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = _ := Real.rpow_one _
    exact h.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hb0 _))
  have hlog : 1 ≤ levelTwoLog b := by
    unfold levelTwoLog
    have h := Nat.cast_nonneg (α:=ℝ) (Nat.log 2 b)
    nlinarith
  have hr := Real.one_le_rpow hb1 (by norm_num : (0:ℝ) ≤ 1/8)
  have hx : 1 ≤ levelTwoLog b * (b : ℝ) ^ (1/8:ℝ) := by nlinarith
  have hK : 0 ≤ m3NativeCoefficient := le_trans (by norm_num) m3NativeCoefficient_ge_one
  have hR := finderRoot_nonneg (32:ℝ) 2
  have hP := EligibleTwoFinder.pivotCoefficient_nonneg
  have hC := EligibleTwoFinder.crossingCoefficient_nonneg
  have hh := mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ m3NativeCoefficient * levelTwoLog b * finderRoot 32 2 by positivity)
  have hconst := mul_le_mul_of_nonneg_left hx
    (show 0 ≤ 32*EligibleTwoFinder.pivotCoefficient+EligibleTwoFinder.crossingCoefficient+16384 by positivity)
  unfold EligibleTwoFinder.physicalLocalConstant m3HullLocalCoefficient
  rw [m3Native_balanced]
  nlinarith


/-- Public selected-size and volume ceilings bound the actual nested finder root. -/
theorem m3HullRoot_volumeScale {n : ℕ} (p : Parameters n) (D : ℕ)
    (hcap : p.B ≤ D * p.k) :
    finderRoot p.J.length (m3FinalHullAllowance p) ≤
      (1 + (p.C : ℝ) + 3 * D) * ((p.k : ℝ) * (p.k + p.W)) ^ (1 / 4 : ℝ) *
        (p.B : ℝ) ^ (-1 / 4 : ℝ) := by
  have hB : (0 : ℝ) < p.B := by exact_mod_cast p.thinning_pos
  let A : ℝ := 1 + p.C + 3 * D
  have hA : 1 ≤ A := by
    dsimp [A]
    have := Nat.cast_nonneg (α:=ℝ) p.C
    have := Nat.cast_nonneg (α:=ℝ) D
    linarith
  have hbudget : (m3FinalHullAllowance p : ℝ) ≤ A * (p.k + p.W) / p.B := by
    apply (le_div_iff₀ hB).mpr
    have h := p.totalCap_mul_le D hcap
    dsimp [A,m3FinalHullAllowance]
    exact_mod_cast (by nlinarith : (p.sizeCap+p.volumeBudget)*p.B ≤
      (1+p.C+3*D)*(p.k+p.W))
  have hp : (p.J.length : ℝ) * m3FinalHullAllowance p ≤
      A * ((p.k : ℝ) * (p.k+p.W)) / p.B := by
    have h := mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg p.k)
    change (p.k : ℝ) * m3FinalHullAllowance p ≤ _
    convert h using 1 <;> ring
  have h := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0:ℝ) ≤ 1/4)
  rw [finderRoot_quarter (by positivity) (by positivity)]
  apply h.trans
  rw [Real.div_rpow (by positivity) hB.le,
    Real.mul_rpow (x:=A) (by positivity) (by positivity),
    show (-1/4:ℝ)= -(1/4) by ring, Real.rpow_neg hB.le]
  have hAr : A ^ (1/4:ℝ) ≤ A := by
    calc
      _ ≤ A ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
      _ = _ := Real.rpow_one _
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hAr (by positivity : 0 ≤ ((p.k:ℝ)*(p.k+p.W))^(1/4:ℝ)))
    (show 0 ≤ ((p.B:ℝ)^(1/4:ℝ))⁻¹ by positivity)
  convert hh using 1 <;> dsimp [A] <;> ring

/-- Public all-path coefficient for queries plus exact hull validity. -/
noncomputable def m3HullChargeCoefficient (C D t : ℕ) : ℝ :=
  (64*m3HullLocalCoefficient*((t:ℝ)+64)+eventTwoValidityConstant)*(1+(C:ℝ)+3*D)

/-- The all-path charge coefficient is nonnegative. -/
theorem m3HullChargeCoefficient_nonneg (C D t : ℕ) : 0 ≤ m3HullChargeCoefficient C D t := by
  have := m3HullLocalCoefficient_nonneg
  have := eventTwoValidityConstant_pos
  unfold m3HullChargeCoefficient
  positivity

/-- Each real fresh-mask branch, including every erroneous hull, has the
inverse-eighth-power physical-scale charge bound. -/
theorem m3FinalHullBranch_charge {n : ℕ} (M : ℕ) (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (t D : ℕ) (hcap : p.B ≤ D*p.k)
    (σ : p.Seed) (x : Word n) :
    preparationCharge (m3FinalHulls (m3FinalHullBranch p hJ t σ)) x (m3FinalValidityCost M) ≤
      m3HullChargeCoefficient p.C D t * ((p.k:ℝ)*(p.k+p.W))^(1/4:ℝ) *
        levelTwoLog p.B * (p.B:ℝ)^(-1/8:ℝ) := by
  have hsize : carrierSize p.J (p.selected σ) ≤ m3FinalHullAllowance p :=
    (p.selected_size_le σ).trans (Nat.le_add_right _ _)
  have hc := EligibleTwoFinder.physicalFinder_cost eligibleTwoNativeFamily p.B
    (m3FinalHullAllowance p) p.J (p.selected σ) hJ p.hi_le (p.selected_density σ) hsize t x
  have hcharge := m3FinalHulls_charge_le (m3FinalHullBranch p hJ t σ) M
    (min p.J.length (m3FinalHullAllowance p)) x (fun e he =>
      EligibleTwoFinder.physicalFinder_span eligibleTwoNativeFamily p.B
        (m3FinalHullAllowance p) p.J (p.selected σ) hJ p.hi_le (p.selected_density σ) t x e he)
  have hs := sqrt_min_le_finderRoot p.J.length (m3FinalHullAllowance p)
  have hR := finderRoot_nonneg (p.J.length:ℝ) (m3FinalHullAllowance p:ℝ)
  have hV := eventTwoValidityConstant_pos.le
  have hb1 : (1:ℝ) ≤ p.B := by exact_mod_cast p.thinning_pos
  have hlog : 1 ≤ levelTwoLog p.B := by
    unfold levelTwoLog
    have h := Nat.cast_nonneg (α:=ℝ) (Nat.log 2 p.B)
    nlinarith
  have hbpow := Real.one_le_rpow hb1 (by norm_num : (0:ℝ) ≤ 1/8)
  have hx : 1 ≤ levelTwoLog p.B * (p.B:ℝ)^(1/8:ℝ) := by nlinarith
  have hloc := m3HullLocal_le p.thinning_pos
  have ht : 0 ≤ (t:ℝ)+64 := by positivity
  have hcoeff : 64*EligibleTwoFinder.physicalLocalConstant eligibleTwoNativeFamily p.B*((t:ℝ)+64)+eventTwoValidityConstant ≤
      (64*m3HullLocalCoefficient*((t:ℝ)+64)+eventTwoValidityConstant)*
        levelTwoLog p.B*(p.B:ℝ)^(1/8:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hloc (show 0 ≤ 64*((t:ℝ)+64) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hx hV
    nlinarith
  have hr := m3HullRoot_volumeScale p D hcap
  have hcoeff0 : 0 ≤ (64*m3HullLocalCoefficient*((t:ℝ)+64)+eventTwoValidityConstant)*
      levelTwoLog p.B*(p.B:ℝ)^(1/8:ℝ) := by
    have := m3HullLocalCoefficient_nonneg
    have := (levelTwoLog_pos p.B).le
    positivity
  have hpower : (p.B:ℝ)^(1/8:ℝ)*(p.B:ℝ)^(-1/4:ℝ) = (p.B:ℝ)^(-1/8:ℝ) := by
    rw [← Real.rpow_add (by exact_mod_cast p.thinning_pos : (0:ℝ)<p.B)]
    norm_num
  calc
    _ ≤ (64*EligibleTwoFinder.physicalLocalConstant eligibleTwoNativeFamily p.B*((t:ℝ)+64)+eventTwoValidityConstant)*
        finderRoot p.J.length (m3FinalHullAllowance p) := by
      have hm := mul_le_mul_of_nonneg_left hs hV
      change (m3FinalHullBranch p hJ t σ).cost x ≤ _ at hc
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hR
    _ ≤ _ := mul_le_mul_of_nonneg_left hr hcoeff0
    _ = _ := by unfold m3HullChargeCoefficient; rw [← hpower]; ring

/-- Exact linearity of queries and final charges under a fresh public mask. -/
theorem m3PreparationCharge_stratified {k b n : ℕ} {O : Type} [Fintype O] [DecidableEq O]
    (hb : 0 < b) (P : StratifiedMask k b → Preparation (Fin n) LazyLetter O)
    (x : M2Word n) (f : O → ℝ) :
    preparationCharge (stratifiedPreparation hb P) x f =
      stratifiedAverage (fun σ => preparationCharge (P σ) x f) := by
  change 2*(stratifiedPreparation hb P).cost x +
    prepExpectation (stratifiedPreparation hb P) x f =
      stratifiedAverage (fun σ => 2*(P σ).cost x+prepExpectation (P σ) x f)
  rw [stratifiedPreparation_cost,stratifiedPreparation_expectation,
    stratifiedAverage_add,stratifiedAverage_mul]

/-- Raw charge commutes exactly with the real fresh-mask mixture. -/
theorem m3FinalSampledHulls_scale_charge_average {n : ℕ} (M : ℕ) (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (t : ℕ) (x : Word n) :
    preparationCharge (m3FinalHulls (m3FinalSampledHulls p hJ t)) x (m3FinalValidityCost M) =
      stratifiedAverage (fun σ : p.Seed =>
        preparationCharge (m3FinalHulls (m3FinalHullBranch p hJ t σ)) x (m3FinalValidityCost M)) := by
  rw [m3FinalHulls,m3PreparationCharge_relabel,m3FinalSampledHulls,
    m3PreparationCharge_relabel,m3FinalSampledHullHistory]
  rw [m3PreparationCharge_stratified]
  congr 1
  funext σ
  rw [m3PreparationCharge_relabel,m3FinalHulls,m3PreparationCharge_relabel]
  rfl

/-- The fresh finder and all erroneous-output verifiers share the same public
inverse-eighth-power bound, without conditioning on successful masks. -/
theorem m3FinalSampledHulls_scale_charge {n : ℕ} (M : ℕ) (p : Parameters n)
    (hJ : p.J.lo ≤ p.J.hi) (t D : ℕ) (hcap : p.B ≤ D*p.k) (x : Word n) :
    preparationCharge (m3FinalHulls (m3FinalSampledHulls p hJ t)) x (m3FinalValidityCost M) ≤
      m3HullChargeCoefficient p.C D t * ((p.k:ℝ)*(p.k+p.W))^(1/4:ℝ) *
        levelTwoLog p.B * (p.B:ℝ)^(-1/8:ℝ) := by
  rw [m3FinalSampledHulls_scale_charge_average]
  exact (stratifiedAverage_mono (fun σ => m3FinalHullBranch_charge M p hJ t D hcap σ x)).trans_eq
    (stratifiedAverage_const p.thinning_pos _)

end MonoidProduct.FixedHeight
