import MonoidProduct.Dyck.FixedHeight.GeneralSamplerIsolation

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Unconditional unique-isolation probability for the actual source finder -/
namespace MonoidProduct.FixedHeight.GeneralIsolation
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped GeneralSamplerStage

variable {q G D : ℕ}

/-- Unique isolation has the public-list probability lower bound for every
specified subset of true source starts, without conditioning the random mask. -/
theorem isolation_probability (q : ℕ) {n : ℕ} (p : Parameters G D n) (x : M2Word n)
    (C : Finset ℕ) (hCR : C ⊆ sources q p x) :
    ((C.card : ℝ) / p.B) * (1 - (sources q p x).card / (p.B : ℝ)) ≤
      stratifiedAverage (fun σ : p.Seed =>
        if IsolatesIn p.thinning_pos σ (sources q p x) C then (1 : ℝ) else 0) :=
  isolation_probability_lower p.thinning_pos (sources_subset q p x) hCR

/-- Central unique-isolation and actual finder correctness lose only the
unconditional `U₂/B` volume tail and the real measured finder error. -/
theorem preparation_good_probability (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4 * G) (D + 2)) {n : ℕ} (p : Parameters G D n) (hJ : p.J.lo ≤ p.J.hi)
    (t : ℕ) (x : M2Word n)
    (C : Finset ℕ) (hCR : C ⊆ sources q p x) (hcentral : (sources q p x).card ≤ 3 * C.card)
    (c : ℝ) (hc : c ≤ (sources q p x).card / (p.B : ℝ))
    (hmu : (sources q p x).card / (p.B : ℝ) ≤ 1 / 2) :
    c / 6 - ((liftVolume (q + 1) p.J p.S x : ℝ) / p.B) / allowance p -
      (GeneralFinder.errorCoefficient (D + 2) q * (1 / 4 : ℝ)^t) ≤ prepEventMass (preparation B F p hJ t) x (GoodPivot q p C x) := by
  classical
  have hA : (0 : ℝ) < allowance p := by exact_mod_cast allowance_pos p
  have he : 0 ≤ (GeneralFinder.errorCoefficient (D + 2) q * (1 / 4 : ℝ)^t) := by positivity [GeneralFinder.errorCoefficient_nonneg (D + 2) q]
  have hi := central_isolation_probability p.thinning_pos (sources_subset q p x)
    hCR hcentral c hc hmu
  have hp := stratifiedAverage_mono (fun σ : p.Seed => show
      (if IsolatesIn p.thinning_pos σ (sources q p x) C then (1 : ℝ) else 0) -
        (1 / (allowance p : ℝ)) *
          (liftVolume (q + 1) p.J (p.selected σ) x : ℝ) -
        (GeneralFinder.errorCoefficient (D + 2) q * (1 / 4 : ℝ)^t) ≤
          prepEventMass (branch B F p hJ t σ) x (fun v => GoodPivot q p C x (σ, v)) from by
    have hv0 : 0 ≤ (1 / (allowance p : ℝ)) *
        (liftVolume (q + 1) p.J (p.selected σ) x : ℝ) := by positivity
    have hp0 := (prepEventMass_bounds (branch B F p hJ t σ) x
      (fun v => GoodPivot q p C x (σ, v))).1
    by_cases hiso : IsolatesIn p.thinning_pos σ (sources q p x) C
    · rw [ite_eq_left hiso]
      by_cases hv : liftVolume (q + 1) p.J (p.selected σ) x ≤ allowance p
      · have h := branch_good B F p hJ t σ x C hCR hiso hv
        linarith
      · have hWr : (allowance p : ℝ) ≤
            liftVolume (q + 1) p.J (p.selected σ) x := by
          exact_mod_cast (le_of_lt (Nat.lt_of_not_ge hv))
        have hdiv : (1 : ℝ) ≤ (1 / (allowance p : ℝ)) *
            (liftVolume (q + 1) p.J (p.selected σ) x : ℝ) := by
          simpa only [one_div_mul_eq_div] using (one_le_div hA).mpr hWr
        linarith
    · rw [ite_eq_right hiso]
      linarith)
  rw [stratifiedAverage_sub, stratifiedAverage_sub, stratifiedAverage_mul,
    stratifiedAverage_const p.thinning_pos] at hp
  have hmean : stratifiedAverage (fun σ : p.Seed =>
      (liftVolume (q + 1) p.J (p.selected σ) x : ℝ)) =
        liftVolume (q + 1) p.J p.S x / (p.B : ℝ) :=
    lowerEventVolume_average _ _ _ p.thinning_pos _
  rw [hmean] at hp
  rw [preparation_event]
  have heq : (1 / (allowance p : ℝ)) *
      ((liftVolume (q + 1) p.J p.S x : ℝ) / p.B) =
        ((liftVolume (q + 1) p.J p.S x : ℝ) / p.B) / allowance p := by ring
  rw [heq] at hp
  linarith

/-- The public allowance bounds the unconditional volume loss by `1/C` on
`U₂≤W`, including both cardinality and ceiling-rounding additions. -/
theorem volume_loss_le (q : ℕ) {n : ℕ} (p : Parameters G D n) (hC : 0 < p.C)
    (hkW : 0 < p.k + p.W) (x : M2Word n)
    (hV : liftVolume (q + 1) p.J p.S x ≤ p.W) :
    ((liftVolume (q + 1) p.J p.S x : ℝ) / p.B) / allowance p ≤
      1 / (p.C : ℝ) := by
  have hB : (0 : ℝ) < p.B := by exact_mod_cast p.thinning_pos
  have hA : (0 : ℝ) < allowance p := by exact_mod_cast allowance_pos p
  have hC0 : (0 : ℝ) < p.C := by exact_mod_cast hC
  have hv : (liftVolume (q + 1) p.J p.S x : ℝ) ≤ p.k + p.W := by
    exact_mod_cast hV.trans (Nat.le_add_left _ _)
  have hcap : (p.C : ℝ) * (p.k + p.W) ≤ p.B * allowance p := by
    have h := p.volumeBudget_mul_ge
    have hn : p.C * (p.k + p.W) ≤ p.B * allowance p := by
      unfold allowance
      nlinarith
    exact_mod_cast hn
  rw [div_div]
  apply (div_le_div_iff₀ (mul_pos hB hA) hC0).mpr
  nlinarith

/-- Every central subset of at least one third of the sources receives a
fixed raw good-pivot mass once fresh density and public budget constants are fixed. -/
theorem preparation_good_of_volume (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4 * G) (D + 2)) {n : ℕ} (p : Parameters G D n) (hJ : p.J.lo ≤ p.J.hi)
    (t : ℕ) (x : M2Word n)
    (C : Finset ℕ) (hCR : C ⊆ sources q p x) (hcentral : (sources q p x).card ≤ 3 * C.card)
    (c : ℝ) (hc : c ≤ (sources q p x).card / (p.B : ℝ))
    (hmu : (sources q p x).card / (p.B : ℝ) ≤ 1 / 2)
    (hC : 0 < p.C) (hkW : 0 < p.k + p.W)
    (hV : liftVolume (q + 1) p.J p.S x ≤ p.W) :
    c / 6 - 1 / (p.C : ℝ) - (GeneralFinder.errorCoefficient (D + 2) q * (1 / 4 : ℝ)^t) ≤
      prepEventMass (preparation B F p hJ t) x (GoodPivot q p C x) := by
  have h := preparation_good_probability B F p hJ t x C hCR hcentral c hc hmu
  have hv := volume_loss_le q p hC hkW x hV
  linarith

/-- Explicit constants leave constant mass of true central source pivots with
an authenticated selected `U₂` allowance, for the density range of stronger thinning. -/
theorem preparation_central_constant (B : ∀ r, r ≤ q → NativeBlockFamily r)
    (F : ∀ r, r ≤ q → GeneralNativeDetector r (4 * G) (D + 2)) {n : ℕ} (p : Parameters G D n) (hJ : p.J.lo ≤ p.J.hi)
    (hC : p.C = 1073741824) (t : ℕ)
    (he : GeneralFinder.errorCoefficient (D + 2) q * (1 / 4 : ℝ)^t ≤ 1 / 4294967296)
    (x : M2Word n)
    (hlo : (1 / 262144 : ℝ) ≤ (sources q p x).card / (p.B : ℝ))
    (hhi : (sources q p x).card / (p.B : ℝ) ≤ 1 / 2)
    (hkW : 0 < p.k + p.W)
    (hV : liftVolume (q + 1) p.J p.S x ≤ p.W) :
    (1 / 4000000 : ℝ) ≤ prepEventMass (preparation B F p hJ t) x
      (GoodPivot q p (EligibleOneIsolation.centralStarts (sources q p x)) x) := by
  have h := preparation_good_of_volume B F p hJ t x (EligibleOneIsolation.centralStarts (sources q p x))
    (EligibleOneIsolation.centralStarts_subset _) (by have := EligibleOneIsolation.centralStarts_half (sources q p x); omega)
    (1 / 262144) hlo hhi (by omega) hkW hV
  rw [hC] at h
  norm_num at h
  linarith

end MonoidProduct.FixedHeight.GeneralIsolation
