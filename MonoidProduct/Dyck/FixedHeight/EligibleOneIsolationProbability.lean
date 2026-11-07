import MonoidProduct.Dyck.FixedHeight.EligibleOneIsolation

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Unconditional unique-isolation probability for the actual source finder -/
namespace MonoidProduct.FixedHeight.EligibleOneIsolation
open MonoidProduct.M2 CarrierBase CarrierThinning
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped CarrierDetectorStage

/-- Unique isolation has the public-list probability lower bound for every
specified subset of true source starts, without conditioning the random mask. -/
theorem isolation_probability {n : ℕ} (p : Parameters n) (x : M2Word n)
    (C : Finset ℕ) (hCR : C ⊆ sources p x) :
    ((C.card : ℝ) / p.B) * (1 - (sources p x).card / (p.B : ℝ)) ≤
      stratifiedAverage (fun σ : p.Seed =>
        if IsolatesIn p.thinning_pos σ (sources p x) C then (1 : ℝ) else 0) :=
  isolation_probability_lower p.thinning_pos (sources_subset p x) hCR

/-- Central unique-isolation and actual finder correctness lose only the
unconditional `U₂/B` volume tail and the real measured finder error. -/
theorem preparation_good_probability {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (hD : CarrierDensity p.b p.J p.S) (t : ℕ) (x : M2Word n)
    (C : Finset ℕ) (hCR : C ⊆ sources p x) (hcentral : (sources p x).card ≤ 3 * C.card)
    (c : ℝ) (hc : c ≤ (sources p x).card / (p.B : ℝ))
    (hmu : (sources p x).card / (p.B : ℝ) ≤ 1 / 2) :
    c / 6 - ((lowerEventVolume (extendWord x) p.J p.S.starts 2 : ℝ) / p.B) / allowance p -
      cappedFinderError 48 t ≤ prepEventMass (preparation p hJ t) x (GoodPivot p C x) := by
  classical
  have hA : (0 : ℝ) < allowance p := by exact_mod_cast allowance_pos p
  have he : 0 ≤ cappedFinderError 48 t := by unfold cappedFinderError; positivity
  have hi := central_isolation_probability p.thinning_pos (sources_subset p x)
    hCR hcentral c hc hmu
  have hp := stratifiedAverage_mono (fun σ : p.Seed => show
      (if IsolatesIn p.thinning_pos σ (sources p x) C then (1 : ℝ) else 0) -
        (1 / (allowance p : ℝ)) *
          (lowerEventVolume (extendWord x) p.J (p.selected σ).starts 2 : ℝ) -
        cappedFinderError 48 t ≤
          prepEventMass (branch p hJ t σ) x (fun v => GoodPivot p C x (σ, v)) from by
    have hv0 : 0 ≤ (1 / (allowance p : ℝ)) *
        (lowerEventVolume (extendWord x) p.J (p.selected σ).starts 2 : ℝ) := by positivity
    have hp0 := (prepEventMass_bounds (branch p hJ t σ) x
      (fun v => GoodPivot p C x (σ, v))).1
    by_cases hiso : IsolatesIn p.thinning_pos σ (sources p x) C
    · rw [ite_eq_left hiso]
      by_cases hv : lowerEventVolume (extendWord x) p.J (p.selected σ).starts 2 ≤ allowance p
      · have h := branch_good p hJ hD t σ x C hCR hiso hv
        linarith
      · have hWr : (allowance p : ℝ) ≤
            lowerEventVolume (extendWord x) p.J (p.selected σ).starts 2 := by
          exact_mod_cast (le_of_lt (Nat.lt_of_not_ge hv))
        have hdiv : (1 : ℝ) ≤ (1 / (allowance p : ℝ)) *
            (lowerEventVolume (extendWord x) p.J (p.selected σ).starts 2 : ℝ) := by
          simpa only [one_div_mul_eq_div] using (one_le_div hA).mpr hWr
        linarith
    · rw [ite_eq_right hiso]
      linarith)
  rw [stratifiedAverage_sub, stratifiedAverage_sub, stratifiedAverage_mul,
    stratifiedAverage_const p.thinning_pos] at hp
  have hmean : stratifiedAverage (fun σ : p.Seed =>
      (lowerEventVolume (extendWord x) p.J (p.selected σ).starts 2 : ℝ)) =
        lowerEventVolume (extendWord x) p.J p.S.starts 2 / (p.B : ℝ) :=
    lowerEventVolume_average _ _ _ p.thinning_pos _
  rw [hmean] at hp
  rw [preparation_event]
  have heq : (1 / (allowance p : ℝ)) *
      ((lowerEventVolume (extendWord x) p.J p.S.starts 2 : ℝ) / p.B) =
        ((lowerEventVolume (extendWord x) p.J p.S.starts 2 : ℝ) / p.B) / allowance p := by ring
  rw [heq] at hp
  linarith

/-- The public allowance bounds the unconditional volume loss by `1/C` on
`U₂≤W`, including both cardinality and ceiling-rounding additions. -/
theorem volume_loss_le {n : ℕ} (p : Parameters n) (hC : 0 < p.C)
    (hkW : 0 < p.k + p.W) (x : M2Word n)
    (hV : lowerEventVolume (extendWord x) p.J p.S.starts 2 ≤ p.W) :
    ((lowerEventVolume (extendWord x) p.J p.S.starts 2 : ℝ) / p.B) / allowance p ≤
      1 / (p.C : ℝ) := by
  have hB : (0 : ℝ) < p.B := by exact_mod_cast p.thinning_pos
  have hA : (0 : ℝ) < allowance p := by exact_mod_cast allowance_pos p
  have hC0 : (0 : ℝ) < p.C := by exact_mod_cast hC
  have hv : (lowerEventVolume (extendWord x) p.J p.S.starts 2 : ℝ) ≤ p.k + p.W := by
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
theorem preparation_good_of_volume {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (hD : CarrierDensity p.b p.J p.S) (t : ℕ) (x : M2Word n)
    (C : Finset ℕ) (hCR : C ⊆ sources p x) (hcentral : (sources p x).card ≤ 3 * C.card)
    (c : ℝ) (hc : c ≤ (sources p x).card / (p.B : ℝ))
    (hmu : (sources p x).card / (p.B : ℝ) ≤ 1 / 2)
    (hC : 0 < p.C) (hkW : 0 < p.k + p.W)
    (hV : lowerEventVolume (extendWord x) p.J p.S.starts 2 ≤ p.W) :
    c / 6 - 1 / (p.C : ℝ) - cappedFinderError 48 t ≤
      prepEventMass (preparation p hJ t) x (GoodPivot p C x) := by
  have h := preparation_good_probability p hJ hD t x C hCR hcentral c hc hmu
  have hv := volume_loss_le p hC hkW x hV
  linarith

/-- Explicit constants leave constant mass of true central source pivots with
an authenticated selected `U₂` allowance, for the density range of stronger thinning. -/
theorem preparation_central_constant {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (hD : CarrierDensity p.b p.J p.S) (hC : p.C = 1073741824) (x : M2Word n)
    (hlo : (1 / 262144 : ℝ) ≤ (sources p x).card / (p.B : ℝ))
    (hhi : (sources p x).card / (p.B : ℝ) ≤ 1 / 2)
    (hkW : 0 < p.k + p.W)
    (hV : lowerEventVolume (extendWord x) p.J p.S.starts 2 ≤ p.W) :
    (1 / 4000000 : ℝ) ≤ prepEventMass (preparation p hJ 20) x
      (GoodPivot p (centralStarts (sources p x)) x) := by
  have h := preparation_good_of_volume p hJ hD 20 x (centralStarts (sources p x))
    (centralStarts_subset _) (by have := centralStarts_half (sources p x); omega)
    (1 / 262144) hlo hhi (by omega) hkW hV
  rw [hC] at h
  norm_num [cappedFinderError] at h
  linarith

end MonoidProduct.FixedHeight.EligibleOneIsolation
