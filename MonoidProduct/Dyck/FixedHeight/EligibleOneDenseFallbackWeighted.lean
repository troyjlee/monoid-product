import MonoidProduct.Dyck.FixedHeight.EligibleOneDenseFallbackCharge
import MonoidProduct.Dyck.FixedHeight.VolumeFunding

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Weighted dense work fits the original public-carrier scale -/
namespace MonoidProduct.FixedHeight.EligibleOneDenseFallback
open MonoidProduct.M2 CarrierBase
open QuantumQueryComplexity MonoidProduct.Infix CappedQueryStopped CarrierDetectorStage

/-- The public dense probability trades the physical square-root length scale
for the original carrier fourth-root scale, using the actual lower density 16. -/
theorem weighted_sqrt_length {b k L : ℕ} (hb : 0 < b) (hL : L ≤ 16 * b * k) :
    denseProbability (1 / 4) b * Real.sqrt L ≤
      2 * (b : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt k := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hroot : Real.sqrt L ≤ 4 * Real.sqrt ((b : ℝ) * k) := by
    calc
      _ ≤ Real.sqrt (16 * ((b : ℝ) * k)) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (show L ≤ 16 * (b * k) by nlinarith [hL]))
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]; norm_num
  have hp : 0 ≤ denseProbability (1 / 4) b := by unfold denseProbability; positivity
  apply (mul_le_mul_of_nonneg_left hroot hp).trans
  have he := dense_probability_sqrt (α := (1 / 4 : ℝ)) hbR (show (0 : ℝ) ≤ k by positivity)
  norm_num at he
  apply le_of_eq
  unfold denseProbability
  calc
    _ = 2 * ((b : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt ((b : ℝ) * k)) := by ring
    _ = _ := by rw [Real.sqrt_mul hbR.le, he]; ring

/-- With original-scale logarithmic accuracy, the actual dense branch,
including its unchanged original EMPTY verifier, fits the same all-input
quarter-power carrier scale as the sparse volume mixture. Only positive source
count is assumed; no volume promise enters the cost estimate. -/
theorem sampler_weighted_charge_positive {n : ℕ} (p : Parameters n) (hJ : p.J.lo ≤ p.J.hi)
    (z : ℕ) (ha : 0 < p.a) (he : p.e = Nat.log 2 p.b + z)
    {K : ℝ} (hK : 0 ≤ K) (x : M2Word n)
    (hs : 0 < CarrierBase.localResetCount x p.J p.S) :
    denseProbability (1 / 4) p.b *
      preparationCharge (sampler p.J p.S p.hi_le hJ p.e p.a) x
        (EligibleOneIsolation.finalValidityCost K p.b p.J p.S x) ≤
      12 * EligibleOneIsolation.samplerLogCoefficient 64 1024 z p.a K *
        ((Nat.log 2 p.b : ℝ) + 1) * (p.b : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt p.k *
          countEnvelope (1 / 8) (CarrierBase.localResetCount x p.J p.S) := by
  let C := EligibleOneIsolation.samplerCoefficient 64 1024 p.e p.a
  let E := EligibleOneIsolation.emptyErrorCoefficient p.a z K
  let H := countEnvelope (1 / 8) (CarrierBase.localResetCount x p.J p.S)
  let A := (p.b : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt p.k * H
  let d := denseProbability (1 / 4) p.b
  have hC : 0 ≤ C := EligibleOneIsolation.samplerCoefficient_nonneg _ _ _ _
  have hE : 0 ≤ E := by dsimp [E, EligibleOneIsolation.emptyErrorCoefficient]; positivity
  have hH : 0 ≤ H := (countEnvelope_pos _ _).le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hb : 0 < p.b := p.density.1
  have hd := denseProbability_bounds (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (show (1 : ℝ) ≤ p.b by exact_mod_cast p.density.1)
  have hk : 0 < p.k := hs.trans_le (localResetCount_le_carrierSize x p.J p.S)
  have hL : 0 < p.J.length := hk.trans_le (carrierSize_le_length p.J p.S)
  have hlen := p.density.2 p.J ⟨le_rfl, le_rfl⟩ hk
  have hscale := weighted_sqrt_length hb hlen
  change denseProbability (1 / 4) p.b * Real.sqrt p.J.length ≤
    2 * (p.b : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt p.k at hscale
  have hc := sampler_charge_separated p.J p.S p.hi_le hJ p.e p.a p.b ha hL K x
  have hec := sampler_falseEmpty_charge p.J p.S p.hi_le hJ p.b z p.a p.density.1 ha hK x hs
  rw [← he] at hec
  change _ ≤ E * Real.sqrt p.k * H at hec
  have hquarter : (1 : ℝ) ≤ (p.b : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast p.density.1) (by norm_num)
  have hempty : d * ((sampler p.J p.S p.hi_le hJ p.e p.a).prob x .empty *
      emptyOneValidityCost K p.b p.J p.S x) ≤ E * A := by
    have hload : 0 ≤ (sampler p.J p.S p.hi_le hJ p.e p.a).prob x .empty *
        emptyOneValidityCost K p.b p.J p.S x :=
      mul_nonneg (Preparation.prob_nonneg _ _ _) (emptyOneValidityCost_nonneg hK _ _ _ _)
    calc
      _ ≤ 1 * ((sampler p.J p.S p.hi_le hJ p.e p.a).prob x .empty *
          emptyOneValidityCost K p.b p.J p.S x) :=
        mul_le_mul_of_nonneg_right (by dsimp [d]; linarith [hd.2]) hload
      _ ≤ E * Real.sqrt p.k * H := by simpa only [one_mul] using hec
      _ ≤ E * A := by
        have h := mul_le_mul_of_nonneg_right hquarter
          (show 0 ≤ E * Real.sqrt p.k * H by positivity)
        convert h using 1 <;> (try dsimp [A]) <;> ring
  have hmain : d * (6 * C * Real.sqrt p.J.length * H) ≤ 12 * C * A := by
    have h := mul_le_mul_of_nonneg_right hscale (show 0 ≤ 6 * C * H by positivity)
    convert h using 1 <;> (try dsimp [d, A]) <;> ring
  have hlog := EligibleOneIsolation.samplerCoefficient_log 64 1024 p.b z p.a hK
  rw [← he] at hlog
  change C + E ≤ _ at hlog
  simp only [rootEnvelope, neg_div] at hc
  change _ ≤ 6 * C * Real.sqrt p.J.length * H + _ at hc
  calc
    _ ≤ d * (6 * C * Real.sqrt p.J.length * H) +
        d * ((sampler p.J p.S p.hi_le hJ p.e p.a).prob x .empty *
          emptyOneValidityCost K p.b p.J p.S x) := by
      have h := mul_le_mul_of_nonneg_left hc hd.1.le
      convert h using 1 <;> (try dsimp [d]) <;> ring
    _ ≤ 12 * C * A + E * A := add_le_add hmain hempty
    _ ≤ 12 * (C + E) * A := by nlinarith [mul_nonneg hE hA]
    _ ≤ 12 * (EligibleOneIsolation.samplerLogCoefficient 64 1024 z p.a K *
        ((Nat.log 2 p.b : ℝ) + 1)) * A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) hA
    _ = _ := by dsimp [A, H]; ring

end MonoidProduct.FixedHeight.EligibleOneDenseFallback
