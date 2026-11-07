import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

set_option linter.style.header false

/-!
# Moment-controlled stochastic OR weights

The reciprocal-weight lemma from Section 6 of the colored-inversion stock
proof. The estimates use only first and second moments, not independence or
concentration of the auxiliary samples.
-/
namespace MonoidProduct.ColoredInversion.StochasticWeights
open scoped BigOperators

/-- Finite expectation under a specified probability mass function. -/
def expect {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) : ℝ := ∑ ω, w ω * f ω

/-- A convex two-child weighted average. -/
def mix (q f : Fin 2 → ℝ) : ℝ := ∑ i, q i * f i

/-- The fixed perturbation parameter for stochastic norm weights. -/
noncomputable def beta : ℝ := 1 / 10000
/-- Allowed multiplicative error in the sample moments. -/
noncomputable def epsilon : ℝ := 1 / 10000
/-- The retained fraction of the potential improvement. -/
noncomputable def theta : ℝ := 99 / 100

/-- Expectation is monotone for nonnegative masses. -/
theorem expect_mono {Ω : Type*} [Fintype Ω] {w f g : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (h : ∀ ω, f ω ≤ g ω) : expect w f ≤ expect w g :=
  Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hw ω))

/-- Finite expectation is additive. -/
theorem expect_add {Ω : Type*} [Fintype Ω] (w f g : Ω → ℝ) :
    expect w (fun ω => f ω + g ω) = expect w f + expect w g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

/-- Finite expectation commutes with subtraction. -/
theorem expect_sub {Ω : Type*} [Fintype Ω] (w f g : Ω → ℝ) :
    expect w (fun ω => f ω - g ω) = expect w f - expect w g := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

/-- A constant multiplier can be moved outside expectation. -/
theorem expect_mul {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ) (c : ℝ) :
    expect w (fun ω => c * f ω) = c * expect w f := by
  simp only [expect, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

/-- The expectation of a constant under normalized masses. -/
theorem expect_const {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∑ ω, w ω = 1) (c : ℝ) : expect w (fun _ => c) = c := by
  simp [expect, ← Finset.sum_mul, hw]

/-- A convex weighted average of values in the unit interval remains there. -/
theorem mix_mem_unit {q f : Fin 2 → ℝ} (hq : ∀ i, 0 ≤ q i) (hqs : ∑ i, q i = 1)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) : 0 ≤ mix q f ∧ mix q f ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hq i) (hf i).1)
  · calc
      _ ≤ ∑ i, q i * 1 := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i).2 (hq i))
      _ = 1 := by simpa using hqs

/-- Any coordinate with weight at least one-quarter is at most four times the mean. -/
theorem coordinate_le_four_mix {q f : Fin 2 → ℝ} (hq : ∀ i, 1 / 4 ≤ q i)
    (hf : ∀ i, 0 ≤ f i) (k : Fin 2) : f k ≤ 4 * mix q f := by
  have hs : q k * f k ≤ mix q f := Finset.single_le_sum
    (fun i _ => mul_nonneg (by linarith [hq i]) (hf i)) (Finset.mem_univ k)
  have hp := mul_le_mul_of_nonneg_right (hq k) (hf k)
  linarith

/-- Expectation commutes with the finite child mixture. -/
theorem expect_mix {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (q : Fin 2 → ℝ) (u : Ω → Fin 2 → ℝ) :
    expect w (fun ω => mix q (u ω)) = mix q (fun i => expect w (fun ω => u ω i)) := by
  unfold expect mix
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro ω _
  ring

/-- The perturbed Euclidean norm has a linear first/second-moment majorant.
The tangent bound at one is sufficient and slightly sharper than the source. -/
theorem norm_le_linear {q u : Fin 2 → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hqs : ∑ i, q i = 1) :
    Real.sqrt (mix q (fun i => (1 - beta * u i) ^ 2)) ≤
      1 - beta * mix q u + beta ^ 2 / 2 * mix q (fun i => u i ^ 2) := by
  have hnon : 0 ≤ mix q (fun i => (1 - beta * u i) ^ 2) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hq i) (sq_nonneg _))
  have he : mix q (fun i => (1 - beta * u i) ^ 2) =
      1 - 2 * beta * mix q u + beta ^ 2 * mix q (fun i => u i ^ 2) := by
    unfold mix
    calc
      _ = ∑ i, (q i - 2 * beta * (q i * u i) + beta ^ 2 * (q i * u i ^ 2)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                       ← Finset.mul_sum, hqs]
  have hs := (Real.sq_sqrt hnon).trans he
  have hh := sq_nonneg (Real.sqrt (mix q (fun i => (1 - beta * u i) ^ 2)) - 1)
  nlinarith

/-- Denominators of all reciprocal norm weights are uniformly positive. -/
theorem denominator_pos {u : ℝ} (hu : u ≤ 1) : 0 < 1 - beta * u := by
  norm_num [beta] at *
  linarith

/-- The reciprocal correction is between the uncorrected numerator and a fixed cap. -/
theorem reciprocal_bounds {f u : ℝ} (hf : 0 ≤ f ∧ f ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1) :
    1 - beta * f ≤ (1 - beta * f) / (1 - beta * u) ∧
      (1 - beta * f) / (1 - beta * u) ≤ 1 / (1 - beta) := by
  have hd := denominator_pos hu.2
  constructor
  · apply (le_div_iff₀ hd).mpr
    norm_num [beta] at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hf.2) hu.1]
  · apply (div_le_div_iff₀ hd (by norm_num [beta])).mpr
    norm_num [beta] at *
    nlinarith

/-- A pointwise reciprocal expansion whose expectation needs only two moments. -/
theorem reciprocal_majorant {f u : ℝ} (hf : 0 ≤ f ∧ f ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1) :
    (1 - beta * f) / (1 - beta * u) ≤
      1 + beta * (u - f) + beta ^ 2 / (1 - beta) * u ^ 2 := by
  apply (div_le_iff₀ (denominator_pos hu.2)).mpr
  norm_num [beta]
  nlinarith [mul_nonneg hf.1 hu.1, mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu.2)]

/-- Pointwise product majorant, keeping the favorable linear mean term. -/
theorem product_majorant {f u a b N : ℝ} (hf : 0 ≤ f ∧ f ≤ 1)
    (hu : 0 ≤ u ∧ u ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hN : N ≤ 1 - beta * a + beta ^ 2 / 2 * b) :
    N * ((1 - beta * f) / (1 - beta * u)) ≤
      1 + beta * (u - f) + beta ^ 2 / (1 - beta) * u ^ 2 -
        beta * (1 - beta * f) * a + beta ^ 2 / (2 * (1 - beta)) * b := by
  have hQ := reciprocal_bounds hf hu
  have hQ0 : 0 ≤ (1 - beta * f) / (1 - beta * u) := by
    apply div_nonneg
    · norm_num [beta]; linarith [hf.2]
    · exact (denominator_pos hu.2).le
  have hn := mul_le_mul_of_nonneg_right hN hQ0
  have hl := mul_le_mul_of_nonneg_right hQ.1 ha
  have hr := mul_le_mul_of_nonneg_right hQ.2 hb
  have hm := reciprocal_majorant hf hu
  norm_num [beta] at *
  nlinarith

/-- The reciprocal stochastic-weight estimate. No independence hypothesis is used. -/
theorem reciprocal_weight_bound {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (q f : Fin 2 → ℝ) (u : Ω → Fin 2 → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hws : ∑ ω, w ω = 1)
    (hq : ∀ i, 1 / 4 ≤ q i) (hqs : ∑ i, q i = 1)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hu : ∀ ω i, 0 ≤ u ω i ∧ u ω i ≤ 1)
    (hmean : ∀ i, f i ≤ expect w (fun ω => u ω i) ∧
      expect w (fun ω => u ω i) ≤ (1 + epsilon) * f i)
    (hsecond : ∀ i, expect w (fun ω => (u ω i) ^ 2) ≤ (1 + epsilon) * f i)
    (k : Fin 2) :
    expect w (fun ω =>
      (1 - beta * f k) * Real.sqrt (mix q (fun i => (1 - beta * u ω i) ^ 2)) /
        (1 - beta * u ω k)) ≤ 1 - theta * beta * mix q f := by
  have hq0 (i : Fin 2) : 0 ≤ q i := by linarith [hq i]
  have hfbar := mix_mem_unit hq0 hqs hf
  have hfk := coordinate_le_four_mix hq (fun i => (hf i).1) k
  have hmix : mix q f ≤ expect w (fun ω => mix q (u ω)) := by
    rw [expect_mix]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hmean i).1 (hq0 i))
  have hmix2 : expect w (fun ω => mix q (fun i => (u ω i) ^ 2)) ≤ (1 + epsilon) * mix q f := by
    rw [expect_mix]
    calc
      _ ≤ mix q (fun i => (1 + epsilon) * f i) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hsecond i) (hq0 i))
      _ = _ := by unfold mix; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have hp := expect_mono hw (fun ω => product_majorant (hf k) (hu ω k)
    (mix_mem_unit hq0 hqs (hu ω)).1
    (Finset.sum_nonneg (fun i _ => mul_nonneg (hq0 i) (sq_nonneg _)))
    (norm_le_linear hq0 hqs (u := u ω)))
  have he : expect w (fun ω =>
      1 + beta * (u ω k - f k) + beta ^ 2 / (1 - beta) * (u ω k) ^ 2 -
        beta * (1 - beta * f k) * mix q (u ω) +
        beta ^ 2 / (2 * (1 - beta)) * mix q (fun i => (u ω i) ^ 2)) =
      1 + beta * (expect w (fun ω => u ω k) - f k) +
        beta ^ 2 / (1 - beta) * expect w (fun ω => (u ω k) ^ 2) -
        beta * (1 - beta * f k) * expect w (fun ω => mix q (u ω)) +
        beta ^ 2 / (2 * (1 - beta)) * expect w (fun ω => mix q (fun i => (u ω i) ^ 2)) := by
    simp only [expect_add, expect_sub, expect_mul, expect_const w hws]
  have hp' : expect w (fun ω =>
      (1 - beta * f k) * Real.sqrt (mix q (fun i => (1 - beta * u ω i) ^ 2)) /
        (1 - beta * u ω k)) ≤
      1 + beta * (expect w (fun ω => u ω k) - f k) +
        beta ^ 2 / (1 - beta) * expect w (fun ω => (u ω k) ^ 2) -
        beta * (1 - beta * f k) * expect w (fun ω => mix q (u ω)) +
        beta ^ 2 / (2 * (1 - beta)) * expect w (fun ω => mix q (fun i => (u ω i) ^ 2)) := by
    have hp₂ := hp.trans_eq he
    convert hp₂ using 1
    congr 1
    funext ω
    ring
  have hneg := mul_le_mul_of_nonneg_left hmix
    (show 0 ≤ beta * (1 - beta * f k) by norm_num [beta]; nlinarith [(hf k).2])
  have hm := (hmean k).2
  have hs := hsecond k
  have hprod := mul_le_mul_of_nonneg_right (hf k).2 hfbar.1
  norm_num [beta, epsilon, theta] at *
  nlinarith

/-- The deterministic negative-side norm has the same potential saving. -/
theorem deterministic_weight_bound {q f : Fin 2 → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hqs : ∑ i, q i = 1)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    Real.sqrt (mix q (fun i => (1 - beta * f i) ^ 2)) ≤ 1 - theta * beta * mix q f := by
  have h := norm_le_linear hq hqs (u := f)
  have hsq : mix q (fun i => f i ^ 2) ≤ mix q f := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hq i)
    nlinarith [(hf i).1, (hf i).2]
  have hf0 := (mix_mem_unit hq hqs hf).1
  norm_num [beta, theta] at *
  linarith

end MonoidProduct.ColoredInversion.StochasticWeights
