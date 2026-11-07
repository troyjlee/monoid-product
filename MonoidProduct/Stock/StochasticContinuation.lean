import MonoidProduct.Stock.StochasticWeights

set_option linter.style.header false

/-!
# Actual norm weights and averaged continuation loads

The weights are fixed by the full shared auxiliary label. The selected positive
child is fixed independently of the auxiliary outcomes. These identities connect
the abstract moment estimate to the precise squared loads of `erasureFamily`.
-/
namespace MonoidProduct.ColoredInversion.StochasticWeights
open scoped BigOperators

/-- Normalizing Euclidean norm of the two perturbed physical-length weights. -/
noncomputable def weightNorm (q u : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (mix q (fun i => (1 - beta * u i) ^ 2))

/-- The positive norm weight of one child, normalized to squared sum one. -/
noncomputable def gamma (q u : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  Real.sqrt (q i) * (1 - beta * u i) / weightNorm q u

/-- The normalization never approaches zero on valid auxiliary samples. -/
theorem weightNorm_lower {q u : Fin 2 → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hqs : ∑ i, q i = 1) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    1 - beta ≤ weightNorm q u := by
  have hs : (1 - beta) ^ 2 ≤ mix q (fun i => (1 - beta * u i) ^ 2) := by
    calc
      _ = ∑ i, q i * (1 - beta) ^ 2 := by rw [← Finset.sum_mul, hqs, one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hq i)
        have hi := hu i
        norm_num [beta] at *
        nlinarith
  have hnon : 0 ≤ mix q (fun i => (1 - beta * u i) ^ 2) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hq i) (sq_nonneg _))
  have he := Real.sq_sqrt hnon
  have hn := Real.sqrt_nonneg (mix q (fun i => (1 - beta * u i) ^ 2))
  unfold weightNorm
  have hb : 0 < 1 - beta := by norm_num [beta]
  nlinarith

/-- Nonempty child proportions have strictly positive weights. -/
theorem gamma_pos {q u : Fin 2 → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hqs : ∑ i, q i = 1) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (i : Fin 2) (hi : 0 < q i) : 0 < gamma q u i := by
  apply div_pos (mul_pos (Real.sqrt_pos.mpr hi) (denominator_pos (hu i).2))
  have h := weightNorm_lower hq hqs hu
  have hb : 0 < 1 - beta := by norm_num [beta]
  linarith

/-- The actual norm weights have squared sum exactly one. -/
theorem gamma_sq_sum {q u : Fin 2 → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hqs : ∑ i, q i = 1) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    (∑ i, gamma q u i ^ 2) = 1 := by
  have hn0 : 0 < weightNorm q u := by
    have h := weightNorm_lower hq hqs hu
    have hb : 0 < 1 - beta := by norm_num [beta]
    linarith
  have hs : weightNorm q u ^ 2 = mix q (fun i => (1 - beta * u i) ^ 2) :=
    Real.sq_sqrt (Finset.sum_nonneg (fun i _ => mul_nonneg (hq i) (sq_nonneg _)))
  simp only [gamma, div_pow, mul_pow, Real.sq_sqrt (hq _), ← Finset.sum_div]
  change mix q (fun i => (1 - beta * u i) ^ 2) / weightNorm q u ^ 2 = 1
  rw [← hs, div_self (pow_ne_zero 2 hn0.ne')]

/-- Negative-side continuation is at most the unperturbed profile's Euclidean norm. -/
theorem negative_continuation_le {q f u : Fin 2 → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hqs : ∑ i, q i = 1) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    (∑ i, gamma q u i * (Real.sqrt (q i) * (1 - beta * f i))) ≤
      Real.sqrt (mix q (fun i => (1 - beta * f i) ^ 2)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (gamma q u)
    (fun i => Real.sqrt (q i) * (1 - beta * f i))
  rw [gamma_sq_sum hq hqs hu, one_mul] at hcs
  have he : (∑ i, (Real.sqrt (q i) * (1 - beta * f i)) ^ 2) =
      mix q (fun i => (1 - beta * f i) ^ 2) := by
    simp only [mul_pow, Real.sq_sqrt (hq _), mix]
  rw [he] at hcs
  have hn : 0 ≤ mix q (fun i => (1 - beta * f i) ^ 2) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hq i) (sq_nonneg _))
  have hs := Real.sq_sqrt hn
  have hp := Real.sqrt_nonneg (mix q (fun i => (1 - beta * f i) ^ 2))
  nlinarith

/-- Positive reciprocal scaling is exactly the expression controlled by the
moment lemma, with no extra dimension or composition constant. -/
theorem positive_continuation_eq {q f u : Fin 2 → ℝ} (k : Fin 2) (hqk : 0 < q k) :
    (Real.sqrt (q k) * (1 - beta * f k)) / gamma q u k =
      (1 - beta * f k) * weightNorm q u / (1 - beta * u k) := by
  unfold gamma
  have hne := (Real.sqrt_pos.mpr hqk).ne'
  field_simp

/-- Every negative input has the deterministic potential saving, for each
auxiliary outcome, before averaging. -/
theorem negative_continuation_saving {q f u : Fin 2 → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hqs : ∑ i, q i = 1) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    (∑ i, gamma q u i * (Real.sqrt (q i) * (1 - beta * f i))) ≤
      1 - theta * beta * mix q f :=
  (negative_continuation_le hq hqs hu).trans (deterministic_weight_bound hq hqs hf)

/-- The selected positive child's actual reciprocal-weighted profile has the
same saving after averaging the actual auxiliary distribution. -/
theorem positive_continuation_saving {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (q f : Fin 2 → ℝ) (u : Ω → Fin 2 → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hws : ∑ ω, w ω = 1)
    (hq : ∀ i, 1 / 4 ≤ q i) (hqs : ∑ i, q i = 1)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hu : ∀ ω i, 0 ≤ u ω i ∧ u ω i ≤ 1)
    (hmean : ∀ i, f i ≤ expect w (fun ω => u ω i) ∧
      expect w (fun ω => u ω i) ≤ (1 + epsilon) * f i)
    (hsecond : ∀ i, expect w (fun ω => (u ω i) ^ 2) ≤ (1 + epsilon) * f i)
    (k : Fin 2) :
    expect w (fun ω => (Real.sqrt (q k) * (1 - beta * f k)) / gamma q (u ω) k) ≤
      1 - theta * beta * mix q f := by
  simp_rw [positive_continuation_eq k (show 0 < q k by linarith [hq k])]
  exact reciprocal_weight_bound w q f u hw hws hq hqs hf hu hmean hsecond k

end MonoidProduct.ColoredInversion.StochasticWeights
