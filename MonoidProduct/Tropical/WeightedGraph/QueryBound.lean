import MonoidProduct.Tropical.WeightedGraph.QueryCount

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
Adapted from QuantumQueryProblems.GraphCollision.Lower.QueryBound at 5be4aff2.

# Combining the nine query cases with unequal prices

Scale the correction C by β = boost F r p. Three terms change. The two
point terms cost at most β times the old bound and the line term has
squared coefficient β² r ≤ p. Consequently the norm bound for a point
is 10 β while that for a line remains 10.
-/

namespace MonoidProduct.Tropical.WeightedGraph.Lower

open Finset Matrix MonoidProduct.Tropical.WeightedGraph
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## Combining the cases -/

/-- `(a₁ + ⋯ + a₅)² ≤ 5 (a₁² + ⋯ + a₅²)`, summed over the rows. -/
private lemma qb_sum_sq_add5 {ι : Type*} [Fintype ι] (a b c d e : ι → ℝ) :
    ∑ y, (a + b + c + d + e) y ^ 2 ≤
      5 * (∑ y, a y ^ 2 + ∑ y, b y ^ 2 + ∑ y, c y ^ 2 + ∑ y, d y ^ 2 + ∑ y, e y ^ 2) := by
  have key : ∀ y, (a + b + c + d + e) y ^ 2 ≤
      5 * (a y ^ 2 + b y ^ 2 + c y ^ 2 + d y ^ 2 + e y ^ 2) := by
    intro y
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (a y - b y), sq_nonneg (a y - c y), sq_nonneg (a y - d y),
      sq_nonneg (a y - e y), sq_nonneg (b y - c y), sq_nonneg (b y - d y),
      sq_nonneg (b y - e y), sq_nonneg (c y - d y), sq_nonneg (c y - e y),
      sq_nonneg (d y - e y)]
  calc ∑ y, (a + b + c + d + e) y ^ 2
      ≤ ∑ y, 5 * (a y ^ 2 + b y ^ 2 + c y ^ 2 + d y ^ 2 + e y ^ 2) :=
        Finset.sum_le_sum fun y _ => key y
    _ = _ := by rw [← Finset.mul_sum]; simp only [Finset.sum_add_distrib]

/-- `(a₁ + ⋯ + a₄)² ≤ 4 (a₁² + ⋯ + a₄²)`, summed over the rows. -/
private lemma qb_sum_sq_add4 {ι : Type*} [Fintype ι] (a b c d : ι → ℝ) :
    ∑ y, (a + b + c + d) y ^ 2 ≤
      4 * (∑ y, a y ^ 2 + ∑ y, b y ^ 2 + ∑ y, c y ^ 2 + ∑ y, d y ^ 2) := by
  have key : ∀ y, (a + b + c + d) y ^ 2 ≤ 4 * (a y ^ 2 + b y ^ 2 + c y ^ 2 + d y ^ 2) := by
    intro y
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (a y - b y), sq_nonneg (a y - c y), sq_nonneg (a y - d y),
      sq_nonneg (b y - c y), sq_nonneg (b y - d y), sq_nonneg (c y - d y)]
  calc ∑ y, (a + b + c + d) y ^ 2
      ≤ ∑ y, 4 * (a y ^ 2 + b y ^ 2 + c y ^ 2 + d y ^ 2) :=
        Finset.sum_le_sum fun y _ => key y
    _ = _ := by rw [← Finset.mul_sum]; simp only [Finset.sum_add_distrib]

private theorem scale_energy {Y Z : Type} [Fintype Y] [Fintype Z] (b : ℝ)
    {M : Matrix Y Z ℝ} {f : Z → ℝ} {u : ℝ}
    (h : ∑ y, (M *ᵥ f) y ^ 2 ≤ u) :
    ∑ y, ((b • M) *ᵥ f) y ^ 2 ≤ b ^ 2 * u := by
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg b)

private theorem inflate_energy {Y : Type} [Fintype Y] {b : ℝ} (hb : 1 ≤ b)
    {f : Y → ℝ} {u : ℝ} (h : ∑ y, f y ^ 2 ≤ u) :
    ∑ y, f y ^ 2 ≤ b ^ 2 * u :=
  h.trans (le_mul_of_one_le_left (le_trans (by positivity) h) (one_le_pow₀ hb))

/-- **Lemma 6.9, point queries** [CGKLPZ26]: the five contributions, combined. -/
theorem queryErr_point_weighted {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hb : 1 ≤ boost F r p) (u : F × F)
    (f : NegIdx F → ℝ) :
    ∑ y, (queryErr F r p (Sum.inl u) *ᵥ f) y ^ 2 ≤
      5 * (boost F r p) ^ 2 * ∑ i, (1 + p * i.1.1.card +
        (Fintype.card F : ℝ) ^ 2 * p ^ 2 * r ^ 2 * (i.1.1.card : ℝ) ^ 2 +
        (Fintype.card F : ℝ) * p ^ 2 * i.1.2.card +
        8 * (Fintype.card F : ℝ) * p * r * i.1.2.card) * f i ^ 2 := by
  rw [queryErr_point_eq hr0 hr1 hp0 hp1 u, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.add_mulVec, Matrix.add_mulVec]
  refine (qb_sum_sq_add5 _ _ _ _ _).trans ?_
  have h1 := scale_energy (boost F r p) (errPtPlanted_weighted hr0 hr1 hp0 hp1 u f)
  have h2 := inflate_energy hb (errPtRemoval_weighted hr0 hr1 hp0 hp1 u f)
  have h3 := inflate_energy hb (errPtEmpty_weighted hr0 hr1 hp0 hp1 u f)
  have h4 := inflate_energy hb (errPtNonempty_weighted hr0 hr1 hp0 hp1 u f)
  have h5 := scale_energy (boost F r p) (errPtOff_weighted hr0 hr1 hp0 hp1 u f)
  simp only [add_mul, one_mul, Finset.sum_add_distrib]
  linarith

/-- **Lemma 6.9, line queries** [CGKLPZ26]: the four contributions, combined. -/
theorem queryErr_line_weighted {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hbr : boost F r p ^ 2 * r ≤ p) (h : F × F)
    (f : NegIdx F → ℝ) :
    ∑ y, (queryErr F r p (Sum.inr h) *ᵥ f) y ^ 2 ≤
      4 * ∑ i, (1 + p * i.1.2.card + (Fintype.card F : ℝ) * p * r ^ 2 * (i.1.1.card : ℝ) ^ 2 +
        p * i.1.2.card) * f i ^ 2 := by
  rw [queryErr_line_eq hr0 hr1 hp0 hp1 h, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.add_mulVec]
  refine (qb_sum_sq_add4 _ _ _ _).trans ?_
  have h1 := errLnPlanted_weighted hp0 hp1 h f
  have h2 := errLnNonempty_weighted hr0 hr1 hp0 hp1 h f
  have h3 := errLnEmpty_weighted hr0 hr1 hp0 hp1 h f
  have h4 := scale_energy (boost F r p) (errLnThrough_weighted hr0 hr1 hp0 hp1 h f)
  have h5 : (boost F r p) ^ 2 * ∑ i, r * i.1.2.card * f i ^ 2 ≤
      ∑ i, p * i.1.2.card * f i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc, ← mul_assoc]
    gcongr
  simp only [add_mul, one_mul, Finset.sum_add_distrib]
  linarith

/-- The point weight of Lemma 6.9 is at most `5 (1 + q p² (s + t))²`, when `r ≤ p` and
`1 ≤ q p`. -/
private lemma qb_point_weight_le {q p r s t : ℝ} (hp0 : 0 < p) (hr0 : 0 < r) (hrp : r ≤ p)
    (hqp : 1 ≤ q * p) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    5 * (1 + p * s + q ^ 2 * p ^ 2 * r ^ 2 * s ^ 2 + q * p ^ 2 * t + 8 * q * p * r * t) ≤
      25 * (1 + q * p ^ 2 * (s + t)) ^ 2 := by
  have hq0 : 0 ≤ q := by
    by_contra hq
    push Not at hq
    nlinarith
  have h1 : p * s ≤ q * p ^ 2 * s := by
    nlinarith [mul_nonneg (mul_nonneg hp0.le hs) (sub_nonneg.mpr hqp)]
  have h2 : q ^ 2 * p ^ 2 * r ^ 2 * s ^ 2 ≤ (q * p ^ 2 * s) ^ 2 := by
    have hr2 : r ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hr0.le hrp 2
    nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg (q * p * s))]
  have h3 : 8 * q * p * r * t ≤ 8 * q * p ^ 2 * t := by
    nlinarith [mul_le_mul_of_nonneg_left hrp (mul_nonneg (mul_nonneg hq0 hp0.le) ht)]
  have hx : 0 ≤ q * p ^ 2 * s := by positivity
  have hy : 0 ≤ q * p ^ 2 * t := by positivity
  nlinarith [mul_nonneg hx hy, sq_nonneg (q * p ^ 2 * s), sq_nonneg (q * p ^ 2 * t)]

/-- The line weight of Lemma 6.9 is at most `4 (1 + q p² (s + t))²`, when `r ≤ p` and
`1 ≤ q p`. -/
private lemma qb_line_weight_le {q p r s t : ℝ} (hp0 : 0 < p) (hr0 : 0 < r) (hrp : r ≤ p)
    (hqp : 1 ≤ q * p) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    4 * (1 + p * t + q * p * r ^ 2 * s ^ 2 + p * t) ≤ 25 * (1 + q * p ^ 2 * (s + t)) ^ 2 := by
  have hq0 : 0 ≤ q := by
    by_contra hq
    push Not at hq
    nlinarith
  have h1 : p * t ≤ q * p ^ 2 * t := by
    nlinarith [mul_nonneg (mul_nonneg hp0.le ht) (sub_nonneg.mpr hqp)]
  have h2 : q * p * r ^ 2 * s ^ 2 ≤ (q * p ^ 2 * s) ^ 2 := by
    have hr2 : r ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hr0.le hrp 2
    have hp2 : p ^ 2 ≤ q * p ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left hqp (sq_nonneg p)]
    nlinarith [mul_le_mul_of_nonneg_left (hr2.trans hp2)
      (mul_nonneg (mul_nonneg hq0 hp0.le) (sq_nonneg s))]
  have hx : 0 ≤ q * p ^ 2 * s := by positivity
  have hy : 0 ≤ q * p ^ 2 * t := by positivity
  nlinarith [mul_nonneg hx hy, sq_nonneg (q * p ^ 2 * s), sq_nonneg (q * p ^ 2 * t)]

/-- Price multiplier for the unnormalized adversary. -/
def price (r p : ℝ) (v : IncVertex F) : ℝ :=
  Sum.elim (fun _ => boost F r p) (fun _ => 1) v

/-- Uniform energy bound, retaining the price of the queried vertex. -/
theorem queryErr_weighted_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hb : 1 ≤ boost F r p) (hbr : boost F r p ^ 2 * r ≤ p)
    (hrp : r ≤ p) (hqp : 1 ≤ (Fintype.card F : ℝ) * p) (v : IncVertex F) (f : NegIdx F → ℝ) :
    ∑ y, (queryErr F r p v *ᵥ f) y ^ 2 ≤
      25 * price r p v ^ 2 *
        ∑ i, (1 + (Fintype.card F : ℝ) * p ^ 2 * (i.1.1.card + i.1.2.card)) ^ 2 * f i ^ 2 := by
  rcases v with u | h
  · simp only [price, Sum.elim_inl]
    refine (queryErr_point_weighted hr0 hr1 hp0 hp1 hb u f).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hw := qb_point_weight_le hp0 hr0 hrp hqp (s := (i.1.1.card : ℝ))
      (t := (i.1.2.card : ℝ)) (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hw
      (mul_nonneg (sq_nonneg (boost F r p)) (sq_nonneg (f i)))]
  · simp only [price, Sum.elim_inr, one_pow, mul_one]
    refine (queryErr_line_weighted hr0 hr1 hp0 hp1 hbr h f).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hw := qb_line_weight_le hp0 hr0 hrp hqp (s := (i.1.1.card : ℝ))
      (t := (i.1.2.card : ℝ)) (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg (f i))]

/-! ## The column weight -/

/-- **The column weight** [CGKLPZ26, Section 6.2]: if `k c ≤ 2`, then
`d_{S,T} (1 + c (|S| + |T|)) ≤ 2`, where `d_{S,T} = k/(k + |S| + |T|)`. -/
theorem weight_mul_le_two {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : 0 ≤ c) (hkc : (k : ℝ) * c ≤ 2)
    (i : NegIdx F) :
    (k : ℝ) / (k + i.1.1.card + i.1.2.card) * (1 + c * (i.1.1.card + i.1.2.card)) ≤ 2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn : (0 : ℝ) ≤ i.1.1.card + i.1.2.card := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hcn : 0 ≤ c * ((i.1.1.card : ℝ) + i.1.2.card) := mul_nonneg hc hn
  nlinarith [mul_le_mul_of_nonneg_right hkc hn, hcn]

/-- The diagonal weight absorbs the source-size dependence of the bound. -/
theorem norm_queryErr_mul_weightD_le {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hb : 1 ≤ boost F r p) (hbr : boost F r p ^ 2 * r ≤ p)
    (hrp : r ≤ p) (hqp : 1 ≤ (Fintype.card F : ℝ) * p) {k : ℕ} (hk : 0 < k)
    (hkqp : (k : ℝ) * Fintype.card F * p ^ 2 ≤ 2) (v : IncVertex F) :
    ‖queryErr F r p v * weightD F k‖ ≤ 10 * price r p v := by
  have hv : 0 < price r p v := by
    cases v <;> simp only [price, Sum.elim_inl, Sum.elim_inr] <;> linarith
  have hc : 0 ≤ (Fintype.card F : ℝ) * p ^ 2 := by positivity
  have hkc : (k : ℝ) * ((Fintype.card F : ℝ) * p ^ 2) ≤ 2 := by rw [← mul_assoc]; exact hkqp
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  change ‖(EuclideanSpace.equiv _ ℝ).symm ((queryErr F r p v * weightD F k) *ᵥ x)‖ ≤
    10 * price r p v * ‖x‖
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  change ∑ y, ‖((queryErr F r p v * weightD F k) *ᵥ x) y‖ ^ 2 ≤ _
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← Matrix.mulVec_mulVec]
  refine (queryErr_weighted_le hr0 hr1 hp0 hp1 hb hbr hrp hqp v _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [weightD, mulVec_diagonal]
  set d := (k : ℝ) / (k + i.1.1.card + i.1.2.card)
  set W := 1 + (Fintype.card F : ℝ) * p ^ 2 * (i.1.1.card + i.1.2.card)
  have hw : d * W ≤ 2 := weight_mul_le_two hk hc hkc i
  have hw0 : 0 ≤ d * W := by positivity
  have h4 : (d * W) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hw0 hw 2
  rw [mul_pow (10 : ℝ)]
  nlinarith [mul_le_mul_of_nonneg_right h4
    (mul_nonneg (sq_nonneg (price r p v)) (sq_nonneg (x.ofLp i)))]

end

end MonoidProduct.Tropical.WeightedGraph.Lower
