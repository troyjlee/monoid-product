import MonoidProduct.Tropical.WeightedGraph.Parameters

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Normalizing the weighted incidence adversary

The rectangular matrix is normalized to half of each query price so
that adjoining its transpose costs at most the full price.
-/

noncomputable section
namespace MonoidProduct.Tropical.WeightedGraph.Lower
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {e k : ℕ} {r p u : ℝ}

/-- The scaled correction has coefficient q^(1/24). -/
theorem Prices.boost_eq (h : Prices e (Fintype.card F) u r p k) :
    boost F r p = u ^ 2 := by
  have hr := h.linePos
  have hp := h.pointPos
  have hr' : 0 < 1 - r := by linarith [h.lineSmall]
  rw [boost, div_eq_iff (Real.sqrt_pos.mpr hr).ne']
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, ← pow_mul, pow_mul', Real.sq_sqrt hp.le, Real.sq_sqrt hr'.le,
    mul_pow, Real.sq_sqrt hr.le, h.balance]

private lemma ratio_inequality {a b c A T K : ℝ}
    (hT : 0 ≤ T) (hb : 1 ≤ b) (hA : 0 ≤ A) (hK : 0 < K)
    (hnum : T ≤ 32 * A) (hcom : T * c ≤ 4 * K)
    (h : a ≤ 10 * b + A * c / K) : a * T ≤ 324 * b * A := by
  have hc : A * c / K * T ≤ 4 * A := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK]
    linarith [mul_le_mul_of_nonneg_left hcom hA]
  linarith [mul_le_mul_of_nonneg_right h hT, mul_le_mul_of_nonneg_left hnum
    (show 0 ≤ b by linarith), le_mul_of_one_le_left hA hb]

private lemma Prices.ratio (h : Prices e (Fintype.card F) u r p k) (v : IncVertex F) :
    ‖adversaryGamma F r p k ⊙ queryMask F v‖ * (Fintype.card F * √(e : ℝ) * u ^ 2) ≤
      324 * price r p v * ‖adversaryGamma F r p k‖ := by
  obtain ⟨hp,hb,hrp,hq,hk,hkq⟩ := h.conditions
  have hr := h.linePos
  have hr' : r < 1 := by linarith [h.lineSmall]
  have hu : 1 ≤ u := by linarith [h.exponent, h.large]
  have h₁ : 1 ≤ boost F r p := h.boost_eq.symm ▸ one_le_pow₀ hu
  have h₂ : boost F r p ^ 2 * r ≤ p := by rw [h.boost_eq]; exact hb
  have h₃ : 1 ≤ price r p v := by
    cases v
    · exact h₁
    · exact le_rfl
  apply ratio_inequality (by positivity) h₃ (norm_nonneg _) (by exact_mod_cast hk)
    _ h.commutator
  · refine (norm_hadamard_queryMask_le_count hr hr' h.pointPos hp hrp hk v).trans ?_
    exact add_le_add_left
      (norm_queryErr_mul_weightD_le hr hr' h.pointPos hp h₁ h₂ hrp hq hk hkq v) _
  · exact h.numerator.trans (mul_le_mul_of_nonneg_left
      (sqrt_le_norm_adversaryGamma hr hr' h.pointPos hp hk) (by norm_num))

/-- A positive-by-negative input matrix for incidence, with half-price
filter bounds on both sides and norm at least q √e / 648. -/
theorem weighted_rectangle (he : 40000 ≤ e) (hq : Fintype.card F = 2 ^ e) :
    ∃ Γ : Matrix (Σ i : IncEdge F, PosSupp i) (NegSupp F) ℝ,
      Fintype.card F * √(e : ℝ) / 648 ≤ ‖Γ‖ ∧
      (∀ a : F × F, ‖Γ ⊙ queryMask F (.inl a)‖ ≤ 1 / 2) ∧
      (∀ l : F × F, ‖Γ ⊙ queryMask F (.inr l)‖ ≤
        ((2 : ℝ) ^ e) ^ ((-1 : ℝ) / 24) / 2) := by
  obtain ⟨u,r,p,k,h⟩ := choose_prices he hq
  let A := adversaryGamma F r p k
  let B := (Fintype.card F : ℝ) * √(e : ℝ)
  have hu : 1 ≤ u := by linarith [h.exponent,h.large]
  have hu' : 0 < u := by linarith
  have he' : 0 < (e : ℝ) := by linarith [h.large]
  have hq' : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hB : 0 < B := by unfold B; positivity
  have ha : 0 < ‖A‖ := by
    obtain ⟨hp,_,_,_,hk,_⟩ := h.conditions
    have hn : B * u ^ 2 ≤ 32 * ‖A‖ :=
      h.numerator.trans (mul_le_mul_of_nonneg_left
        (sqrt_le_norm_adversaryGamma h.linePos (by linarith [h.lineSmall]) h.pointPos hp hk)
        (by norm_num))
    nlinarith [show 0 < B * u ^ 2 by positivity]
  let c := B / (648 * ‖A‖)
  have hc : 0 < c := by unfold c; positivity
  have hprice (v : IncVertex F) : ‖(c • A) ⊙ queryMask F v‖ ≤ price r p v / u ^ 2 / 2 := by
    rw [smul_hadamard, norm_smul, Real.norm_of_nonneg hc.le]
    unfold c
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num),
      div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    unfold B A
    linarith [h.ratio v]
  refine ⟨c • A,?_,?_,?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hc.le]
    change B / 648 ≤ _
    unfold c
    exact le_of_eq (by field_simp)
  · intro a
    have ht := hprice (.inl a)
    change _ ≤ boost F r p / u ^ 2 / 2 at ht
    rwa [h.boost_eq, div_self (by positivity)] at ht
  · intro l
    rw [scale_price, ← h.unit]
    exact hprice (.inr l)

end MonoidProduct.Tropical.WeightedGraph.Lower
