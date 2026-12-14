import MonoidProduct.Dyck.Sharp.Corollaries

set_option linter.style.header false

/-!
# Superlogarithmic height gives exponent one

For any sequence of heights growing faster than log₂ n the ratio
log Q / log n tends to 1. For the language n ranges over even lengths.
-/
namespace MonoidProduct.DyckSharp

open QuantumQueryComplexity Filter Topology

private theorem exponent_one {len height : ℕ → ℕ} {q : ℕ → ℝ} {K : ℝ}
    (hl : Tendsto len atTop atTop)
    (hh : Tendsto (fun i => (height i : ℝ) / Real.logb 2 (len i)) atTop atTop)
    (hu : ∀ i, q i ≤ (len i : ℝ))
    (hd : ∀ i, 1 ≤ height i → 2 ≤ len i → ∀ ε : ℝ, 0 < ε →
      Real.sqrt (K / ε) * Real.logb 2 (len i) ≤ height i →
        7 / 704512 * (len i : ℝ) ^ (1 - ε) ≤ q i) :
    Tendsto (fun i => Real.log (q i) / Real.log (len i)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun i => Real.log (len i)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hl)
  have hconst := hlog.const_div_atTop (Real.log (7 / 704512))
  have hr (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in atTop, 7 / 704512 * (len i : ℝ) ^ (1 - ε) ≤ q i ∧ 1 < (len i : ℝ) := by
    filter_upwards [hl.eventually (eventually_ge_atTop 2),
      hh.eventually (eventually_ge_atTop (Real.sqrt (K / ε))),
      hh.eventually (eventually_gt_atTop 0)] with i hi hA h0
    have hi' : 1 < (len i : ℝ) := by exact_mod_cast hi
    have hp := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hi'
    have hx : (0 : ℝ) < height i := by
      simpa using (lt_div_iff₀ hp).mp h0
    exact ⟨hd i (by exact_mod_cast hx) hi ε hε ((le_div_iff₀ hp).mp hA), hi'⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let ε := (1 - a) / 2
    have hε : 0 < ε := by unfold ε; linarith
    filter_upwards [hr ε hε, hconst.eventually_const_lt (neg_neg_of_pos hε)]
      with i hi hc
    have hp : 0 < (len i : ℝ) := zero_lt_one.trans hi.2
    have hlog' := Real.log_pos hi.2
    have hq := Real.log_le_log (by positivity) hi.1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hp] at hq
    have hc' := (lt_div_iff₀ hlog').mp hc
    apply (lt_div_iff₀ hlog').mpr
    unfold ε at *
    linarith
  · intro b hb
    filter_upwards [hr 1 zero_lt_one] with i hi
    have hq : 0 < q i := lt_of_lt_of_le (by norm_num) hi.1
    refine lt_of_le_of_lt ?_ hb
    rw [div_le_iff₀ (Real.log_pos hi.2), one_mul]
    exact Real.log_le_log hq (hu i)

/-- At superlogarithmic height Dyck recognition on even lengths takes n^(1-o(1))
queries, expressed as convergence of the logarithmic exponent. -/
theorem language_log_exponent {h : ℕ → ℕ}
    (hh : Tendsto (fun i => (h i : ℝ) / Real.logb 2 (2 * i : ℕ)) atTop atTop) :
    Tendsto (fun i => Real.log (qQuery (dyck (h i) (2 * i)) (1 / 3)) /
      Real.log (2 * i : ℕ)) atTop (𝓝 1) := by
  refine exponent_one (K := 60000) (tendsto_atTop_mono (fun i => ?_) tendsto_id)
    hh ?_ (fun i hi hn _ he ht => language_near_linear (even_two_mul i) hi hn he ht)
  · change i ≤ 2 * i
    omega
  · intro i
    have hc := qQueryOn_le_card (id_det (dyck (h i) (2 * i))) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Fintype.card_fin] at hc
    exact_mod_cast hc

/-- At superlogarithmic height the full product takes n^(1-o(1)) queries. -/
theorem product_log_exponent {h : ℕ → ℕ}
    (hh : Tendsto (fun n => (h n : ℝ) / Real.logb 2 n) atTop atTop) :
    Tendsto (fun n => Real.log (qQuery
      (orderedProd : (Fin n → DyckNF (h n)) → DyckNF (h n)) (1 / 3)) /
      Real.log n) atTop (𝓝 1) := by
  refine exponent_one (K := 480000) tendsto_id hh ?_
    (fun _ hi hn _ he ht => product_near_linear hi hn he ht)
  intro n
  have hc := qQueryOn_le_card (id_det (orderedProd : (Fin n → DyckNF (h n)) → DyckNF (h n)))
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [Fintype.card_fin] at hc
  exact_mod_cast hc

end MonoidProduct.DyckSharp
