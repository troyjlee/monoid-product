import MonoidProduct.Tropical.WeightedGraph.Main
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.openClassical false

/-!
# Unconditional weighted lower bounds for long tropical products

The weighted incidence theorem is proved in the sibling WeightedGraph
directory. A single positive absolute constant works in the leading
factor and in the exponent of both query estimates.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

/-- The weighted single-entry lower bound on a finite promise. -/
theorem weighted_entry_score : ∃ (c : ℝ) (r₀ : ℕ), 0 < c ∧ ScoreEstimate c 2 r₀ := by
  obtain ⟨_,G⟩ := WeightedGraph.Lower.weighted_collision.family
  exact G.estimate

/-- The exponent is nonnegative as soon as the input reaches the
corresponding power of the width. -/
lemma gain_nonneg {k n a : ℕ} (hk : 2 ≤ k) (hn : k ^ a ≤ n) : 0 ≤ gain a k n := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ht := lg_mono (by positivity : 0 < (k : ℝ) ^ a)
    (show (k : ℝ) ^ a ≤ n by exact_mod_cast hn)
  rw [lg, logb_pow] at ht
  have hl : 0 ≤ lg (lg k) := logb_nonneg (by norm_num) (lg_ge_one (by exact_mod_cast hk))
  exact le_min (sub_nonneg.mpr ht) (le_min (sqrt_nonneg _) (div_nonneg (sq_nonneg _) hl))

private lemma same_constant {c : ℝ} {a k n : ℕ} (hc : 0 < c) (hk : 2 ≤ k) (hn : k ^ a ≤ n) :
    c / 20000 * √((n : ℝ) * k ^ a) * (2 : ℝ) ^ (c / 20000 * gain a k n) ≤
      c / 20000 * √((n : ℝ) * k ^ a) * (2 : ℝ) ^ (c / 4 * gain a k n) := by
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (by linarith) (gain_nonneg hk hn))) (by positivity)

/-- Both weighted lower bounds in the tropical batching theorem. A whole
matrix is returned per query. At most 3k letters suffice, with k and n
fixed before the alphabet is chosen. All finite entries of the letters
are integers. -/
theorem weighted_lower_bounds :
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧
      (∀ k n : ℕ, k₀ ≤ k → k ^ 3 ≤ n →
        ∃ F : Finset (UTrop k), F.card ≤ 3 * k ∧ (∀ M ∈ F, Integral M) ∧
          c * √((n : ℝ) * k ^ 3) * (2 : ℝ) ^ (c * gain 3 k n) ≤
            (qQuery (product F n) (1 / 3) : ℝ)) ∧
      (∀ (k n : ℕ) [NeZero k], k₀ ≤ k → k ^ 2 ≤ n →
        ∃ F : Finset (UTrop k), F.card ≤ 3 * k ∧ (∀ M ∈ F, Integral M) ∧
          c * √((n : ℝ) * k ^ 2) * (2 : ℝ) ^ (c * gain 2 k n) ≤
            (qQuery (fun x => (product F n x).val 0) (1 / 3) : ℝ)) := by
  obtain ⟨c,k₀,hc,hf,hr⟩ := WeightedGraph.Lower.weighted_collision.bounds
  refine ⟨c / 20000,max 2 k₀,by positivity,?_,?_⟩
  · intro k n hk hn
    obtain ⟨F,hF,hi,hq⟩ := hf k n (by omega) hn
    exact ⟨F,hF,hi,(same_constant hc (by omega : 2 ≤ k) hn).trans hq⟩
  · intro k n _ hk hn
    obtain ⟨F,hF,hi,hq⟩ := hr k n (by omega) hn
    exact ⟨F,hF,hi,(same_constant hc (by omega : 2 ≤ k) hn).trans hq⟩

/-- Unconditional lower bound for the exact first-to-last product entry
for every sufficiently large k and all n ≥ k. -/
theorem weighted_corner_lower :
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧ ∀ (k n : ℕ) [NeZero k], k₀ ≤ k → k ≤ n →
      ∃ F : Finset (UTrop k), F.card ≤ 2 * k ∧ (∀ M ∈ F, Integral M) ∧
        c * √((n : ℝ) * k) * (2 : ℝ) ^ (c * gain 1 k n) ≤
          (qQuery (fun x => (product F n x).val 0 ⊤) (1 / 3) : ℝ) := by
  obtain ⟨c,r₀,hc,H⟩ := weighted_entry_score
  refine ⟨c / 20000,max 256 (2 * r₀),by positivity,?_⟩
  intro k n _ hk hn
  let d := k / 2
  let m := n - 2
  have hd : 2 * d ≤ k := by unfold d; omega
  have hkd : k ≤ 3 * d := by unfold d; omega
  have hm : d ≤ m := by unfold m; omega
  obtain ⟨X,I,S,hX,hX',hx,hI,hI',hS,R,r,G,w,i,j,hv,hr,hg,hw,he⟩ :=
    H d m (by unfold d; omega) hm
  obtain ⟨F,hF,hi,hq⟩ := corner_qQuery R G w hv i j (k := k) (by omega)
    (n := n) (by unfold m at hw; omega)
  have hn' : k ^ 1 ≤ n := by simpa
  have hl : 2 * 1 * d ≤ k ^ 1 := by simpa
  have hu : k ^ 1 ≤ 1728 * 1 * d := by rw [pow_one]; omega
  have hs := scale_packet hc.le (by omega : 256 ≤ k) (by omega : d ≤ k) (by omega) hm
    (by omega : 1 ≤ n) (by decide : 1 ≤ 3) (by unfold m; omega) hl hu he
  rw [Nat.cast_one, one_mul] at hs
  refine ⟨F,by omega,hi,?_⟩
  simpa only [pow_one] using
    (same_constant hc (by omega : 2 ≤ k) hn').trans (hs.trans hq)

end MonoidProduct.Tropical.LongProduct
