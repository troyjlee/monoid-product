import MonoidProduct.Tropical.LongProduct.GraphScale
import MonoidProduct.Tropical.LongProduct.Score
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.openClassical false

/-!
# From one weighted graph per scale to the three-term lower bound

All tropical programs, the packing argument, and the choices of integer
parameters are internal to the proof. The remaining hypothesis concerns
only adversary matrices for Boolean graph collision.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {j j₀ k n : ℕ} {X B : ℝ}

/-- A family of weighted bipartite graph witnesses. At scale j the two
sides have at most 2^(24 j 2^j) vertices each. The cheaper-side price
is 2^(-j 2^j / 2) and the normalized gain is 2^(j/2). -/
def GraphFamily (j₀ : ℕ) : Prop :=
  ∀ j : ℕ, j₀ ≤ j → ∃ (d : ℕ) (E : Fin d → Fin d → Prop),
    1 ≤ d ∧ (d : ℝ) ≤ side j ∧ HasGain E (bonus j) (2 ^ j)

private lemma dyadic_copies (hk : 1 ≤ k) (hx : X ≤ lg k) :
    ∃ s : ℕ, 1 ≤ s ∧ (s : ℝ) ≤ k / (2 : ℝ) ^ X ∧ (k : ℝ) ≤ 2 * s * 2 ^ X := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let s := ⌊(k : ℝ) / 2 ^ X⌋₊
  have hs : 0 < s := by
    apply Nat.floor_pos.mpr
    rw [le_div_iff₀ (by positivity), one_mul]
    exact (rpow_le_rpow_of_exponent_le (by norm_num) hx).trans_eq
      (rpow_logb (by norm_num) (by norm_num) hk')
  refine ⟨s,hs,Nat.floor_le (by positivity),?_⟩
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hh : (k : ℝ) / 2 ^ X < s + 1 := Nat.lt_floor_add_one _
  exact (div_le_iff₀ (by positivity)).mp (by linarith)

private lemma copy_loss {s : ℕ} (hx : 0 ≤ X) (hs : (k : ℝ) ≤ 2 * s * 2 ^ X) :
    √((n : ℝ) * k) ≤ 2 * (2 : ℝ) ^ X * √((n : ℝ) * s) := by
  have ht := one_le_rpow (show (1 : ℝ) ≤ 2 by norm_num) hx
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [mul_pow, sq_sqrt (by positivity)]
  have he : (k : ℝ) ≤ (2 * (2 : ℝ) ^ X) ^ 2 * s := by
    nlinarith [mul_le_mul_of_nonneg_right (show 2 * (2 : ℝ) ^ X ≤
      (2 * (2 : ℝ) ^ X) ^ 2 by nlinarith) (Nat.cast_nonneg (α := ℝ) s)]
  nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n)]

/-- Round the number of disjoint copies and absorb the corresponding
square-root loss in the per-copy gain. -/
theorem GraphFamily.scaled (G : GraphFamily j₀) (hj : j₀ ≤ j) (hj' : 6 ≤ j)
    (hk : 1 ≤ k) (hn : k ≤ n) (hx : 0 ≤ X) (hx' : X ≤ lg k)
    (hf : feasible X (lg n - lg k) j) :
    Score k n (√((n : ℝ) * k) * 2 ^ (X * skip j / 16)) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (hk.trans hn)
  obtain ⟨s,hs,hs',hs''⟩ := dyadic_copies hk hx'
  have hsp : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hk₁ := (le_div_iff₀ (by positivity)).mp hs'
  obtain ⟨d,E,hd,hd',hE⟩ := G j hj
  obtain ⟨h,hw,ht,hg⟩ := choose_depth hj' hf hd'
  have hwidth : (s : ℝ) * ((2 * (d : ℝ) + 4) * growth j ^ (h + 2 ^ j) + 1) + 1 ≤ k := by
    linarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) s)]
  have htime : 11 * (s * (2 * d) ^ h) ≤ n := by
    rw [rpow_sub (by norm_num), lg, rpow_logb (by norm_num) (by norm_num) hn',
      rpow_logb (by norm_num) (by norm_num) hk'] at ht
    have hsk : (s : ℝ) ≤ k := by
      nlinarith [mul_le_mul_of_nonneg_left (one_le_rpow (show (1 : ℝ) ≤ 2 by norm_num) hx)
        (Nat.cast_nonneg (α := ℝ) s)]
    have hstep := mul_le_mul_of_nonneg_left hsk
      (show 0 ≤ 11 * (2 * (d : ℝ)) ^ h by positivity)
    have hh : 11 * ((s : ℝ) * (2 * (d : ℝ)) ^ h) ≤ n := by
      linarith [(le_div_iff₀ hk').mp ht]
    exact_mod_cast hh
  have hbonus : 1 ≤ bonus j := one_le_rpow (by norm_num) (by positivity)
  apply (hE.score hd hbonus (growth_condition hj').1 (growth_condition hj').2
    hs hwidth htime).mono
  refine le_trans (mul_le_mul_of_nonneg_right (copy_loss hx hs'') (by positivity)) ?_
  linarith [mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg ((n : ℝ) * s))]

private lemma near_estimate {C : ℝ} (hc : 1 ≤ C) (hk : 12 ≤ k) (hn : k ≤ n)
    (hd : lg n - lg k ≤ C) :
    Score k n (1 / (16 * C) * √((n : ℝ) * k) * 2 ^ (1 / (16 * C) * gain 1 k n)) := by
  have hp : 0 < C := by linarith
  have hh : gain 1 k n ≤ C := by
    unfold gain
    simp only [Nat.cast_one, one_mul]
    exact (min_le_left _ _).trans hd
  have he : 1 / (16 * C) * gain 1 k n ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hx : (2 : ℝ) ^ (1 / (16 * C) * gain 1 k n) ≤ 2 :=
    (rpow_le_rpow_of_exponent_le (by norm_num) he).trans_eq (rpow_one _)
  have hl : 1 / (16 * C) ≤ 1 / 16 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  apply (score_baseline hk hn).mono
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hl (sqrt_nonneg _))
    hx (by positivity) (by positivity)) ?_
  exact le_of_eq (by ring)

private theorem estimate_aux (G : GraphFamily j₀) (hj : 6 ≤ j₀)
    (hb : 400 ≤ B) (hb' : 8 * skip j₀ ^ 2 ≤ B)
    {Z : ℝ} (hz : 1 ≤ Z) (hz' : 100 * j₀ * skip j₀ ≤ Z)
    (hk : 12 ≤ k) (hk' : Z ≤ lg k) (hn : k ≤ n) :
    Score k n (1 / (16 * (B * Z)) * √((n : ℝ) * k) *
      2 ^ (1 / (16 * (B * Z)) * gain 1 k n)) := by
  have hp : 0 < B := by linarith
  have hzp : 0 < Z := by linarith
  have hC : 1 ≤ B * Z := by nlinarith
  by_cases he : lg n - lg k ≤ B * Z
  · exact near_estimate hC hk hn he
  let X := min (lg k) ((lg n - lg k) / B)
  have hx : Z ≤ X := le_min hk' ((le_div_iff₀ hp).mpr (by linarith))
  have hx' : 0 ≤ X := by linarith
  obtain ⟨j,hj',hf,hg⟩ := choose_field (N := lg n) (K := lg k) hj hb hb' (X := X)
    rfl (hz'.trans hx)
  apply (G.scaled hj' (hj.trans hj') (by omega : 1 ≤ k) hn hx' (min_le_left _ _) hf).mono
  have hc : 1 / (16 * (B * Z)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hs := zero_le_one.trans (skip_ge_one j)
  have he' : 1 / (16 * (B * Z)) * gain 1 k n ≤ X * skip j / 16 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    unfold gain
    simp only [Nat.cast_one, one_mul]
    linarith [mul_le_mul_of_nonneg_right (show B ≤ B * Z by nlinarith) (mul_nonneg hx' hs)]
  exact mul_le_mul ((mul_le_mul_of_nonneg_right hc (sqrt_nonneg _)).trans_eq (one_mul _))
    (rpow_le_rpow_of_exponent_le (by norm_num) he') (by positivity) (by positivity)

/-- The full single-entry estimate on finite promises follows from
weighted graph collision alone. The constants do not depend on k or n. -/
theorem GraphFamily.estimate (G : GraphFamily j₀) :
    ∃ (c : ℝ) (r₀ : ℕ), 0 < c ∧ ScoreEstimate c 2 r₀ := by
  let j := max 6 j₀
  let B := 400 + 8 * skip j ^ 2
  let Z := 1 + 100 * j * skip j
  have hb : 400 ≤ B := by unfold B; nlinarith [sq_nonneg (skip j)]
  have hz : 1 ≤ Z := by unfold Z skip; exact le_add_of_nonneg_right (by positivity)
  have hp : 0 < B := by linarith
  have hzp : 0 < Z := by linarith
  have G' : GraphFamily j := fun i hi => G i ((le_max_right _ _).trans hi)
  refine ⟨1 / (16 * (B * Z)), max 12 ⌈(2 : ℝ) ^ Z⌉₊, by positivity, ?_⟩
  intro k n hk hn
  have hk' : (2 : ℝ) ^ Z ≤ k := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right _ _).trans hk))
  have he : Z ≤ lg k := by
    have ht := lg_mono (by positivity) hk'
    rwa [lg, logb_rpow (by norm_num) (by norm_num)] at ht
  exact estimate_aux G' (le_max_left _ _) hb (by unfold B; linarith) hz (by unfold Z; linarith)
    ((le_max_left _ _).trans hk) he hn

/-- The long-product and first-row bounds with the same constants and
alphabet bound. Both statements include the actual bounded-error query
count, with the entire matrix returned by a single oracle query. -/
theorem GraphFamily.bounds (G : GraphFamily j₀) :
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧
      (∀ k n : ℕ, k₀ ≤ k → k ^ 3 ≤ n →
        ∃ F : Finset (UTrop k), F.card ≤ 3 * k ∧ (∀ M ∈ F, Integral M) ∧
          c / 20000 * √((n : ℝ) * k ^ 3) * (2 : ℝ) ^ (c / 4 * gain 3 k n) ≤
            (qQuery (product F n) (1 / 3) : ℝ)) ∧
      (∀ (k n : ℕ) [NeZero k], k₀ ≤ k → k ^ 2 ≤ n →
        ∃ F : Finset (UTrop k), F.card ≤ 3 * k ∧ (∀ M ∈ F, Integral M) ∧
          c / 20000 * √((n : ℝ) * k ^ 2) * (2 : ℝ) ^ (c / 4 * gain 2 k n) ≤
            (qQuery (fun x => (product F n x).val 0) (1 / 3) : ℝ)) := by
  obtain ⟨c,r₀,hc,H⟩ := G.estimate
  refine ⟨c,max 256 (12 * r₀),hc,?_,?_⟩
  · intro k n hk hn
    exact H.full hc.le (by omega) (by omega) hn
  · intro k n _ hk hn
    exact H.row hc.le (by omega) (by omega) hn

end MonoidProduct.Tropical.LongProduct
