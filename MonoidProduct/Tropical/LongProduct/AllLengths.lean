import MonoidProduct.Tropical.LongProduct.Score
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.openClassical false

/-!
# Coverage of the lengths below both transition thresholds

A single entry stores the sum of d independent one-bit ORs. A full
rectangle multiplies its cost by d² and the first row multiplies it by d.
The short and long cases therefore overlap up to absolute constants.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {k n d t : ℕ}

private lemma unit_series (d : ℕ) : Score (3 * d + 1) (3 * d) d := by
  have he := (encoded_or (β := Fin 1)).series_score
    (s := d) (k := 3 * d + 1) (n := 3 * d) (by omega) (by rw [Fintype.card_fin]; omega)
  apply he.mono
  have h := sqrt_card_le_advPM_orN (ι := Fin 1)
  rw [Fintype.card_fin, Nat.cast_one, sqrt_one] at h
  exact le_mul_of_one_le_right (Nat.cast_nonneg d) h

private lemma short_side (hk : 8 ≤ k) (hn : 8 ≤ n) (hu : n ≤ k ^ t)
    (ht : 1 ≤ t) :
    ∃ d : ℕ, 1 ≤ d ∧ 8 * d ≤ k ∧ 8 * d ^ t ≤ n ∧ n ≤ (16 * d) ^ t := by
  let p (a : ℕ) := 8 * a ≤ k ∧ 8 * a ^ t ≤ n
  have he : p 1 := by simpa [p] using And.intro hk hn
  let d := Nat.findGreatest p k
  have hd : 1 ≤ d := Nat.le_findGreatest (by omega) he
  have hfit : p d := Nat.findGreatest_spec (by omega) he
  obtain ⟨hk',hn'⟩ := hfit
  refine ⟨d,hd,hk',hn',?_⟩
  have hstop : ¬ p (d + 1) :=
    Nat.findGreatest_is_greatest (show d < d + 1 by omega) (by omega)
  by_cases h : 8 * (d + 1) ≤ k
  · have htime : n ≤ 8 * (d + 1) ^ t := le_of_not_ge (fun h' => hstop ⟨h,h'⟩)
    calc
      _ ≤ 8 * (2 * d) ^ t := htime.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ ≤ 8 ^ t * (2 * d) ^ t :=
        Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (by decide : 0 < 8) ht)
      _ = _ := by rw [← mul_pow]; congr 1; ring
  · exact hu.trans (Nat.pow_le_pow_left (by omega) _)

/-- Full numerical product at all lengths n ≥ 8, including n below k³.
All finite entries of the letters are integers. -/
theorem all_lengths_lower (hk : 12 ≤ k) (hn : 8 ≤ n) :
    ∃ F : Finset (UTrop k), F.card ≤ 2 * k ∧ (∀ M ∈ F, Integral M) ∧
      min (n : ℝ) (√((n : ℝ) * k ^ 3)) / 1000000 ≤
        (qQuery (product F n) (1 / 3) : ℝ) := by
  by_cases h : k ^ 3 ≤ n
  · obtain ⟨F,hF,hi,hq⟩ := long_counting_qQuery hk h
    exact ⟨F,by omega,hi,le_trans (div_le_div₀ (sqrt_nonneg _) (min_le_right _ _)
      (by norm_num) (by norm_num)) hq⟩
  obtain ⟨d,hd,hk',hn',hu⟩ := short_side (by omega : 8 ≤ k) hn (le_of_not_ge h) (by decide)
  obtain ⟨X,I,S,hX,hX',hx,hI,hI',hS,R,r,G,w,i,j,hv,hr,hg,hw,he⟩ := unit_series d
  have hl : slots d d w.length ≤ n := by
    apply le_trans _ hn'
    unfold slots
    have ht : d * (w.length + 2) + 2 ≤ 8 * d ^ 2 := by
      nlinarith [Nat.mul_le_mul_left d hw]
    exact (Nat.mul_le_mul_left d ht).trans_eq (by ring)
  obtain ⟨F,hF,hi,hq⟩ := packed_qQuery R G w hv i j d d (by unfold width; omega) hl (k := k)
  refine ⟨F, by omega, hi, le_trans ?_ hq⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (by positivity)) (by norm_num))
  have hu' : (n : ℝ) ≤ (16 * (d : ℝ)) ^ 3 := by exact_mod_cast hu
  linarith [min_le_left (n : ℝ) (√((n : ℝ) * k ^ 3)), Nat.cast_nonneg (α := ℝ) n]

/-- First row at all lengths n ≥ 8, including n below k². All finite
entries of the letters are integers. -/
theorem all_lengths_row_lower [NeZero k] (hk : 12 ≤ k) (hn : 8 ≤ n) :
    ∃ F : Finset (UTrop k), F.card ≤ 2 * k ∧ (∀ M ∈ F, Integral M) ∧
      min (n : ℝ) (√((n : ℝ) * k ^ 2)) / 100000 ≤
        (qQuery (fun x => (product F n x).val 0) (1 / 3) : ℝ) := by
  by_cases h : k ^ 2 ≤ n
  · obtain ⟨F,hF,hi,hq⟩ := long_row_counting_qQuery hk h
    exact ⟨F,by omega,hi,le_trans (div_le_div₀ (sqrt_nonneg _) (min_le_right _ _)
      (by norm_num) (by norm_num)) hq⟩
  obtain ⟨d,hd,hk',hn',hu⟩ := short_side (by omega : 8 ≤ k) hn (le_of_not_ge h) (by decide)
  obtain ⟨X,I,S,hX,hX',hx,hI,hI',hS,R,r,G,w,i,j,hv,hr,hg,hw,he⟩ := unit_series d
  have hl : slots 1 d w.length ≤ n := by
    apply le_trans _ hn'
    unfold slots
    nlinarith [Nat.mul_le_mul_left d hw]
  obtain ⟨F,hF,hi,hq⟩ := packed_row_qQuery R G w hv i j d (k := k) (by unfold width; omega) hl
  refine ⟨F,by omega,hi,le_trans ?_ hq⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (by positivity)) (by norm_num))
  have hu' : (n : ℝ) ≤ (16 * (d : ℝ)) ^ 2 := by exact_mod_cast hu
  linarith [min_le_left (n : ℝ) (√((n : ℝ) * k ^ 2)), Nat.cast_nonneg (α := ℝ) n]

end MonoidProduct.Tropical.LongProduct
