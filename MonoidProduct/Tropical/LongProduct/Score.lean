import MonoidProduct.Tropical.LongProduct.Series
import MonoidProduct.Tropical.LongProduct.GraphBound
import MonoidProduct.Tropical.LongProduct.WeightedTransfer
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.openClassical false

/-!
# Single-entry adversary scores from a family of weighted graphs

A program may use fewer states and fewer slots than its budget. Both
are padded by the final packing operation.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Finset Real
open scoped Classical

variable {d L h r m k n s : ℕ} {A B v : ℝ} {E : Fin d → Fin d → Prop}

/-- Lower the requested score while keeping the same program. -/
lemma Score.mono {u : ℝ} (hv : Score k n v) (hu : u ≤ v) : Score k n u := by
  obtain ⟨X,I,S,hX,hX',hx,hI,hI',hS,R,r,F,w,i,j,hw,hr,hf,hl,he⟩ := hv
  exact ⟨X,I,S,hX,hX',hx,hI,hI',hS,R,r,F,w,i,j,hw,hr,hf,hl,hu.trans he⟩

/-- Add s copies of an encoded Boolean function in one entry. -/
theorem Encoded.series_score {β : Type} [Fintype β] [DecidableEq β]
    {f : (β → Bool) → Bool} (hf : Encoded f r m)
    (hs : s * (1 + r) + 1 ≤ k) (hn : s * (m + 2) ≤ n) :
    Score k n (s * advPM f) := by
  obtain ⟨G,w,i,j,hw,hG,hl,he⟩ := hf
  obtain ⟨F,u,a,b,hu,hF,hlen,hadv⟩ := series Function.injective_id hw i j s
  refine ⟨_,_,_,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,_,_,_,_,a,b,hu,hs,?_,by rwa [hlen,hl],?_⟩
  · calc
      _ ≤ s * (2 * r + 2) := hF.trans (Nat.mul_le_mul_left s (by omega))
      _ = 2 * (s * (1 + r)) := by ring
      _ ≤ _ := by omega
  · exact le_trans (mul_le_mul_of_nonneg_left (entry_adv he) (by positivity)) hadv

/-- Baseline by summing ORs. This also covers lengths close to the width,
where a graph of the smallest available size might still be too large. -/
theorem score_baseline (hk : 12 ≤ k) (hn : k ≤ n) :
    Score k n (√((n : ℝ) * k) / 8) := by
  let t := k / 6
  let b := n / t - 2
  have ht : 1 ≤ t := by unfold t; omega
  have ht' : 6 * t ≤ n := by unfold t; omega
  have hbt : 6 ≤ n / t := (Nat.le_div_iff_mul_le ht).mpr ht'
  have hb : b + 2 = n / t := by unfold b; omega
  have hlen : t * (Fintype.card (Fin b) + 2) ≤ n := by
    rw [Fintype.card_fin, hb, mul_comm]
    exact Nat.div_mul_le_self _ _
  have hsize : t * (1 + 2) + 1 ≤ k := by unfold t; omega
  apply (encoded_or.series_score hsize hlen).mono
  have hq := sqrt_card_le_advPM_orN (ι := Fin b)
  rw [Fintype.card_fin] at hq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg t))
  rw [div_le_iff₀ (by norm_num)]
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
  have hlt : n < (n / t + 1) * t :=
    (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
  have he : n * k ≤ t ^ 2 * b * 8 ^ 2 := by
    calc
      _ ≤ (2 * b * t) * (12 * t) := Nat.mul_le_mul
        (hlt.le.trans (Nat.mul_le_mul_right t (by omega))) (by unfold t; omega)
      _ = t ^ 2 * b * 24 := by ring
      _ ≤ _ := by gcongr; norm_num
  exact_mod_cast he

/-- Choose the leaf length for a prescribed number of copies and a
fixed recursion depth. Only the weighted graph witness is required. -/
theorem HasGain.score (hw : HasGain E A L) (hd : 1 ≤ d) (ha : 1 ≤ A)
    (hb : 1 ≤ B) (hL : 1 ≤ B ^ L * (B - 1)) (hs : 1 ≤ s)
    (hwidth : (s : ℝ) * ((2 * (d : ℝ) + 4) * B ^ (h + L) + 1) + 1 ≤ k)
    (htime : 11 * (s * (2 * d) ^ h) ≤ n) :
    Score k n (√((n : ℝ) * s) * A ^ h / 2) := by
  let M := s * (2 * d) ^ h
  have hp : 0 < M := by unfold M; positivity
  let b := n / M - 5
  have hq : 11 ≤ n / M := (Nat.le_div_iff_mul_le hp).mpr htime
  have he : b + 5 = n / M := by unfold b; omega
  obtain ⟨f,r,m,hf,hadv,hm,hr,_⟩ := hw.iterate hd ha hb hL b h h le_rfl
  have hsize : s * (1 + r) + 1 ≤ k := by
    have h₁ : (s : ℝ) * (1 + r) + 1 ≤ k := by
      refine le_trans ?_ hwidth
      gcongr ?_ * ?_ + 1
      linarith [Nat.cast_nonneg (α := ℝ) d]
    exact_mod_cast h₁
  have hlen : s * (m + 2) ≤ n := by
    calc
      _ ≤ s * ((b + 5) * (2 * d) ^ h) := Nat.mul_le_mul_left s (by omega)
      _ = (b + 5) * M := by unfold M; ring
      _ ≤ n := by rw [he]; exact Nat.div_mul_le_self _ _
  apply (hf.series_score hsize hlen).mono
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hadv (Nat.cast_nonneg _))
  have ht : n < (n / M + 1) * M := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hv : n * s ≤ (2 * s) ^ 2 * (b * (2 * d) ^ h) := by
    calc
      _ ≤ (4 * b * M) * s := Nat.mul_le_mul_right _
        (ht.le.trans (Nat.mul_le_mul_right _ (by omega)))
      _ = _ := by unfold M; ring
  have hh : √((n : ℝ) * s) ≤ 2 * s * √((b : ℝ) * (2 * d) ^ h) := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow, sq_sqrt (by positivity)]
    exact_mod_cast hv
  have hh' := mul_le_mul_of_nonneg_right hh (pow_nonneg (show 0 ≤ A by linarith) h)
  unfold target
  linarith

end MonoidProduct.Tropical.LongProduct
