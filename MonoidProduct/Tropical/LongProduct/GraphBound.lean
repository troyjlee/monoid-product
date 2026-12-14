import MonoidProduct.Tropical.LongProduct.Iteration
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

set_option linter.style.openClassical false

/-!
# Long words from a single weighted graph witness

Choose the OR size within each leaf to use a constant fraction of the
available input. This makes the dependence on the actual oracle length
explicit and leaves no word-length or alphabet parameters to choose.
-/

noncomputable section
namespace MonoidProduct.Tropical.LongProduct
open QuantumQueryComplexity Real
open scoped Classical

variable {d L h k n : ℕ} {A B : ℝ} {E : Fin d → Fin d → Prop}

private lemma choose_leaf {m M : ℕ} (hp : 0 < M) (hm : 11 * M ≤ m) :
    ∃ b : ℕ, (b + 5) * M - 5 ≤ m ∧ m ≤ 2 * (b * M) := by
  let b := m / M - 5
  have hv : 11 ≤ m / M := (Nat.le_div_iff_mul_le hp).mpr hm
  have hu : b + 5 = m / M := by unfold b; omega
  refine ⟨b, ?_, ?_⟩
  · rw [hu]
    exact (Nat.sub_le _ _).trans (Nat.div_mul_le_self _ _)
  · have ht : m < (m / M + 1) * M :=
      (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    rw [← mul_assoc]
    exact ht.le.trans (Nat.mul_le_mul_right _ (by omega))

/-- For any depth and gate parameters that fit in the stated ranges,
a weighted witness yields k times square-root n times the depth gain.
This conclusion uses neither the single-entry estimate nor an asymptotic
parameter choice. -/
theorem HasGain.long (hw : HasGain E A L) (hd : 1 ≤ d) (ha : 1 ≤ A)
    (hb : 1 ≤ B) (hL : 1 ≤ B ^ L * (B - 1)) (hk : 12 ≤ k) (hn : k ^ 3 ≤ n)
    (hwidth : (2 * (d : ℝ) + 4) * B ^ (h + L) ≤ k / (3 : ℝ))
    (htime : 22 * k ^ 2 * (2 * d) ^ h ≤ n) :
    ∃ F : Finset (UTrop k), F.card ≤ 2 * k ∧ (∀ M ∈ F, Integral M) ∧
      (k : ℝ) * √(n : ℝ) * A ^ h / 5000 ≤ (qQuery (product F n) (1 / 3) : ℝ) := by
  obtain ⟨r, m, hr, hrk, hkr, _, hv, _, hl⟩ := fit_square hk hn
  let M := (2 * d) ^ h
  have hp : 0 < M := by unfold M; positivity
  have hm : 11 * M ≤ m := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 2 * r ^ 2)
    calc
      _ = 22 * r ^ 2 * M := by ring
      _ ≤ 22 * k ^ 2 * M := by gcongr; omega
      _ ≤ n := htime
      _ ≤ _ := hv.trans_eq (by ring)
  obtain ⟨b, hlen, hb'⟩ := choose_leaf hp hm
  have hw' : (2 * (d : ℝ) + 4) * B ^ (h + L) + r + 1 + 2 * r ≤ k := by
    have he : 6 * (r : ℝ) ≤ k := by exact_mod_cast hrk
    have he' : 12 ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hl' : slots r r ((b + 5) * (2 * d) ^ h - 5) ≤ n := by
    apply le_trans _ hl
    unfold slots
    gcongr
  obtain ⟨F, hF, hi, hq⟩ := hw.packed hd ha hb hL b h r r hw' hl'
  refine ⟨F, hF, hi, le_trans ?_ hq⟩
  have he : k ^ 2 * n ≤ 576 * (r * r) ^ 2 * (b * M) := by
    calc
      _ ≤ (12 * r) ^ 2 * (2 * (2 * (b * M)) * r ^ 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hkr 2)
          (hv.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb')))
      _ = _ := by ring
  have hs : (k : ℝ) * √(n : ℝ) ≤
      24 * ((r : ℝ) * r) * √((b : ℝ) * (2 * d) ^ h) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity), mul_pow, sq_sqrt (by positivity), mul_pow]
    norm_num
    unfold M at he
    exact_mod_cast he
  have ha' : 0 < A := by linarith
  have hz := mul_le_mul_of_nonneg_right hs (pow_nonneg ha'.le h)
  have h₀ : 0 ≤ (k : ℝ) * √(n : ℝ) * A ^ h := by positivity
  linarith

end MonoidProduct.Tropical.LongProduct
