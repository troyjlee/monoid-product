import MonoidProduct.Infix.Purification

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Exact purification with an input-dependent success probability

The validity mass is kept in the denominator, rather than replaced by a
uniform lower bound. The same denominator normalizes the useful-label mass.
This is the finite physical-query Gram construction needed by volume mixing.
-/

namespace MonoidProduct.FixedHeight

open Matrix QuantumQueryComplexity MonoidProduct.Infix.Purification
open scoped Matrix

variable {X ι σ P : Type} [Fintype X] [DecidableEq X]
  [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype P]

/-- The actual geometric-kernel construction has load `W(x)/(1-B(x,x))`.
No positive input-independent success bound is required. -/
theorem purify_factorization_pointwise (read : X → ι → σ)
    {A B : Matrix X X ℝ}
    {G : Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ} {W : X → ℝ}
    (hG : G.PosSemidef) (hB : B.PosSemidef)
    (hdiag : ∀ x, B x x < 1)
    (hfactor : ∀ x y, gramROn read G x y = 1 - A x y - B x y)
    (hload : ∀ b x, gramCostOn G b x ≤ W x) :
    ∃ H : Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ,
      H.PosSemidef ∧
      (∀ x y, gramROn read H x y = 1 - purifiedKernel A B x y) ∧
      (∀ b x, gramCostOn H b x ≤ W x / (1 - B x x)) := by
  have hsmall := entry_abs_lt_one hB hdiag
  refine ⟨tensorGram G (geometricKernel B),
    tensorGram_posSemidef hG (geometricKernel_posSemidef hB hsmall), ?_, ?_⟩
  · intro x y
    rw [gramROn_tensorGram, Matrix.hadamard_apply, hfactor,
      purifiedKernel_complement hsmall]
  · intro b x
    rw [gramCostOn_tensorGram, geometricKernel, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hload b x)
      (inv_nonneg.mpr (sub_pos.mpr (hdiag x)).le)

/-- Construct normalized finite PSD preparation factors with the exact
pointwise validity denominator. The supplied preparation and Boolean validity
factors are retained explicitly as hypotheses; this theorem creates no query
procedure by assumption. -/
theorem purify_labels_pointwise (read : X → ι → σ)
    {G : Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ}
    {C : P → Matrix X X ℝ}
    {V : P → Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ}
    (v : P → X → Bool) {T : X → ℝ} {S : P → X → ℝ}
    (hG : G.PosSemidef) (hC : ∀ p, (C p).PosSemidef) (hV : ∀ p, (V p).PosSemidef)
    (hnorm : ∀ x, ∑ p, C p x x = 1)
    (hs : ∀ x, 0 < labelGram C v true x x)
    (hprep : ∀ x y, gramROn read G x y = 1 - ∑ p, C p x y)
    (hprepLoad : ∀ b x, gramCostOn G b x ≤ 2 * T x)
    (hvalid : ∀ p x y, gramROn read (V p) x y = if v p x = v p y then 0 else 1)
    (hvalidLoad : ∀ p b x, gramCostOn (V p) b x ≤ S p x) :
    let A := labelGram C v true
    let B := labelGram C v false
    (purifiedKernel A B).PosSemidef ∧ (∀ x, purifiedKernel A B x x = 1) ∧
    ∃ H : Matrix (GramIdxOn X ι) (GramIdxOn X ι) ℝ,
      H.PosSemidef ∧
      (∀ x y, gramROn read H x y = 1 - purifiedKernel A B x y) ∧
      (∀ b x, gramCostOn H b x ≤ (2 * T x + ∑ p, C p x x * S p x) / A x x) := by
  dsimp only
  have hn (x : X) : labelGram C v true x x + labelGram C v false x x = 1 :=
    (labelGram_diag_add C v x).trans (hnorm x)
  have hb (x : X) : labelGram C v false x x < 1 := by linarith [hs x, hn x]
  have hstate := purifiedKernel_state (labelGram_posSemidef hC v true)
    (labelGram_posSemidef hC v false) hb hn
  obtain ⟨H, hH, hf, hl⟩ := purify_factorization_pointwise read
    (correctedGram_posSemidef hG hC hV) (labelGram_posSemidef hC v false) hb
    (correctedGram_factor read v hprep hvalid)
    (correctedGram_load hC hprepLoad hvalidLoad)
  refine ⟨hstate.1, hstate.2, H, hH, hf, ?_⟩
  intro b x
  have hd : 1 - labelGram C v false x x = labelGram C v true x x := by
    linarith [hn x]
  simpa only [hd] using hl b x

/-- A useful-label event contained in validity acquires exactly the same
normalization denominator as the purifier cost. -/
theorem purified_good_mass (C : P → Matrix X X ℝ) (v good : P → X → Bool)
    (hnorm : ∀ x, ∑ p, C p x x = 1)
    (hgood : ∀ p x, good p x = true → v p x = true) (x : X) :
    (∑ p, if good p x = true then purifiedLabel C v p x x else 0) =
      (∑ p, if good p x = true then C p x x else 0) / labelGram C v true x x := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hg : good p x = true
  · simp [hg, purifiedLabel_diag C v hnorm, hgood p x hg]
  · simp [hg]

/-- Funding by raw cost over raw good mass loses only one probability factor.
The validity probability cancels between exact purification and progress. -/
theorem pointwise_progress_funding {D g p F : ℝ} (hp : 0 < p)
    (hfund : D ≤ g * F) : D / p ≤ (g / p) * F := by
  calc
    D / p ≤ (g * F) / p := div_le_div_of_nonneg_right hfund hp.le
    _ = (g / p) * F := by ring

/-- Good-mass lower bounds and nonnegative progress budgets give the precise
pointwise induction charge after validity normalization. -/
theorem pointwise_progress_funding_of_lower {D g p F G : ℝ}
    (hp : 0 < p) (hF : 0 ≤ F) (hgood : g ≤ G) (hfund : D ≤ g * F) :
    D / p ≤ (G / p) * F :=
  pointwise_progress_funding hp (hfund.trans (mul_le_mul_of_nonneg_right hgood hF))

end MonoidProduct.FixedHeight
