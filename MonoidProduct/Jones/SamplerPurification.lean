/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
-/
import MonoidProduct.Infix.CappedQueryStopped
import MonoidProduct.Dyck.FixedHeight.PointwisePurification

/-!
# Exact valid-output purification for a Jones source sampler

This module proves the finite-vector and simultaneous-funding part of
`lem:purify` and the last step of `lem:sampler` in `jones.tex`. It starts from
retained-history preparation data and total exact validity witnesses. It does
not construct the Jones source-finding procedure, its validity witnesses, or
its useful-mass and cost estimates. In particular no success estimate for that
procedure is hidden in the definition of a sampler.

All probabilities below are the actual diagonal probabilities of the supplied
preparation. Invalid outputs contribute to the raw verification charge. Both
the purified charge and useful mass have exactly the same input-dependent
validity denominator, with no uniform lower bound assumed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Jones.SamplerPurification

open Matrix QuantumQueryComplexity MonoidProduct.Infix.Purification
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.FixedHeight
open scoped BigOperators Matrix

variable {I S O : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O]

/-- Raw probability of an input-dependent event on the classical first label. -/
noncomputable def eventMass (P : Preparation I S O) (event : O → (I → S) → Bool)
    (x : I → S) : ℝ := ∑ o, if event o x = true then P.prob x o else 0

/-- Preparation plus total verification charge, including invalid output labels.
The factor two is the explicit active-query Gram-factorization constant. -/
noncomputable def rawCharge (P : Preparation I S O) (cost : O → (I → S) → ℝ)
    (x : I → S) : ℝ := 2 * P.cost x + ∑ o, P.prob x o * cost o x

/-- The valid-label Gram diagonal is exactly raw valid probability. -/
theorem labelGram_diag_eq_eventMass (P : Preparation I S O)
    (valid : O → (I → S) → Bool) (x : I → S) :
    labelGram P.labelKernel valid true x x = eventMass P valid x := by
  simp [labelGram, restrictKernel, Matrix.sum_apply, P.labelKernel_diag, eventMass]

/-- Raw event probabilities are nonnegative. -/
theorem eventMass_nonneg (P : Preparation I S O)
    (event : O → (I → S) → Bool) (x : I → S) : 0 ≤ eventMass P event x := by
  apply Finset.sum_nonneg
  intro o _
  split_ifs
  · exact P.prob_nonneg x o
  · exact le_rfl

/-- Event inclusion gives monotonicity for the actual output distribution. -/
theorem eventMass_mono (P : Preparation I S O)
    {good valid : O → (I → S) → Bool}
    (hsub : ∀ o x, good o x = true → valid o x = true) (x : I → S) :
    eventMass P good x ≤ eventMass P valid x := by
  apply Finset.sum_le_sum
  intro o _
  by_cases hg : good o x = true
  · simp [hg, hsub o x hg]
  · simp only [ite_eq_right hg]
    split_ifs
    · exact P.prob_nonneg x o
    · exact le_rfl

/-- Positive useful probability already supplies the strict validity mass
needed by the geometric purifier. No separate success assumption is needed. -/
theorem validMass_pos_of_useful (P : Preparation I S O)
    {good valid : O → (I → S) → Bool}
    (hsub : ∀ o x, good o x = true → valid o x = true) (x : I → S)
    (hg : 0 < eventMass P good x) : 0 < eventMass P valid x :=
  hg.trans_le (eventMass_mono P hsub x)

/-- A useful event contained in validity is conditioned by precisely the same
validity mass as the query load. This includes useful terminal labels. -/
theorem useful_mass_conditioning (P : Preparation I S O)
    (valid good : O → (I → S) → Bool)
    (hsub : ∀ o x, good o x = true → valid o x = true) (x : I → S) :
    (∑ o, if good o x = true then purifiedLabel P.labelKernel valid o x x else 0) =
      eventMass P good x / eventMass P valid x := by
  have hn := P.gram_data.2.2.1
  simpa only [labelGram_diag_eq_eventMass, P.labelKernel_diag, eventMass] using
    purified_good_mass P.labelKernel valid good hn hsub x

/-- One finite PSD physical-query witness realizes the exact normalized kernel
and its actual pointwise load. Total validity factors and positive valid mass
are explicit prerequisites; neither is asserted to exist for Jones events. -/
theorem exists_purified_query_gram (P : Preparation I S O)
    (valid : O → (I → S) → Bool)
    {V : O → Matrix (GramIdxOn (I → S) I) (GramIdxOn (I → S) I) ℝ}
    {cost : O → (I → S) → ℝ}
    (hV : ∀ o, (V o).PosSemidef)
    (hfactor : ∀ o x y, gramROn id (V o) x y =
      if valid o x = valid o y then 0 else 1)
    (hload : ∀ o side x, gramCostOn (V o) side x ≤ cost o x)
    (hvalid : ∀ x, 0 < eventMass P valid x) :
    ∃ H : Matrix (GramIdxOn (I → S) I) (GramIdxOn (I → S) I) ℝ,
      H.PosSemidef ∧
      (∀ x y, gramROn id H x y = 1 - ∑ o, purifiedLabel P.labelKernel valid o x y) ∧
      (∀ side x, gramCostOn H side x ≤ rawCharge P cost x / eventMass P valid x) := by
  obtain ⟨hG, hC, hn, hp, hl⟩ := P.gram_data
  have hs : ∀ x, 0 < labelGram P.labelKernel valid true x x := by
    simpa only [labelGram_diag_eq_eventMass] using hvalid
  obtain ⟨_, _, H, hH, hf, hc⟩ := purify_labels_pointwise id valid
    hG hC hV hn hs hp hl hfactor hload
  refine ⟨H, hH, ?_, ?_⟩
  · intro x y
    have he := congrFun₂ (sum_purifiedLabel P.labelKernel valid) x y
    simpa only [Matrix.sum_apply, ← he] using hf x y
  · intro side x
    simpa only [rawCharge, labelGram_diag_eq_eventMass, P.labelKernel_diag] using hc side x

/-- The same physical-query witness satisfies both funding profiles. The raw
funding bounds are explicit hypotheses about this one preparation and its one
validity family. They are not separately optimized witnesses. In particular,
normalizing validity does not introduce a second success-probability loss. -/
theorem exists_simultaneously_funded_gram (P : Preparation I S O)
    (valid good : O → (I → S) → Bool)
    {V : O → Matrix (GramIdxOn (I → S) I) (GramIdxOn (I → S) I) ℝ}
    {cost : O → (I → S) → ℝ} {F₀ F₁ : (I → S) → ℝ}
    (hV : ∀ o, (V o).PosSemidef)
    (hfactor : ∀ o x y, gramROn id (V o) x y =
      if valid o x = valid o y then 0 else 1)
    (hload : ∀ o side x, gramCostOn (V o) side x ≤ cost o x)
    (hvalid : ∀ x, 0 < eventMass P valid x)
    (hsub : ∀ o x, good o x = true → valid o x = true)
    (hfund₀ : ∀ x, rawCharge P cost x ≤ eventMass P good x * F₀ x)
    (hfund₁ : ∀ x, rawCharge P cost x ≤ eventMass P good x * F₁ x) :
    ∃ H : Matrix (GramIdxOn (I → S) I) (GramIdxOn (I → S) I) ℝ,
      H.PosSemidef ∧
      (∀ x y, gramROn id H x y = 1 - ∑ o, purifiedLabel P.labelKernel valid o x y) ∧
      ∀ side x,
        let q := ∑ o, if good o x = true then purifiedLabel P.labelKernel valid o x x else 0
        gramCostOn H side x ≤ q * F₀ x ∧ gramCostOn H side x ≤ q * F₁ x := by
  obtain ⟨H, hH, hf, hc⟩ := exists_purified_query_gram P valid hV hfactor hload hvalid
  refine ⟨H, hH, hf, ?_⟩
  intro side x
  dsimp only
  rw [useful_mass_conditioning P valid good hsub]
  exact ⟨(hc side x).trans (pointwise_progress_funding (hvalid x) (hfund₀ x)),
    (hc side x).trans (pointwise_progress_funding (hvalid x) (hfund₁ x))⟩

/-- Finite unit states and finite query vectors realize the exact purification,
not merely its formal kernel. Label blocks vanish exactly on invalid inputs;
the filtered factorization and both loads use the same chosen states. -/
theorem exists_purified_vectors (P : Preparation I S O)
    (valid : O → (I → S) → Bool)
    {V : O → Matrix (GramIdxOn (I → S) I) (GramIdxOn (I → S) I) ℝ}
    {cost : O → (I → S) → ℝ}
    (hV : ∀ o, (V o).PosSemidef)
    (hfactor : ∀ o x y, gramROn id (V o) x y =
      if valid o x = valid o y then 0 else 1)
    (hload : ∀ o side x, gramCostOn (V o) side x ≤ cost o x)
    (hvalid : ∀ x, 0 < eventMass P valid x) :
    ∃ (d : O → ℕ) (r : (o : O) → (I → S) → Fin (d o) → ℝ)
      (k : ℕ) (u w : (I → S) → I → Fin k → ℝ),
      (∀ x, ∑ o, ∑ j, r o x j * r o x j = 1) ∧
      (∀ o x, ∑ j, r o x j * r o x j =
        if valid o x = true then P.prob x o / eventMass P valid x else 0) ∧
      (∀ o x, valid o x = false → ∀ j, r o x j = 0) ∧
      (∀ x y, (∑ i, if x i = y i then 0 else ∑ j, u x i j * w y i j) =
        1 - ∑ o, ∑ j, r o x j * r o y j) ∧
      (∀ x, ∑ i, ∑ j, u x i j * u x i j ≤ rawCharge P cost x / eventMass P valid x) ∧
      (∀ x, ∑ i, ∑ j, w x i j * w x i j ≤ rawCharge P cost x / eventMass P valid x) := by
  have hs : ∀ x, 0 < labelGram P.labelKernel valid true x x := by
    simpa only [labelGram_diag_eq_eventMass] using hvalid
  obtain ⟨d, r, hr, hn, hd, hz⟩ := exists_purified_label_vectors
    P.labelKernel_posSemidef valid P.gram_data.2.2.1 hs
  obtain ⟨H, hH, hf, hc⟩ := exists_purified_query_gram P valid hV hfactor hload hvalid
  obtain ⟨k, u, w, huw, hu, hw⟩ := exists_kernel_vectors id hH
  refine ⟨d, r, k, u, w, hn, ?_, hz, ?_, ?_, ?_⟩
  · intro o x
    simpa only [P.labelKernel_diag, labelGram_diag_eq_eventMass] using hd o x
  · intro x y
    simp only [id_eq] at huw
    rw [huw, hf, hr]
    have he := congrFun₂ (sum_purifiedLabel P.labelKernel valid) x y
    simpa only [Matrix.sum_apply] using congrArg (fun z : ℝ => 1 - z) he
  · intro x
    exact (hu x).trans_le (hc false x)
  · intro x
    exact (hw x).trans_le (hc true x)

/-- If EMPTY is the only valid label, actual valid mass is exactly the original
EMPTY probability, regardless of the probabilities of all invalid labels. -/
theorem validMass_eq_empty_probability (P : Preparation I S O)
    (valid : O → (I → S) → Bool) (empty : O) (x : I → S)
    (honly : ∀ o, valid o x = true ↔ o = empty) :
    eventMass P valid x = P.prob x empty := by
  simp only [eventMass, honly, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The shared original EMPTY verifier is paid exactly once after normalization.
In particular it must not be replaced by an unweighted worst-case label cost. -/
theorem empty_verification_cancels (P : Preparation I S O)
    (valid : O → (I → S) → Bool) (empty : O) (x : I → S) (charge : ℝ)
    (honly : ∀ o, valid o x = true ↔ o = empty)
    (hvalid : 0 < eventMass P valid x) :
    P.prob x empty * charge / eventMass P valid x = charge := by
  have hp : P.prob x empty ≠ 0 := by
    rw [validMass_eq_empty_probability P valid empty x honly] at hvalid
    exact ne_of_gt hvalid
  rw [validMass_eq_empty_probability P valid empty x honly]
  exact mul_div_cancel_left₀ charge hp

/-- Separating the EMPTY term in the raw all-label ledger keeps its original
pointwise cost after purification; only preparation and other labels divide by
valid mass. This equality still includes every invalid non-EMPTY label. -/
theorem charge_decomposition_of_only_empty (P : Preparation I S O)
    (valid : O → (I → S) → Bool) (empty : O)
    (cost : O → (I → S) → ℝ) (x : I → S)
    (honly : ∀ o, valid o x = true ↔ o = empty)
    (hvalid : 0 < eventMass P valid x) :
    rawCharge P cost x / eventMass P valid x =
      (2 * P.cost x + ∑ o ∈ Finset.univ.erase empty, P.prob x o * cost o x) /
        eventMass P valid x + cost empty x := by
  have he := Finset.sum_erase_add Finset.univ
    (fun o => P.prob x o * cost o x) (Finset.mem_univ empty)
  unfold rawCharge
  rw [← he, ← add_assoc, add_div,
    empty_verification_cancels P valid empty x (cost empty x) honly hvalid]

end MonoidProduct.Jones.SamplerPurification
