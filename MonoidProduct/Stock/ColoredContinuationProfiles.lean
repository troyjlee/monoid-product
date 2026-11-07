import MonoidProduct.Stock.StochasticContinuation

set_option linter.style.header false

/-!
# Physical child profiles for the colored-inversion recurrence

The stochastic norm-weight estimates are dimensionless. This module restores
physical child lengths and potentials, with exactly the coefficient in the
profile `B * (10000 * sqrt L - P / L)`. Its positive-side saving uses only the
explicit first- and second-moment hypotheses of the stochastic weight lemma.
-/

namespace MonoidProduct.ColoredInversion
open StochasticWeights
open scoped BigOperators

/-- The inductive profile of a child with physical length `L i` and potential `P i`.
It measures query load, with uniform scale coefficient `B`. -/
noncomputable def physicalChildProfile (B : ℝ) (L P : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  B * (10000 * Real.sqrt (L i) - P i / L i)

/-- A child's physical length as a proportion of the total surviving length. -/
noncomputable def physicalQ (L : Fin 2 → ℝ) (i : Fin 2) : ℝ := L i / (∑ j, L j)

/-- A child's potential normalized by the largest possible potential at its length. -/
noncomputable def physicalF (L P : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  P i / (L i * Real.sqrt (L i))

/-- Two nonempty physical children have positive total surviving length. -/
theorem physical_total_pos {L : Fin 2 → ℝ} (hL : ∀ i, 0 < L i) :
    0 < ∑ i, L i := by
  rw [Fin.sum_univ_two]
  exact add_pos (hL 0) (hL 1)

/-- Nonempty children induce strictly positive proportions. -/
theorem physicalQ_pos {L : Fin 2 → ℝ} (hL : ∀ i, 0 < L i) (i : Fin 2) :
    0 < physicalQ L i := div_pos (hL i) (physical_total_pos hL)

/-- The physical child proportions sum to one. -/
theorem physicalQ_sum {L : Fin 2 → ℝ} (hL : ∀ i, 0 < L i) :
    ∑ i, physicalQ L i = 1 := by
  simp only [physicalQ, ← Finset.sum_div]
  exact div_self (physical_total_pos hL).ne'

/-- A physically admissible child potential gives a normalized value in `[0,1]`. -/
theorem physicalF_mem_unit {L P : Fin 2 → ℝ} (hL : ∀ i, 0 < L i)
    (hP : ∀ i, 0 ≤ P i ∧ P i ≤ L i * Real.sqrt (L i)) (i : Fin 2) :
    0 ≤ physicalF L P i ∧ physicalF L P i ≤ 1 := by
  have hd := mul_pos (hL i) (Real.sqrt_pos.mpr (hL i))
  exact ⟨div_nonneg (hP i).1 hd.le, (div_le_one hd).mpr (hP i).2⟩

/-- Multiplying normalized square-root length by total square-root length restores
exactly the physical square-root length. -/
theorem physical_sqrt_normalize {L : Fin 2 → ℝ} (hL : ∀ i, 0 < L i) (i : Fin 2) :
    Real.sqrt (∑ j, L j) * Real.sqrt (physicalQ L i) = Real.sqrt (L i) := by
  rw [physicalQ, Real.sqrt_div (hL i).le]
  exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (physical_total_pos hL)).ne'

/-- The physical profile is exactly a fixed common scale times the normalized
profile controlled by the stochastic continuation theorems. -/
theorem physicalChildProfile_eq_normalized (B : ℝ) {L P : Fin 2 → ℝ}
    (hL : ∀ i, 0 < L i) (i : Fin 2) :
    physicalChildProfile B L P i =
      10000 * B * Real.sqrt (∑ j, L j) *
        (Real.sqrt (physicalQ L i) * (1 - beta * physicalF L P i)) := by
  have hs := physical_sqrt_normalize hL i
  have hf : Real.sqrt (L i) * physicalF L P i = P i / L i := by
    unfold physicalF
    field_simp [(hL i).ne', (Real.sqrt_pos.mpr (hL i)).ne']
  calc
    _ = 10000 * B * Real.sqrt (L i) * (1 - beta * physicalF L P i) := by
      unfold physicalChildProfile
      rw [show 10000 * B * Real.sqrt (L i) * (1 - beta * physicalF L P i) =
        B * (10000 * Real.sqrt (L i) - Real.sqrt (L i) * physicalF L P i) by
          norm_num [beta]; ring]
      rw [hf]
    _ = _ := by rw [← hs]; ring


/-- The scaled normalized mixture is the physical sum of child-potential terms.
This identity exposes precisely the denominators used by geometric loss bounds. -/
theorem physical_root_mix_eq {L P : Fin 2 → ℝ} (hL : ∀ i, 0 < L i) :
    Real.sqrt (∑ j, L j) * mix (physicalQ L) (physicalF L P) =
      ∑ i, P i / (Real.sqrt (∑ j, L j) * Real.sqrt (L i)) := by
  unfold mix
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hs := Real.sq_sqrt (physical_total_pos hL).le
  have hn := (Real.sqrt_pos.mpr (physical_total_pos hL)).ne'
  unfold physicalQ physicalF
  field_simp [(hL i).ne', (physical_total_pos hL).ne',
    (Real.sqrt_pos.mpr (hL i)).ne', hn]
  rw [hs]
  exact mul_div_cancel_left₀ _ (physical_total_pos hL).ne'

/-- Every negative child continuation has the physical potential saving, for
any admissible auxiliary sample and without a child-balance assumption. -/
theorem physical_negative_continuation_saving {B : ℝ} {L P u : Fin 2 → ℝ}
    (hB : 0 ≤ B) (hL : ∀ i, 0 < L i)
    (hP : ∀ i, 0 ≤ P i ∧ P i ≤ L i * Real.sqrt (L i))
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    (∑ i, gamma (physicalQ L) u i * physicalChildProfile B L P i) ≤
      10000 * B * Real.sqrt (∑ i, L i) -
        theta * B * (Real.sqrt (∑ i, L i) * mix (physicalQ L) (physicalF L P)) := by
  have hn := negative_continuation_saving
    (fun i => (physicalQ_pos hL i).le) (physicalQ_sum hL)
    (physicalF_mem_unit hL hP) hu
  calc
    _ = (10000 * B * Real.sqrt (∑ i, L i)) *
        ∑ i, gamma (physicalQ L) u i *
          (Real.sqrt (physicalQ L i) * (1 - beta * physicalF L P i)) := by
      simp_rw [physicalChildProfile_eq_normalized B hL]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (10000 * B * Real.sqrt (∑ i, L i)) *
        (1 - theta * beta * mix (physicalQ L) (physicalF L P)) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by norm_num [beta]; ring

/-- Averaging the selected positive child's physical reciprocal-weighted load
has the same saving. The hypotheses are exactly balanced physical lengths and
the actual first and second moments, with no independence assumption. -/
theorem physical_positive_continuation_saving {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) {B : ℝ} (L P : Fin 2 → ℝ) (u : Ω → Fin 2 → ℝ)
    (hB : 0 ≤ B) (hL : ∀ i, 0 < L i)
    (hP : ∀ i, 0 ≤ P i ∧ P i ≤ L i * Real.sqrt (L i))
    (hw : ∀ ω, 0 ≤ w ω) (hws : ∑ ω, w ω = 1)
    (hq : ∀ i, 1 / 4 ≤ physicalQ L i)
    (hu : ∀ ω i, 0 ≤ u ω i ∧ u ω i ≤ 1)
    (hmean : ∀ i, physicalF L P i ≤ expect w (fun ω => u ω i) ∧
      expect w (fun ω => u ω i) ≤ (1 + epsilon) * physicalF L P i)
    (hsecond : ∀ i, expect w (fun ω => (u ω i) ^ 2) ≤
      (1 + epsilon) * physicalF L P i) (k : Fin 2) :
    expect w (fun ω => physicalChildProfile B L P k / gamma (physicalQ L) (u ω) k) ≤
      10000 * B * Real.sqrt (∑ i, L i) -
        theta * B * (Real.sqrt (∑ i, L i) * mix (physicalQ L) (physicalF L P)) := by
  have hn := positive_continuation_saving w (physicalQ L) (physicalF L P) u
    hw hws hq (physicalQ_sum hL) (physicalF_mem_unit hL hP) hu hmean hsecond k
  calc
    _ = (10000 * B * Real.sqrt (∑ i, L i)) *
        expect w (fun ω => (Real.sqrt (physicalQ L k) *
          (1 - beta * physicalF L P k)) / gamma (physicalQ L) (u ω) k) := by
      simp_rw [physicalChildProfile_eq_normalized B hL, mul_div_assoc]
      exact expect_mul _ _ _
    _ ≤ (10000 * B * Real.sqrt (∑ i, L i)) *
        (1 - theta * beta * mix (physicalQ L) (physicalF L P)) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by norm_num [beta]; ring

/-- The negative-side physical continuation has the crude square-root bound
for arbitrary positive child proportions. -/
theorem physical_negative_continuation_crude {B : ℝ} {L P u : Fin 2 → ℝ}
    (hB : 0 ≤ B) (hL : ∀ i, 0 < L i)
    (hP : ∀ i, 0 ≤ P i ∧ P i ≤ L i * Real.sqrt (L i))
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    (∑ i, gamma (physicalQ L) u i * physicalChildProfile B L P i) ≤
      10000 * B * Real.sqrt (∑ i, L i) := by
  have hm := (mix_mem_unit (fun i => (physicalQ_pos hL i).le)
    (physicalQ_sum hL) (physicalF_mem_unit hL hP)).1
  have hs : 0 ≤ theta * B *
      (Real.sqrt (∑ i, L i) * mix (physicalQ L) (physicalF L P)) := by
    unfold theta
    positivity
  exact (physical_negative_continuation_saving hB hL hP hu).trans (sub_le_self _ hs)

/-- The physical norm of a perturbed child-proportion vector is at most one. -/
theorem physical_weightNorm_le_one {L u : Fin 2 → ℝ}
    (hL : ∀ i, 0 < L i) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    weightNorm (physicalQ L) u ≤ 1 := by
  have hm := (mix_mem_unit (fun i => (physicalQ_pos hL i).le)
    (physicalQ_sum hL) hu).1
  have hs := deterministic_weight_bound (fun i => (physicalQ_pos hL i).le)
    (physicalQ_sum hL) hu
  have hp : 0 ≤ theta * beta * mix (physicalQ L) u := by
    unfold theta beta
    positivity
  exact hs.trans (sub_le_self _ hp)

/-- Every selected positive child has a deterministic crude physical bound,
without balanced proportions or any moment hypothesis on auxiliary samples. -/
theorem physical_positive_continuation_crude {B : ℝ} {L P u : Fin 2 → ℝ}
    (hB : 0 ≤ B) (hL : ∀ i, 0 < L i)
    (hP : ∀ i, 0 ≤ P i ∧ P i ≤ L i * Real.sqrt (L i))
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (k : Fin 2) :
    physicalChildProfile B L P k / gamma (physicalQ L) u k ≤
      10000 * B * Real.sqrt (∑ i, L i) / (1 - beta) := by
  have hf := physicalF_mem_unit hL hP k
  have hN := physical_weightNorm_le_one hL hu
  have hrec := (reciprocal_bounds hf (hu k)).2
  have hrec0 : 0 ≤ (1 - beta * physicalF L P k) / (1 - beta * u k) :=
    div_nonneg (denominator_pos hf.2).le (denominator_pos (hu k).2).le
  have hn : (Real.sqrt (physicalQ L k) * (1 - beta * physicalF L P k)) /
      gamma (physicalQ L) u k ≤ 1 / (1 - beta) := by
    rw [positive_continuation_eq k (physicalQ_pos hL k)]
    calc
      _ = weightNorm (physicalQ L) u *
          ((1 - beta * physicalF L P k) / (1 - beta * u k)) := by ring
      _ ≤ 1 * ((1 - beta * physicalF L P k) / (1 - beta * u k)) :=
        mul_le_mul_of_nonneg_right hN hrec0
      _ ≤ _ := by simpa using hrec
  rw [physicalChildProfile_eq_normalized B hL, mul_div_assoc]
  calc
    _ ≤ (10000 * B * Real.sqrt (∑ i, L i)) * (1 / (1 - beta)) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

end MonoidProduct.ColoredInversion
