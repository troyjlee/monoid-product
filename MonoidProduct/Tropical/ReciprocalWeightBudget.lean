import MonoidProduct.Stock.ColoredContinuationGeometry
import MonoidProduct.Stock.ColoredContinuationScalar
import MonoidProduct.Stock.ColoredContinuationProfiles
import MonoidProduct.Tropical.NeighborPotential

set_option linter.style.header false

/-!
# Reciprocal-weight budgets for arbitrary hidden-neighbor blocks

This transports the numerical stock lemmas to arbitrary real block masses, not
colored words. It proves the two continuation bounds in `constant.tex`,
`eq:ut-reciprocal`, and their one-tenth potential saving. No locator, dual vectors,
or independence of samples is assumed or constructed here. The selected child
is fixed outside the auxiliary probability space. The geometric hypotheses are
length conservation, central contraction, and the (weakened) potential loss.
-/
namespace MonoidProduct.Tropical.ReciprocalWeightBudget

open scoped BigOperators
open MonoidProduct.ColoredInversion
open StochasticWeights

/-- Parent budget with `a = 10000 B` and `b = B`; real division also defines it
at zero, but all saving theorems require a strictly positive parent mass. -/
noncomputable def budget (B L P : ℝ) : ℝ := B * (10000 * Real.sqrt L - P / L)

/-- Exact moments imply the manuscript's reciprocal and deterministic norm
inequalities, with `beta = 1/10000`, `theta = 99/100`. The finite law is normalized
explicitly and may correlate both samples arbitrarily. -/
theorem exact_reciprocal_bounds {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (q f : Fin 2 → ℝ) (u : Ω → Fin 2 → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hws : ∑ ω, w ω = 1)
    (hq : ∀ i, 1 / 4 ≤ q i) (hqs : ∑ i, q i = 1)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hu : ∀ ω i, 0 ≤ u ω i ∧ u ω i ≤ 1)
    (hm : ∀ i, expect w (fun ω => u ω i) = f i)
    (hs : ∀ i, expect w (fun ω => (u ω i) ^ 2) ≤ f i) (k : Fin 2) :
    expect w (fun ω => (1 - beta * f k) *
      Real.sqrt (mix q (fun i => (1 - beta * u ω i) ^ 2)) /
        (1 - beta * u ω k)) ≤ 1 - theta * beta * mix q f ∧
    Real.sqrt (mix q (fun i => (1 - beta * f i) ^ 2)) ≤
      1 - theta * beta * mix q f := by
  have hslack (i) : f i ≤ (1 + epsilon) * f i := by
    norm_num [epsilon]; linarith [(hf i).1]
  exact ⟨reciprocal_weight_bound w q f u hw hws hq hqs hf hu
    (fun i => by rw [hm i]; exact ⟨le_rfl, hslack i⟩)
    (fun i => (hs i).trans (hslack i)) k,
    deterministic_weight_bound (fun i => by linarith [hq i]) hqs hf⟩

/-- Geometric data of two nonempty induced children after erasing one block.
`loss` is weaker than exact loss `d sqrt d`, and permits any block partition.
Empty children are deliberately excluded and handled separately below. -/
structure Erasure (L d P : ℝ) where
  lengths : Fin 2 → ℝ
  potentials : Fin 2 → ℝ
  parent_pos : 0 < L
  erased_nonneg : 0 ≤ d
  lengths_pos : ∀ i, 0 < lengths i
  lengths_sum : ∑ i, lengths i = L - d
  contraction : ∀ i, 4 * lengths i ≤ 3 * L
  potential_nonneg : 0 ≤ P
  potential_bounds : ∀ i, 0 ≤ potentials i ∧
    potentials i ≤ lengths i * Real.sqrt (lengths i)
  loss : P - 2 * d * Real.sqrt L ≤ ∑ i, potentials i

/-- Exact one-block potential loss implies the weaker loss used by the ledger.
This connects `P - P₁ - P₂ = d sqrt d` to the abstract erasure hypotheses. -/
theorem loss_of_exact {L d P : ℝ} {pots : Fin 2 → ℝ}
    (hd : 0 ≤ d) (hdL : d ≤ L)
    (hexact : P - (∑ i, pots i) = d * Real.sqrt d) :
    P - 2 * d * Real.sqrt L ≤ ∑ i, pots i := by
  have h := NeighborPotential.erased_potential_le hd hdL
  unfold NeighborPotential.massPotential at h
  have hn : 0 ≤ d * Real.sqrt L := mul_nonneg hd (Real.sqrt_nonneg L)
  linarith

/-- The small-erasure geometric ledger converts the proved conditional norm
bound into a saving of `B P/(10 L)`. It does not require an upper bound on `P`. -/
theorem geometric_saving {L d P B v : ℝ} (e : Erasure L d P) (hB : 0 ≤ B)
    (hv : v ≤ 10000 * B * Real.sqrt (∑ i, e.lengths i) -
      theta * B * (Real.sqrt (∑ i, e.lengths i) *
        mix (physicalQ e.lengths) (physicalF e.lengths e.potentials))) :
    v ≤ budget B L P - B * P / L / 10 := by
  have hS := physical_total_pos e.lengths_pos
  have hSL : (∑ i, e.lengths i) ≤ L := by rw [e.lengths_sum]; linarith [e.erased_nonneg]
  have hroot := weighted_potential_lower e.lengths e.potentials
    e.parent_pos hS hSL e.lengths_pos e.contraction
    (fun i => (e.potential_bounds i).1) e.loss
  rw [← physical_root_mix_eq e.lengths_pos] at hroot
  have hm := mul_le_mul_of_nonneg_left hroot
    (show 0 ≤ theta * B by unfold theta; positivity)
  apply ContinuationBudget.small_erasure_saving_physical e.parent_pos e.erased_nonneg
    (by rw [e.lengths_sum] at hS; linarith) e.potential_nonneg hB
  have hg := hv.trans (sub_le_sub_left hm (10000 * B * Real.sqrt (∑ i, e.lengths i)))
  rw [e.lengths_sum] at hg
  convert hg using 1; norm_num [theta]; ring

/-- A quarter-parent lower bound implies the normalized balance condition,
since erasure only decreases the total surviving mass. -/
theorem proportion_lower {L d P : ℝ} (e : Erasure L d P)
    (hlower : ∀ i, L ≤ 4 * e.lengths i) (i : Fin 2) :
    1 / 4 ≤ physicalQ e.lengths i := by
  apply (le_div_iff₀ (physical_total_pos e.lengths_pos)).mpr
  rw [e.lengths_sum]
  linarith [hlower i, e.erased_nonneg]

/-- Both genuine continuation loads save the parent potential. The negative
bound is pointwise in the auxiliary history; the positive bound averages a fixed
selected child. Exact moments and a normalized finite law suffice, with no
independence hypothesis. Balance is required only for the positive bound. -/
theorem small_continuations {Ω : Type*} [Fintype Ω]
    {L d P B : ℝ} (e : Erasure L d P) (hB : 0 ≤ B)
    (hq : ∀ i, 1 / 4 ≤ physicalQ e.lengths i)
    (w : Ω → ℝ) (u : Ω → Fin 2 → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hws : ∑ ω, w ω = 1)
    (hu : ∀ ω i, 0 ≤ u ω i ∧ u ω i ≤ 1)
    (hm : ∀ i, expect w (fun ω => u ω i) = physicalF e.lengths e.potentials i)
    (hs : ∀ i, expect w (fun ω => (u ω i) ^ 2) ≤ physicalF e.lengths e.potentials i)
    (k : Fin 2) :
    (∀ ω, (∑ i, gamma (physicalQ e.lengths) (u ω) i *
      physicalChildProfile B e.lengths e.potentials i) ≤ budget B L P - B * P / L / 10) ∧
    expect w (fun ω => physicalChildProfile B e.lengths e.potentials k /
      gamma (physicalQ e.lengths) (u ω) k) ≤ budget B L P - B * P / L / 10 := by
  have hslack (i) : physicalF e.lengths e.potentials i ≤
      (1 + epsilon) * physicalF e.lengths e.potentials i := by
    have hf := (physicalF_mem_unit e.lengths_pos e.potential_bounds i).1
    norm_num [epsilon]; linarith
  constructor
  · intro ω
    exact geometric_saving e hB (physical_negative_continuation_saving hB
      e.lengths_pos e.potential_bounds (hu ω))
  · apply geometric_saving e hB
    exact physical_positive_continuation_saving w e.lengths e.potentials u hB
      e.lengths_pos e.potential_bounds hw hws hq hu
      (fun i => by rw [hm i]; exact ⟨le_rfl, hslack i⟩)
      (fun i => (hs i).trans (hslack i)) k

/-- For large erasures the reciprocal continuation saves potential pointwise,
without balanced child proportions or any moment hypothesis. -/
theorem large_positive_continuation {L d P B : ℝ} (e : Erasure L d P)
    (hB : 0 ≤ B) (hd : L / 8 ≤ d) (hP : P ≤ L * Real.sqrt L)
    (u : Fin 2 → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (k : Fin 2) :
    physicalChildProfile B e.lengths e.potentials k / gamma (physicalQ e.lengths) u k ≤
      budget B L P - B * P / L / 10 := by
  apply ContinuationBudget.large_erasure_saving_physical e.parent_pos hd hP hB
  simpa only [e.lengths_sum] using
    physical_positive_continuation_crude hB e.lengths_pos e.potential_bounds hu k

/-- Large negative continuations satisfy the same saving pointwise. -/
theorem large_negative_continuation {L d P B : ℝ} (e : Erasure L d P)
    (hB : 0 ≤ B) (hd : L / 8 ≤ d) (hP : P ≤ L * Real.sqrt L)
    (u : Fin 2 → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    (∑ i, gamma (physicalQ e.lengths) u i *
      physicalChildProfile B e.lengths e.potentials i) ≤
      budget B L P - B * P / L / 10 := by
  apply ContinuationBudget.large_erasure_saving_physical e.parent_pos hd hP hB
  have hh := physical_negative_continuation_crude hB e.lengths_pos e.potential_bounds hu
  rw [e.lengths_sum] at hh
  apply hh.trans
  apply (le_div_iff₀ (show 0 < 1 - beta by norm_num [beta])).mpr
  have hn : 0 ≤ 10000 * B * Real.sqrt (L - d) := by positivity
  norm_num [beta] at *
  linarith

/-- Terminal histories have no continuation and meet the same saving ledger. -/
theorem terminal_continuation {L P B : ℝ} (hL : 0 < L)
    (hP : P ≤ L * Real.sqrt L) (hB : 0 ≤ B) :
    0 ≤ budget B L P - B * P / L / 10 :=
  ContinuationBudget.terminal_saving_physical hL hP hB

/-- A surviving single child needs no random sample. Its ordinary square-root
upper bound suffices after a large erasure; zero mass is allowed for that child. -/
theorem large_single_child {L d P B M Q : ℝ}
    (hL : 0 < L) (hd : L / 8 ≤ d) (hP : P ≤ L * Real.sqrt L)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hML : M ≤ L - d) (hQ : 0 ≤ Q) :
    budget B M Q ≤ budget B L P - B * P / L / 10 := by
  apply ContinuationBudget.large_erasure_saving_physical hL hd hP hB
  have hroot := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hML)
    (show 0 ≤ 10000 * B by positivity)
  have hsub : budget B M Q ≤ 10000 * B * Real.sqrt M := by
    unfold budget
    have hh : 0 ≤ B * (Q / M) := mul_nonneg hB (div_nonneg hQ hM)
    nlinarith
  have hh := hsub.trans hroot
  apply hh.trans
  apply (le_div_iff₀ (show 0 < 1 - beta by norm_num [beta])).mpr
  have hn : 0 ≤ 10000 * B * Real.sqrt (L - d) := by positivity
  norm_num [beta] at *
  linarith

/-- The uniform one-tenth saving pays a local expected load `C P/L` when
`B ≥ 10 C`. This is the scalar recurrence closure, not a dual-feasibility proof. -/
theorem pay_preparation {L P B C v : ℝ} (hL : 0 ≤ L) (hP : 0 ≤ P)
    (hpay : 10 * C ≤ B) (hv : v ≤ budget B L P - B * P / L / 10) :
    C * (P / L) + v ≤ budget B L P := by
  apply ContinuationBudget.close_recurrence (div_nonneg hP hL) hpay
  simpa only [mul_div_assoc] using hv

end MonoidProduct.Tropical.ReciprocalWeightBudget
