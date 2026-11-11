import MonoidProduct.Tropical.UtriChainQueryReduction
import MonoidProduct.Tropical.PureWidthInduction

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MonoidProduct.Tropical.LocalQuery.UtriChainQuery
open QuantumQueryComplexity

/-- Universal constants, independent of width, length, alphabet and precision. -/
noncomputable def prefactor : ℝ := 24 + 2 * (PureWidth.coefficient 0 + 3)
/-- The universal exponential base includes enumeration of all state subsets. -/
def exponentialBase : ℝ := 2 * (PureWidth.stepConstant + 2)

/-- The universal prefactor is nonnegative. -/
theorem prefactor_nonneg : 0 ≤ prefactor := by
  unfold prefactor
  linarith [PureWidth.coefficient_nonneg 0]

/-- Increasing the width can only increase the pure exponential bound. -/
theorem base_ge_one : 1 ≤ PureWidth.stepConstant + 2 := by
  norm_num [PureWidth.stepConstant]

/-- The explicit universal exponential base is positive. -/
theorem exponentialBase_pos : 0 < exponentialBase := by
  norm_num [exponentialBase, PureWidth.stepConstant]

/-- Pure products in every dimension, including the three small dimensions. -/
theorem pure_all_widths {S : Type} [Fintype S] [DecidableEq S]
    {k : ℕ} {L : S → TMat k} (hL : ∀ a, IsPure (L a)) (n : ℕ) :
    HasDual (linProd L n)
      (prefactor * (PureWidth.stepConstant + 2) ^ k * Real.sqrt n) := by
  classical
  have hP := prefactor_nonneg
  have hB := base_ge_one
  have hc := PureWidth.coefficient_nonneg 0
  rcases k with _ | _ | _ | k
  · apply (hasDual_const (f := linProd L n) (fun x y => by
      funext i; exact Fin.elim0 i)).mono
    positivity
  · apply (hasDual_const (f := linProd L n) (fun x y => by
      apply tmat_ext_of_isUtri (isUtri_linProd (fun a => (hL a).toIsUtri) n x)
        (isUtri_linProd (fun a => (hL a).toIsUtri) n y)
      intro i j hij
      have := i.isLt
      have := j.isLt
      have := Fin.lt_def.mp hij
      omega)).mono
    positivity
  · apply (hasDual_widthTwo (fun a => (hL a).toIsUtri) n).mono
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hp : 24 ≤ prefactor := by unfold prefactor; linarith
    have hb : (1 : ℝ) ≤ (PureWidth.stepConstant + 2) ^ 2 := one_le_pow₀ hB
    norm_num only at ⊢
    exact hp.trans (le_mul_of_one_le_right hP hb)
  · apply (PureWidth.full_hasDual hL n).mono
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply mul_le_mul
    · unfold prefactor; linarith
    · exact pow_le_pow_right₀ hB (by omega)
    · positivity
    · exact hP

/-- Full matrix value for arbitrary unitriangular letters: a single
exponential in width times square-root length, on the original oracle. -/
theorem full_hasDual {S : Type} [Fintype S] [DecidableEq S]
    {k : ℕ} {L : S → TMat k} (hL : ∀ a, IsUtri (L a)) (n : ℕ) :
    HasDual (linProd L n) (2 * prefactor * exponentialBase ^ k * Real.sqrt n) := by
  exact of_pure_bound hL n prefactor_nonneg base_ge_one
    (fun l hl => pure_all_widths hl n)

/-- Native bounded-error query complexity for the actual full matrix product.
No recurrence, subroutine, or algorithmic hypothesis appears in this result. -/
theorem full_qQueryOn_upper {S X : Type} [Fintype S] [DecidableEq S]
    [Fintype X] [DecidableEq X] {k : ℕ} {L : S → TMat k}
    (hL : ∀ a, IsUtri (L a)) {n : ℕ} (read : X → Fin n → S) :
    (qQueryOn read (fun x => linProd L n (read x)) (1 / 3) : ℝ) ≤
      32768 * prefactor * exponentialBase ^ k * Real.sqrt n := by
  classical
  have hp := prefactor_nonneg
  have h := qQueryOn_third_le_of_hasDualOn_hom
    ((full_hasDual hL n).hasDualOn.comap read)
    (by unfold exponentialBase PureWidth.stepConstant; positivity)
  simp only [id_eq] at h
  convert h using 1; ring

/-- The empty word requires exactly zero queries, for any alphabet of matrices. -/
theorem full_qQueryOn_zero {S X : Type} [Fintype S] [DecidableEq S]
    [Fintype X] [DecidableEq X] {k : ℕ} (L : S → TMat k)
    (read : X → Fin 0 → S) :
    qQueryOn read (fun x => linProd L 0 (read x)) (1 / 3) = 0 := by
  classical
  exact qQueryOn_eq_zero_of_const read (fun x y => by simp [linProd_zero]) (by norm_num)

end MonoidProduct.Tropical.LocalQuery.UtriChainQuery
