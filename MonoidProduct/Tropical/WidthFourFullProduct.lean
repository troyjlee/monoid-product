import MonoidProduct.Tropical.WidthFourScalarAllLengths
import MonoidProduct.Tropical.ProperProductInterface

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Full pure four-state matrix values
The constructed exact scalar optimizer supplies the only previously missing
entry. Pairing it with actual proper products gives full matrix values at
square-root cost. Canonical top witnesses are a separate output construction.
-/
namespace MonoidProduct.Tropical.WidthFourFullProduct
open QuantumQueryComplexity ExactHistory LocalQuery WidthFourScalar

/-- Proper entries and the omitted top entry determine the entire matrix,
with exactly the same output equality kernel. No unitriangularity is needed. -/
theorem matrix_eq_iff_proper_top {k : ℕ} (M N : TMat (k + 2)) :
    M = N ↔ properEntries M = properEntries N ∧
      M 0 (Fin.last (k + 1)) = N 0 (Fin.last (k + 1)) := by
  classical
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨hp, ht⟩
    funext i j
    by_cases h : i = 0 ∧ j = Fin.last (k + 1)
    · rcases h with ⟨rfl, rfl⟩
      exact ht
    · have he := congrFun (congrFun hp i) j
      simpa only [properEntries, ite_eq_right h] using he

/-- Explicit universal dual coefficient for full matrix values. -/
noncomputable def fullDualConstant : ℝ :=
  4 * WidthThree.fullDualConstant + scalarDualConstant

/-- The full-product coefficient is nonnegative. -/
theorem fullDualConstant_nonneg : 0 ≤ fullDualConstant := by
  unfold fullDualConstant
  exact add_nonneg (mul_nonneg (by norm_num) WidthThree.fullDualConstant_nonneg)
    scalarDualConstant_nonneg

variable {S X I : Type} [Fintype S] [DecidableEq S] {letter : S → TMat 4}

open Classical in
/-- Unconditional exact dual factors for the entire pure four-state product at
every length, including zero. Kernel equivalence adds no projection mask. -/
theorem hasDual (hL : ∀ s, IsPure (letter s)) (n : ℕ) :
    HasDual (linProd letter n) (fullDualConstant * Real.sqrt n) := by
  have hp := LocalQuery.hasDual_pair (hasDual_pureFour_proper hL n) (scalar_hasDual hL n)
  have hh := hp.ofKer (f' := linProd letter n) (fun x y => by
    simp only [Prod.mk.injEq]
    exact (matrix_eq_iff_proper_top (linProd letter n x) (linProd letter n y)).symm)
  convert hh using 1
  unfold fullDualConstant
  ring

variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

/-- Full matrix factors remain supported on an injective original-position
selection; other physical oracle positions have exactly zero vectors. -/
theorem supported (hL : ∀ s, IsPure (letter s)) {n : ℕ} {e : Fin n → I}
    (he : Function.Injective e) (read : X → I → S) :
    HasSupportedDual read (fun x => linProd letter n (fun j => read x (e j)))
      (Set.range e) (fullDualConstant * Real.sqrt n) :=
  supported_of_local he read (hasDual hL n)

/-- Native bounded-error square-root query bound for the entire matrix value,
with no alphabet-size, numerical-precision or length restriction. -/
theorem qQueryOn_upper (hL : ∀ s, IsPure (letter s)) {n : ℕ}
    (read : X → Fin n → S) :
    (qQueryOn read (fun x => linProd letter n (read x)) (1 / 3) : ℝ) ≤
      (16384 * fullDualConstant) * Real.sqrt n := by
  have h := qQueryOn_third_le_of_hasDualOn_hom ((hasDual hL n).hasDualOn.comap read)
    (mul_nonneg fullDualConstant_nonneg (Real.sqrt_nonneg _))
  simpa only [mul_assoc, id_eq] using h

end MonoidProduct.Tropical.WidthFourFullProduct
