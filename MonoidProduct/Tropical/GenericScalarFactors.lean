import MonoidProduct.Tropical.WidthFourEntryAlphabet
import MonoidProduct.Tropical.WidthFourNativeSchedule
import MonoidProduct.Tropical.FiniteScalarValidation

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! # Generic semantic inputs for exact scalar optimization
Only genuine strict scalar threshold factors and proper-product factors are inputs.
The package quantifies over finite pure alphabets, permitting identity padding.
It does not assume an optimizer or a recurrence for the full product cost.
-/
namespace MonoidProduct.Tropical.GenericScalar
open QuantumQueryComplexity LocalQuery

/-- Uniform semantic factors at width `k+3`. Costs are independent of the
alphabet, word length, and numerical precision. -/
structure Factors (k : ℕ) where
  /-- Proper-product coefficient. -/
  properConstant : ℝ
  /-- Strict scalar threshold coefficient. -/
  realConstant : ℝ
  /-- Proper costs are nonnegative. -/
  proper_nonneg : 0 ≤ properConstant
  /-- Threshold costs are nonnegative. -/
  real_nonneg : 0 ≤ realConstant
  /-- Exact factors for every proper matrix value. -/
  proper : ∀ {S : Type} [Fintype S] [DecidableEq S] {letter : S → TMat (k + 3)},
    (∀ a, IsPure (letter a)) → ∀ n,
    HasDual (fun x => properEntries (linProd letter n x)) (properConstant * Real.sqrt n)
  /-- Exact factors for the actual strict full-top scalar comparison. -/
  realTest : ∀ {S : Type} [Fintype S] [DecidableEq S] {letter : S → TMat (k + 3)},
    (∀ a, IsPure (letter a)) → ∀ n (τ : ℝ),
    HasDual (fun x => decide ((τ : Trop) < linProd letter n x 0 (Fin.last (k + 2))))
      (realConstant * Real.sqrt n)

/-- Construct the proper part from actual full products one state smaller.
The only same-width assumption is the genuine strict scalar threshold factor. -/
noncomputable def Factors.of_smaller {k : ℕ} (P T : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T)
    (smaller : ∀ {S : Type} [Fintype S] [DecidableEq S] {letter : S → TMat (k + 2)},
      (∀ a, IsPure (letter a)) → ∀ n,
      HasDual (linProd letter n) (P * Real.sqrt n))
    (threshold : ∀ {S : Type} [Fintype S] [DecidableEq S] {letter : S → TMat (k + 3)},
      (∀ a, IsPure (letter a)) → ∀ n (τ : ℝ),
      HasDual (fun x => decide ((τ : Trop) < linProd letter n x 0 (Fin.last (k + 2))))
        (T * Real.sqrt n)) : Factors k where
  properConstant := 4 * P
  realConstant := T
  proper_nonneg := mul_nonneg (by norm_num) hP
  real_nonneg := hT
  realTest := threshold
  proper := by
    intro S _ _ letter hL n
    classical
    have h := LocalQuery.hasDual_pair
      (smaller (fun a => (hL a).leadingPrincipal) n)
      (smaller (fun a => (hL a).trailingPrincipal) n)
    have hd := h.postcomp_of_determined (by positivity : 0 ≤ P * Real.sqrt n + P * Real.sqrt n)
      (g := fun x => properEntries (linProd letter n x)) (by
        intro x y he
        apply properEntries_eq_of_principals
          (isUtri_linProd (fun a => (hL a).toIsUtri) n x)
          (isUtri_linProd (fun a => (hL a).toIsUtri) n y)
        · simpa only [leadingPrincipal_linProd (fun a => (hL a).toIsUtri)] using
            congrArg Prod.fst he
        · simpa only [trailingPrincipal_linProd (fun a => (hL a).toIsUtri)] using
            congrArg Prod.snd he)
    convert hd using 1; ring

variable {k : ℕ} (F : Factors k)
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]

open Classical in
/-- A public finite-domain floor supplies bottom incumbent tests for free. -/
theorem tropical_test {letter : S → TMat (k + 3)} (hL : ∀ a, IsPure (letter a))
    (n : ℕ) (t : Trop) :
    HasDual (fun x => decide (t < linProd letter n x 0 (Fin.last (k + 2))))
      (F.realConstant * Real.sqrt n) := by
  classical
  cases t using WithBot.recBotCoe with
  | coe a => exact F.realTest hL n a
  | bot =>
      exact (F.realTest hL n (FiniteThresholdBottom.lowerFloor
        (fun x => linProd letter n x 0 (Fin.last (k + 2))))).ofKer
          (fun x y => by simp only [FiniteThresholdBottom.lowerFloor_iff])

/-- The crossing-only optimum on the specified child words. All child words
use the same original full-record oracle, even when their addresses overlap. -/
noncomputable def crossingValue {b m : ℕ} (letter : S → TMat (k + 3))
    (e : Fin b → Fin m → I) (x : I → S) : Trop :=
  linProd (fun a => properEntries (linProd letter m (fun i => x (e a i)))) b id 0 (Fin.last (k + 2))

/-- A proper pure child product on an arbitrary known physical map.
Duplicated addresses are permitted and charged by shared-input composition. -/
theorem mapped_proper_hasDual {letter : S → TMat (k + 3)} (hL : ∀ a, IsPure (letter a))
    {m : ℕ} (e : Fin m → I) :
    HasDual (fun x : I → S => properEntries (linProd letter m (fun i => x (e i))))
      (2 * F.properConstant * Real.sqrt m) := by
  classical
  have h := ((F.proper hL m).weighted_const (c₀ := 2)
    (by norm_num)).composeShared (fun _ => by norm_num)
    (fun i => hasDual_ofCoord (e i) (id : S → S))
  convert h using 1 <;> try rfl
  ring

/-- Crossing coefficient for a fixed number of children. There is no
alphabet-size or numerical-precision term. -/
noncomputable def crossingConstant (b : ℕ) : ℝ :=
  4 * b * F.properConstant

/-- The crossing coefficient is nonnegative. -/
theorem crossingConstant_nonneg (b : ℕ) : 0 ≤ crossingConstant F b := by
  unfold crossingConstant
  exact mul_nonneg (by positivity) F.proper_nonneg

/-- The actual crossing scalar has a square-root clean dual from the proper factors,
with every physical child address charged. -/
theorem crossing_hasDual {letter : S → TMat (k + 3)} (hL : ∀ a, IsPure (letter a))
    {b m : ℕ} (e : Fin b → Fin m → I) :
    HasDual (crossingValue letter e) (crossingConstant F b * Real.sqrt m) := by
  classical
  have h := HasDual.combine'
    (fun z : Fin b → TMat (k + 3) => linProd z b id 0 (Fin.last (k + 2)))
    (fun _ : Fin b => show 0 ≤ 2 * F.properConstant * Real.sqrt m from
      mul_nonneg (mul_nonneg (by norm_num) F.proper_nonneg)
        (Real.sqrt_nonneg _))
    (fun a => mapped_proper_hasDual F hL (e a))
  convert h using 1 <;> try rfl
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold crossingConstant
  ring

/-- The exact local optimizer decomposition on child matrices: the larger
optimum is the maximum of the crossing call's target and the child tops. -/
theorem child_product_top_eq {letter : S → TMat (k + 3)} (hL : ∀ a, IsPure (letter a))
    {b m : ℕ} (e : Fin b → Fin m → I) (x : I → S) :
    linProd (fun a => linProd letter m (fun i => x (e a i))) b id 0 (Fin.last (k + 2)) =
      crossingValue letter e x ⊔
        Finset.univ.sup (fun a => linProd letter m (fun i => x (e a i)) 0 (Fin.last (k + 2))) := by
  exact PureOptimizationSplit.linProd_top_eq _
    (fun _ => isUtri_linProd (fun a => (hL a).toIsUtri) _ _) _ _


end MonoidProduct.Tropical.GenericScalar
