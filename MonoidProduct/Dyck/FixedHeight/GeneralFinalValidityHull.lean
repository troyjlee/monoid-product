import MonoidProduct.Dyck.FixedHeight.GeneralEventSearchSpec
import MonoidProduct.Dyck.FixedHeight.EventSemanticsQueries
import MonoidProduct.Dyck.FixedHeight.GeneralBoundaryFamily

set_option linter.style.header false
set_option linter.unusedSectionVars false

namespace MonoidProduct.FixedHeight.GeneralTerminal
open QuantumQueryComplexity
attribute [local instance] Classical.propDecidable
variable {q : ℕ}

/-- Explicit lower-height exact dual induction data on original physical windows.
No higher-height product oracle is supplied. -/
structure LowerProductDual (q : ℕ) where
  coefficient : ℝ
  nonneg : 0 ≤ coefficient
  dual : ∀ {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n),
    HasDual (fun x : Word n => physicalProduct q (M2.extendWord x) J)
      (coefficient * Real.sqrt (J.length : ℝ))

/-- Postprocessing the lower product to zero costs the general factor of two. -/
theorem physicalZero_hasDual (D : LowerProductDual q) {n : ℕ}
    (J : M2.Window) (hhi : J.hi ≤ n) :
    HasDual (fun x : Word n => decide (physicalProduct q (M2.extendWord x) J = DyckNF.zero))
      ((2 * D.coefficient) * Real.sqrt (J.length : ℝ)) := by
  have h := D.dual J hhi
  convert h.postcomp h.nonneg (fun p => decide (p = DyckNF.zero)) using 1 <;> ring

/-- Total signed level-q hull validity on arbitrary source inputs. -/
noncomputable def eventValid (q : ℕ) {n : ℕ} (i j : Fin n) (b : Bool) (x : Word n) : Bool :=
  decide (IsEvent (M2.extendWord x) q ⟨i.val, j.val, b⟩)

/-- The five raw physical observations used by the validity test: two endpoint
signs and full, left-trimmed, and right-trimmed lower zero tests. -/
noncomputable def eventFeatures (q : ℕ) {n : ℕ} (i j : Fin n) (b : Bool) :
    Fin 5 → Word n → Bool
  | 0, x => decide (x i = some b)
  | 1, x => decide (x j = some b)
  | 2, x => decide (physicalProduct q (M2.extendWord x) ⟨i.val, j.val + 1⟩ = DyckNF.zero)
  | 3, x => decide (physicalProduct q (M2.extendWord x) ⟨i.val + 1, j.val + 1⟩ = DyckNF.zero)
  | _, x => decide (physicalProduct q (M2.extendWord x) ⟨i.val, j.val⟩ = DyckNF.zero)

/-- Combining the actual physical observations decides signed event validity,
including all inputs where the proposed event does not exist. -/
theorem eventValid_features {n : ℕ} (i j : Fin n) (hij : i ≤ j) (b : Bool)
    (x : Word n) : eventValid q i j b x =
      decide (eventFeatures q i j b 0 x = true ∧ eventFeatures q i j b 1 x = true ∧
        eventFeatures q i j b 2 x = true ∧ eventFeatures q i j b 3 x = false ∧
        eventFeatures q i j b 4 x = false) := by
  apply Bool.decide_congr
  simp only [isEvent_q_iff_minimalZeroHull, GeneralMinimalZeroHull, M2.extendWord_fin,
    eventFeatures, decide_eq_true_eq, decide_eq_false_iff_not]
  exact and_iff_right hij

/-- An absolute coefficient for total signed-hull verification in physical queries. -/
noncomputable def eventValidityConstant (D : LowerProductDual q) : ℝ := 10 * (2 + (2*D.coefficient))

/-- The signed-hull coefficient is positive. -/
theorem eventValidityConstant_pos (D : LowerProductDual q) : 0 < eventValidityConstant D := by
  unfold eventValidityConstant
  have := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) D.nonneg)
  positivity

/-- Exact total signed-hull validity dual, with a square-root literal physical-span
cap and no event-membership premise or assumed compressed event oracle. -/
theorem eventValid_hasDual (D : LowerProductDual q) {n : ℕ} (i j : Fin n) (b : Bool) :
    HasDual (eventValid q i j b)
      (eventValidityConstant D * Real.sqrt (eventHullWidth i j : ℝ)) := by
  by_cases hij : i ≤ j
  · have hw : 1 ≤ eventHullWidth i j := by dsimp [eventHullWidth]; omega
    have hs : 1 ≤ Real.sqrt (eventHullWidth i j : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast hw)
    let budget := (2 + (2*D.coefficient)) * Real.sqrt (eventHullWidth i j : ℝ)
    have hD : 0 ≤ budget := by dsimp [budget]; have := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) D.nonneg); positivity
    have htwo : (2 : ℝ) ≤ budget := by
      dsimp [budget]
      have := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) D.nonneg)
      nlinarith [Real.sqrt_nonneg (eventHullWidth i j : ℝ)]
    have hzero (J : M2.Window) (hn : J.hi ≤ n) (hlen : J.length ≤ eventHullWidth i j) :
        HasDual (fun x : Word n =>
          decide (physicalProduct q (M2.extendWord x) J = DyckNF.zero)) budget := by
      apply (physicalZero_hasDual D J hn).mono
      have hsq : Real.sqrt (J.length : ℝ) ≤ Real.sqrt (eventHullWidth i j : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hlen)
      dsimp [budget]
      have := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) D.nonneg)
      nlinarith [Real.sqrt_nonneg (eventHullWidth i j : ℝ)]
    have hf : ∀ p : Fin 5, HasDual (eventFeatures q i j b p) budget := by
      intro p
      fin_cases p
      · exact (hasDual_ofCoord i (fun v => decide (v = some b))).mono htwo
      · exact (hasDual_ofCoord j (fun v => decide (v = some b))).mono htwo
      · exact hzero ⟨i.val, j.val + 1⟩ (by dsimp; have := j.isLt; omega) (by rfl)
      · exact hzero ⟨i.val + 1, j.val + 1⟩ (by dsimp; have := j.isLt; omega)
          (by dsimp [M2.Window.length, eventHullWidth]; omega)
      · exact hzero ⟨i.val, j.val⟩ (Nat.le_of_lt j.isLt)
          (by dsimp [M2.Window.length, eventHullWidth]; omega)
    have h := HasDual.combine (fun z : Fin 5 → Bool =>
      decide (z 0 = true ∧ z 1 = true ∧ z 2 = true ∧ z 3 = false ∧ z 4 = false))
      (fun _ => hD) hf
    have he := h.ofEq (fun x => (eventValid_features i j hij b x).symm)
    convert he using 1
    simp [eventValidityConstant, budget]
    ring
  · have hz (x : Word n) : eventValid q i j b x = false := by
      simp only [eventValid, decide_eq_false_iff_not]
      intro he
      have := event_start_le_finish he
      exact hij this
    exact (hasDual_const (fun x y => (hz x).trans (hz y).symm)).mono
      (mul_nonneg (eventValidityConstant_pos D).le (Real.sqrt_nonneg _))


/-- Full lower-height product duals induce physical-window duals with a charged
factor-two local-letter simulation, even when the lazy-letter map is not injective. -/
noncomputable def LowerProductDual.of_product (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ n, HasDual (orderedProd : (Fin n → DyckNF q) → DyckNF q)
      (C * Real.sqrt (n : ℝ))) : LowerProductDual q where
  coefficient := 2 * C
  nonneg := mul_nonneg (by norm_num) hC
  dual := by
    intro n J hhi
    have hp : HasDual (lazyProduct q J.length)
        ((2 * C) * Real.sqrt (J.length : ℝ)) := by
      have hh := ((h J.length).weighted_const (c₀ := 2) (by norm_num)).composeShared
        (fun _ => by norm_num) (fun i => hasDual_ofCoord i (lazyLetter q))
      convert hh using 1 <;> first | rfl | ring
    have hl := hp.pullback (physicalWindowEmb_injective J hhi)
    apply hl.ofEq
    intro x
    have he := GeneralBoundary.windowProduct_eq_lazyProduct (k := q) (M2.extendWord x) J
    change physicalProduct q (M2.extendWord x) J = _ at he
    rw [he]
    unfold pullbackFun
    congr 1
    funext i
    exact (M2.extendWord_fin x (physicalWindowEmb J hhi i)).symm

end MonoidProduct.FixedHeight.GeneralTerminal
