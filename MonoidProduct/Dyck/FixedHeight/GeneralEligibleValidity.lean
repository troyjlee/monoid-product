import MonoidProduct.Dyck.FixedHeight.EligibleLiftOneValidity
import MonoidProduct.Dyck.FixedHeight.GeneralFinalValidityHull

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Total nonempty eligible-lift validity using only the lower physical product -/
namespace MonoidProduct.FixedHeight
open QuantumQueryComplexity MonoidProduct.M2 CarrierBase MonoidProduct.Infix
attribute [local instance] Classical.propDecidable
variable {q : ℕ}

/-- Original physical-window event existence, never a compressed event oracle. -/
noncomputable def generalEventWindowExists {n : ℕ} (J : Window) (x : M2Word n) : Bool :=
  decide (∃ e, IsEvent (extendWord x) q e ∧ e.Within J)

/-- Positive explicit lower-product coefficient for total event existence tests. -/
noncomputable def generalEventWindowConstant (F : GeneralTerminal.LowerProductDual q) : ℝ :=
  2 * (F.coefficient + 1)

theorem generalEventWindowConstant_pos (F : GeneralTerminal.LowerProductDual q) :
    0 < generalEventWindowConstant F := by
  unfold generalEventWindowConstant
  have := F.nonneg
  positivity

/-- The event test is exact lower-height zero testing, with its charged coefficient. -/
theorem generalEventWindowExists_hasDual (F : GeneralTerminal.LowerProductDual q)
    {n : ℕ} (J : Window) (hhi : J.hi ≤ n) :
    HasDual (generalEventWindowExists (q := q) (n := n) J)
      (generalEventWindowConstant F * Real.sqrt (J.length : ℝ)) := by
  apply ((GeneralTerminal.physicalZero_hasDual F J hhi).ofEq (fun x => by
    simp only [generalEventWindowExists,physicalProduct_q_zero_iff_event])).mono
  unfold generalEventWindowConstant
  have := Real.sqrt_nonneg (J.length : ℝ)
  nlinarith

/-- Signed-hull verification is total, including malformed reversed endpoints. -/
theorem generalSourceHull_hasDual (F : GeneralTerminal.LowerProductDual q)
    {n : ℕ} (e : SourceHull n) :
    HasDual (fun x : M2Word n => decide (IsEvent (extendWord x) q e.event))
      (GeneralTerminal.eventValidityConstant F * Real.sqrt (eventHullWidth e.1 e.2.1 : ℝ)) :=
  GeneralTerminal.eventValid_hasDual F e.1 e.2.1 e.2.2

/-- Fixed public coefficient for all nonempty source-lift label validity. -/
noncomputable def generalLiftValidityConstant (F : GeneralTerminal.LowerProductDual q) : ℝ := 6 * (GeneralTerminal.eventValidityConstant F + generalEventWindowConstant F)

/-- The shared nonempty validity coefficient is strictly positive. -/
theorem generalLiftValidityConstant_pos (F : GeneralTerminal.LowerProductDual q) : 0 < generalLiftValidityConstant (F : GeneralTerminal.LowerProductDual q) := by
  unfold generalLiftValidityConstant
  have := generalEventWindowConstant_pos F
  have := GeneralTerminal.eventValidityConstant_pos F
  positivity

private theorem root_mono {c d : ℝ} {a b : ℕ} (hc : 0 ≤ c) (hcd : c ≤ d) (hab : a ≤ b) :
    c * Real.sqrt (a : ℝ) ≤ d * Real.sqrt (b : ℝ) :=
  (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hab)) hc).trans
    (mul_le_mul_of_nonneg_right hcd (Real.sqrt_nonneg _))

/-- Total physical consecutivity dual for two signed level-one source hulls. -/
theorem generalSourcePair_hasDual (F : GeneralTerminal.LowerProductDual q) {n : ℕ} (e f : SourceHull n) :
    HasDual (fun x : M2Word n => decide (ConsecutiveEvent (extendWord x) q e.event f.event))
      (generalLiftValidityConstant F * Real.sqrt (eventPairWidth e.1 e.2.1 f.1 f.2.1 : ℝ)) := by
  let D := (GeneralTerminal.eventValidityConstant F + generalEventWindowConstant F) *
    Real.sqrt (eventPairWidth e.1 e.2.1 f.1 f.2.1 : ℝ)
  let g : Fin 3 → M2Word n → Bool := fun p =>
    if p = 0 then fun x => decide (IsEvent (extendWord x) q e.event)
    else if p = 1 then fun x => decide (IsEvent (extendWord x) q f.event)
    else generalEventWindowExists (q := q) ⟨e.event.start+1,f.event.finish⟩
  have hC := generalEventWindowConstant_pos F
  have hE := GeneralTerminal.eventValidityConstant_pos F
  have hg : ∀ p : Fin 3, HasDual (g p) D := by
    intro p
    fin_cases p
    · change HasDual (fun x : M2Word n => decide (IsEvent (extendWord x) q e.event)) D
      apply (generalSourceHull_hasDual F e).mono
      exact root_mono (GeneralTerminal.eventValidityConstant_pos F).le (by linarith)
        (by dsimp [eventHullWidth,eventPairWidth]; omega)
    · change HasDual (fun x : M2Word n => decide (IsEvent (extendWord x) q f.event)) D
      apply (generalSourceHull_hasDual F f).mono
      exact root_mono (GeneralTerminal.eventValidityConstant_pos F).le (by linarith)
        (by dsimp [eventHullWidth,eventPairWidth]; omega)
    · change HasDual (generalEventWindowExists (q := q) ⟨e.event.start+1,f.event.finish⟩) D
      apply (generalEventWindowExists_hasDual F _ (Nat.le_of_lt f.2.1.isLt)).mono
      exact root_mono hC.le (by linarith)
        (by dsimp [Window.length,eventPairWidth,SourceHull.event]; omega)
  have h := HasDual.combine (fun z : Fin 3 → Bool =>
    decide (z 0 = true ∧ z 1 = true ∧ e.event.start < f.event.start ∧ z 2 = false))
    (fun _ => show 0 ≤ D by dsimp [D]; positivity) hg
  have he := h.ofEq (g := fun x : M2Word n =>
      decide (ConsecutiveEvent (extendWord x) q e.event f.event)) (fun x => by
    apply Bool.decide_congr
    simp only [g,ite_true,decide_eq_true_eq]
    norm_num only [Fin.reduceEq,ite_false,ite_true]
    simp only [generalEventWindowExists,decide_eq_true_eq,decide_eq_false_iff_not]
    constructor
    · rintro ⟨he,hf,hef,hn⟩
      exact (consecutiveEvent_iff_no_middle he hf hef).mpr hn
    · intro h
      exact ⟨h.1,h.2.1,h.2.2.1,(consecutiveEvent_iff_no_middle h.1 h.2.1 h.2.2.1).mp h⟩)
  convert he using 1
  simp [generalLiftValidityConstant,D]
  ring

/-- Total last-source dual checks the actual suffix through the host upper endpoint. -/
theorem generalSourceEnd_hasDual (F : GeneralTerminal.LowerProductDual q) {n : ℕ} (J : Window) (hhi : J.hi ≤ n) (e : SourceHull n) :
    HasDual (fun x : M2Word n => decide (IsLastEvent (extendWord x) J q e.event))
      (generalLiftValidityConstant F * Real.sqrt ((J.hi-e.event.start : ℕ) : ℝ)) := by
  have hC := generalEventWindowConstant_pos F
  have hE := GeneralTerminal.eventValidityConstant_pos F
  by_cases heJ : e.event.Within J
  · have hv := (generalSourceHull_hasDual F e).mono
      (root_mono (GeneralTerminal.eventValidityConstant_pos F).le le_rfl (show eventHullWidth e.1 e.2.1 ≤ J.hi-e.event.start by
        have := heJ.2; dsimp [eventHullWidth,SourceHull.event] at *; omega))
    have hz := (generalEventWindowExists_hasDual F (n := n) ⟨e.event.start+1,J.hi⟩ hhi).mono
      (root_mono hC.le le_rfl (show (Window.mk (e.event.start+1) J.hi).length ≤
        J.hi-e.event.start by dsimp [Window.length]; omega))
    have h := HasDual.combine₂ (fun u v : Bool => decide (u = true ∧ v = false))
      (by positivity) (by positivity) hv hz
    have he := h.ofEq (g := fun x : M2Word n =>
        decide (IsLastEvent (extendWord x) J q e.event)) (fun x => by
      apply Bool.decide_congr
      simp only [generalEventWindowExists,decide_eq_true_eq,decide_eq_false_iff_not]
      constructor
      · rintro ⟨he,hn⟩
        exact (isLastEvent_iff_no_tail he heJ).mpr hn
      · intro h
        exact ⟨h.1,(isLastEvent_iff_no_tail h.1 heJ).mp h⟩)
    apply he.mono
    have hs := Real.sqrt_nonneg ((J.hi-e.event.start : ℕ) : ℝ)
    unfold generalLiftValidityConstant
    nlinarith
  · have hz (x : M2Word n) : ¬ IsLastEvent (extendWord x) J q e.event := fun h => heJ h.2.1
    exact (hasDual_const (fun x y => by simp only [hz,decide_false])).mono
      (mul_nonneg (generalLiftValidityConstant_pos F).le (Real.sqrt_nonneg _))

/-- All nonempty final labels have total exact validity factors with their literal
physical span. EMPTY is deliberately left to its asymmetric E₁ factor. -/
theorem generalLiftNonemptyValid_hasDual (F : GeneralTerminal.LowerProductDual q) {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (p : EligibleLiftOutput n) (hne : p ≠ .empty) :
    HasDual (fun x : M2Word n => decide (p.Valid q J S x))
      (generalLiftValidityConstant F * Real.sqrt (eventOneOutputSpan J p : ℝ)) := by
  have hn (w : ℕ) : 0 ≤ generalLiftValidityConstant F * Real.sqrt (w : ℝ) :=
    mul_nonneg (generalLiftValidityConstant_pos F).le (Real.sqrt_nonneg _)
  cases p with
  | fail => exact (hasDual_const (fun _ _ => rfl)).mono (hn _)
  | empty => exact (hne rfl).elim
  | pair e f =>
      by_cases hg : e.event.start ∈ S.starts ∧ e.event.Within J ∧ f.event.Within J ∧
          e.event.sign = f.event.sign
      · exact (generalSourcePair_hasDual F e f).ofEq (fun x => by
          apply Bool.decide_congr
          constructor
          · intro h
            exact ⟨⟨hg.1,hg.2.1,hg.2.2.1,h⟩,hg.2.2.2⟩
          · intro h
            exact h.1.2.2.2)
      · have hz (x : M2Word n) : ¬ (EligibleLiftOutput.pair e f).Valid q J S x :=
          fun h => hg ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.2⟩
        exact (hasDual_const (fun x y => by simp only [hz,decide_false])).mono (hn _)
  | split e f =>
      by_cases hg : e.event.start ∈ S.starts ∧ e.event.Within J ∧ f.event.Within J ∧
          e.event.sign ≠ f.event.sign
      · exact (generalSourcePair_hasDual F e f).ofEq (fun x => by
          apply Bool.decide_congr
          constructor
          · intro h
            exact ⟨⟨hg.1,hg.2.1,hg.2.2.1,h⟩,hg.2.2.2⟩
          · intro h
            exact h.1.2.2.2)
      · have hz (x : M2Word n) : ¬ (EligibleLiftOutput.split e f).Valid q J S x :=
          fun h => hg ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.2⟩
        exact (hasDual_const (fun x y => by simp only [hz,decide_false])).mono (hn _)
  | endEvent e =>
      by_cases hg : e.event.start ∈ S.starts
      · exact (generalSourceEnd_hasDual F J hhi e).ofEq (fun x => by
          simp only [EligibleLiftOutput.Valid,hg,true_and])
      · have hz (x : M2Word n) : ¬ (EligibleLiftOutput.endEvent e).Valid q J S x :=
          fun h => hg h.1
        exact (hasDual_const (fun x y => by simp only [hz,decide_false])).mono (hn _)

/-- Actual PSD physical-query Gram factors for every nonempty final label. -/
theorem exists_generalLiftNonemptyValidityGram (F : GeneralTerminal.LowerProductDual q) {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (p : EligibleLiftOutput n) (hne : p ≠ .empty) :
    ∃ G : Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ,
      G.PosSemidef ∧
      (∀ x y, gramROn id G x y =
        if decide (p.Valid q J S x) = decide (p.Valid q J S y) then 0 else 1) ∧
      ∀ b x, gramCostOn G b x ≤
        generalLiftValidityConstant F * Real.sqrt (eventOneOutputSpan J p : ℝ) :=
  MonoidProduct.Stock.PreparationOutput.exists_validityGram _
    (generalLiftNonemptyValid_hasDual F J S hhi p hne)

end MonoidProduct.FixedHeight
