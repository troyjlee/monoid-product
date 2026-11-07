import MonoidProduct.Dyck.FixedHeight.GeneralFinalValidityHull

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Total exact verification of the canonical first level-q event output -/
namespace MonoidProduct.FixedHeight.GeneralTerminal
variable {q : ℕ}
open QuantumQueryComplexity
attribute [local instance] Classical.propDecidable

/-- Exact canonical-first validity requires a true hull and no event ending
strictly before its right endpoint; all tests are physical lower-M_q tests. -/
theorem firstEventIn_general_iff {x : ℕ → M2.LazyLetter} {J : M2.Window} {e : SignedEvent} :
    FirstEventIn x J q e ↔ IsEvent x q e ∧ e.Within J ∧
      physicalProduct q x ⟨J.lo,e.finish⟩ ≠ DyckNF.zero := by
  constructor
  · intro he
    refine ⟨he.1,he.2.1,fun hz => ?_⟩
    have := (he.general_prefix_threshold e.finish).mp hz
    omega
  · rintro ⟨he,heJ,hn⟩
    refine ⟨he,heJ,fun f hf hfJ => ?_⟩
    by_contra h
    have hlt : f.start < e.start := by omega
    have hfin := event_finish_strictMono hf he hlt
    exact hn ((physicalProduct_q_zero_iff_event q _ _).mpr ⟨f,hf,hfJ.1,hfin⟩)

/-- Total equality verification for the canonical finite finder output. -/
noncomputable def eventSearchValid (q : ℕ) {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n)
    (o : Option (SourceHull n)) (x : Word n) : Bool := decide (generalEventSearchSpec q J hhi x = o)

/-- Root-width coefficient for total finder-output verification. -/
noncomputable def eventSearchValidityConstant (D : LowerProductDual q) : ℝ :=
  2*(eventValidityConstant D+(2*D.coefficient))

/-- The total verification coefficient is positive. -/
theorem eventSearchValidityConstant_pos (D : LowerProductDual q) : 0 < eventSearchValidityConstant D := by
  unfold eventSearchValidityConstant
  positivity [eventValidityConstant_pos D,(mul_nonneg (by norm_num : (0:ℝ) ≤ 2) D.nonneg)]

/-- Every candidate output, including malformed hulls and NONE, has an exact
physical-root-cost Boolean dual without any higher-height product oracle. -/
theorem eventSearchValid_hasDual (D : LowerProductDual q) {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n)
    (o : Option (SourceHull n)) : HasDual (eventSearchValid q J hhi o)
      (eventSearchValidityConstant D*Real.sqrt (J.length:ℝ)) := by
  classical
  cases o with
  | none =>
    have h := physicalZero_hasDual D J hhi
    have hp := h.postcomp h.nonneg Bool.not
    have he := hp.ofEq (g := eventSearchValid q J hhi none) (fun x => by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true',decide_eq_false_iff_not,eventSearchValid,
        decide_eq_true_eq,generalEventSearchSpec_none q]
      exact not_congr (physicalProduct_q_zero_iff_event q _ _))
    apply he.mono
    unfold eventSearchValidityConstant
    have := eventValidityConstant_pos D
    have := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) D.nonneg)
    nlinarith [Real.sqrt_nonneg (J.length:ℝ)]
  | some e =>
    have heq (x : Word n) : eventSearchValid q J hhi (some e) x =
        decide (FirstEventIn (M2.extendWord x) J q e.event) := by
      apply Bool.decide_congr
      exact ⟨generalEventSearchSpec_some q J hhi x e,generalEventSearchSpec_of_first q J hhi x e⟩
    by_cases hJ : e.event.Within J
    · have hspan : eventHullWidth e.1 e.2.1 ≤ J.length := by
        dsimp [eventHullWidth,M2.Window.length,SignedEvent.Within,SourceHull.event] at *
        omega
      have hpref : (M2.Window.mk J.lo e.2.1.val).length ≤ J.length := by
        dsimp [M2.Window.length,SignedEvent.Within,SourceHull.event] at *
        omega
      have hv : HasDual (eventValid q e.1 e.2.1 e.2.2)
          (eventValidityConstant D*Real.sqrt (J.length:ℝ)) := (eventValid_hasDual D e.1 e.2.1 e.2.2).mono
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hspan)) (eventValidityConstant_pos D).le)
      have hz : HasDual (fun x : Word n => decide (physicalProduct q (M2.extendWord x) ⟨J.lo,e.2.1.val⟩ = DyckNF.zero))
          ((2*D.coefficient)*Real.sqrt (J.length:ℝ)) := (physicalZero_hasDual (n:=n) D ⟨J.lo,e.2.1.val⟩ (Nat.le_of_lt e.2.1.isLt)).mono
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hpref)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) D.nonneg))
      have h := HasDual.combine₂ (fun a b : Bool => a && !b) hv.nonneg hz.nonneg hv hz
      have h' := h.ofEq (g := eventSearchValid q J hhi (some e)) (fun x => by
        rw [heq]
        simp only [firstEventIn_general_iff,hJ,and_true,eventValid,
          Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq,SourceHull.event,Bool.and_eq_true,
          Bool.not_eq_true',decide_eq_false_iff_not,true_and])
      convert h' using 1
      unfold eventSearchValidityConstant
      ring
    · have hz (x : Word n) : eventSearchValid q J hhi (some e) x = false := by
        rw [heq]
        exact decide_eq_false (fun he => hJ he.2.1)
      exact (hasDual_const (fun x y => (hz x).trans (hz y).symm)).mono
        (mul_nonneg (eventSearchValidityConstant_pos D).le (Real.sqrt_nonneg _))

end MonoidProduct.FixedHeight.GeneralTerminal
