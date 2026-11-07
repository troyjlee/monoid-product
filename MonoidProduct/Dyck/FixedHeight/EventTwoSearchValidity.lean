import MonoidProduct.Dyck.FixedHeight.EventTwoSearchSpec

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Total exact verification of the canonical first level-two event output -/
namespace MonoidProduct.FixedHeight
open QuantumQueryComplexity
attribute [local instance] Classical.propDecidable

/-- Exact canonical-first validity requires a true hull and no event ending
strictly before its right endpoint; all tests are physical lower-M₂ tests. -/
theorem firstEventIn_two_iff {x : ℕ → M2.LazyLetter} {J : M2.Window} {e : SignedEvent} :
    FirstEventIn x J 2 e ↔ IsEvent x 2 e ∧ e.Within J ∧
      physicalProduct 2 x ⟨J.lo,e.finish⟩ ≠ DyckNF.zero := by
  constructor
  · intro he
    refine ⟨he.1,he.2.1,fun hz => ?_⟩
    have := (he.two_prefix_threshold e.finish).mp hz
    omega
  · rintro ⟨he,heJ,hn⟩
    refine ⟨he,heJ,fun f hf hfJ => ?_⟩
    by_contra h
    have hlt : f.start < e.start := by omega
    have hfin := event_finish_strictMono hf he hlt
    exact hn ((physicalProduct_two_zero_iff_event _ _).mpr ⟨f,hf,hfJ.1,hfin⟩)

/-- Total equality verification for the canonical finite finder output. -/
noncomputable def eventTwoSearchValid {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n)
    (o : Option (SourceHull n)) (x : Word n) : Bool := decide (eventTwoSearchSpec J hhi x = o)

/-- Root-width coefficient for total finder-output verification. -/
noncomputable def eventTwoSearchValidityConstant : ℝ :=
  2*(eventTwoValidityConstant+M2.lazySqrtConstant)

/-- The total verification coefficient is positive. -/
theorem eventTwoSearchValidityConstant_pos : 0 < eventTwoSearchValidityConstant := by
  unfold eventTwoSearchValidityConstant
  positivity [eventTwoValidityConstant_pos,M2.lazySqrtConstant_pos]

/-- Every candidate output, including malformed hulls and NONE, has an exact
physical-root-cost Boolean dual without any higher-height product oracle. -/
theorem eventTwoSearchValid_hasDual {n : ℕ} (J : M2.Window) (hhi : J.hi ≤ n)
    (o : Option (SourceHull n)) : HasDual (eventTwoSearchValid J hhi o)
      (eventTwoSearchValidityConstant*Real.sqrt (J.length:ℝ)) := by
  classical
  cases o with
  | none =>
    have h := physicalZero_two_hasDual J hhi
    have hp := h.postcomp h.nonneg Bool.not
    have he := hp.ofEq (g := eventTwoSearchValid J hhi none) (fun x => by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true',decide_eq_false_iff_not,eventTwoSearchValid,
        decide_eq_true_eq,eventTwoSearchSpec_none]
      exact not_congr (physicalProduct_two_zero_iff_event _ _))
    apply he.mono
    unfold eventTwoSearchValidityConstant
    have := eventTwoValidityConstant_pos
    have := M2.lazySqrtConstant_pos
    nlinarith [Real.sqrt_nonneg (J.length:ℝ)]
  | some e =>
    have heq (x : Word n) : eventTwoSearchValid J hhi (some e) x =
        decide (FirstEventIn (M2.extendWord x) J 2 e.event) := by
      apply Bool.decide_congr
      exact ⟨eventTwoSearchSpec_some J hhi x e,eventTwoSearchSpec_of_first J hhi x e⟩
    by_cases hJ : e.event.Within J
    · have hspan : eventHullWidth e.1 e.2.1 ≤ J.length := by
        dsimp [eventHullWidth,M2.Window.length,SignedEvent.Within,SourceHull.event] at *
        omega
      have hpref : (M2.Window.mk J.lo e.2.1.val).length ≤ J.length := by
        dsimp [M2.Window.length,SignedEvent.Within,SourceHull.event] at *
        omega
      have hv : HasDual (eventTwoValid e.1 e.2.1 e.2.2)
          (eventTwoValidityConstant*Real.sqrt (J.length:ℝ)) := (eventTwoValid_hasDual e.1 e.2.1 e.2.2).mono
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hspan)) eventTwoValidityConstant_pos.le)
      have hz : HasDual (fun x : Word n => decide (physicalProduct 2 (M2.extendWord x) ⟨J.lo,e.2.1.val⟩ = DyckNF.zero))
          (M2.lazySqrtConstant*Real.sqrt (J.length:ℝ)) := (physicalZero_two_hasDual (n:=n) ⟨J.lo,e.2.1.val⟩ (Nat.le_of_lt e.2.1.isLt)).mono
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hpref)) M2.lazySqrtConstant_pos.le)
      have h := HasDual.combine₂ (fun a b : Bool => a && !b) hv.nonneg hz.nonneg hv hz
      have h' := h.ofEq (g := eventTwoSearchValid J hhi (some e)) (fun x => by
        rw [heq]
        simp only [firstEventIn_two_iff,hJ,and_true,eventTwoValid,
          Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq,SourceHull.event,Bool.and_eq_true,
          Bool.not_eq_true',decide_eq_false_iff_not,true_and])
      convert h' using 1
      unfold eventTwoSearchValidityConstant
      ring
    · have hz (x : Word n) : eventTwoSearchValid J hhi (some e) x = false := by
        rw [heq]
        exact decide_eq_false (fun he => hJ he.2.1)
      exact (hasDual_const (fun x y => (hz x).trans (hz y).symm)).mono
        (mul_nonneg eventTwoSearchValidityConstant_pos.le (Real.sqrt_nonneg _))

end MonoidProduct.FixedHeight
