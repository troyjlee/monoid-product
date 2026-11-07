import MonoidProduct.Dyck.FixedHeight.EventOneSuccessorCorrect
import MonoidProduct.Dyck.FixedHeight.EventSemanticsQueries
import MonoidProduct.Dyck.M2.ResetOutputValidity

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Total physical validity tests for nonempty level-one lift labels

The lower-height product is obtained from the already unconditional M₂ product.
No E₂ or M₃ oracle occurs in these all-input verification tests.
-/
namespace MonoidProduct.FixedHeight
open QuantumQueryComplexity MonoidProduct.M2 CarrierBase MonoidProduct.Infix
attribute [local instance] Classical.propDecidable

/-- An interval contains a full source reset exactly when its height-one product is zero. -/
theorem physicalProduct_one_zero_iff_event (x : ℕ → LazyLetter) (J : Window) :
    physicalProduct 1 x J = DyckNF.zero ↔ ∃ e, IsEvent x 1 e ∧ e.Within J := by
  rw [physicalProduct_activeEvents,
    show (1 : ℕ) = (⟨0, by omega⟩ : Fin 2).val + 1 from rfl,
    signProduct_zero_iff_junctions, signProduct_zero_height]
  have hs : (physicalEvents x J 1).map SignedEvent.sign =
      junctions ((activeEvents x J).map SignedEvent.sign) := by
    simp only [physicalEvents,eventDerivative_map_sign]
  rw [← hs]
  have hl : (physicalEvents x J 1).map SignedEvent.sign ≠ [] ↔
      ∃ e, e ∈ physicalEvents x J 1 := by cases physicalEvents x J 1 <;> simp
  rw [hl]
  simp only [mem_physicalEvents]

/-- The lower counter is the literal peel of the known M₂ product. -/
theorem peel_physicalProduct_two (x : ℕ → LazyLetter) (J : Window) :
    peel (physicalProduct 2 x J) = physicalProduct 1 x J := by
  have hl : ∀ a : LazyLetter, peel (lazyLetter 2 a) = lazyLetter 1 a := by decide
  change peelHom 1 _ = _
  rw [physicalProduct,map_list_prod,List.map_map]
  simp only [Function.comp_def,peelHom,MonoidHom.coe_mk,OneHom.coe_mk,hl,physicalProduct]

/-- Exact source-event presence in a physical interval, on all physical inputs. -/
noncomputable def eventOneWindowExists {n : ℕ} (J : Window) (x : M2Word n) : Bool :=
  decide (∃ e, IsEvent (extendWord x) 1 e ∧ e.Within J)

/-- A fixed absolute root cost for the unconditional lower product test. -/
noncomputable def eventOneWindowConstant : ℝ := 288 * M2.lazySqrtConstant

/-- The lower-product verification coefficient is positive. -/
theorem eventOneWindowConstant_pos : 0 < eventOneWindowConstant := by
  unfold eventOneWindowConstant
  exact mul_pos (by norm_num) M2.lazySqrtConstant_pos

/-- Full physical-window absence/presence uses no higher-level event oracle. -/
theorem eventOneWindowExists_hasDual {n : ℕ} (J : Window) (hhi : J.hi ≤ n) :
    HasDual (eventOneWindowExists (n := n) J)
      (eventOneWindowConstant * Real.sqrt (J.length : ℝ)) := by
  have h := HasDual.postcomp
    (mul_nonneg (mul_nonneg (by norm_num) M2.lazySqrtConstant_pos.le) (Real.sqrt_nonneg _))
    (physicalProduct_two_hasDual J hhi)
    (fun z => decide (peel z = DyckNF.zero))
  have he := h.ofEq (g := eventOneWindowExists J) (fun x => by
    simp only [eventOneWindowExists,peel_physicalProduct_two,physicalProduct_one_zero_iff_event])
  convert he using 1
  unfold eventOneWindowConstant
  ring

/-- A signed source hull is exactly the original M₂ reset label predicate. -/
theorem sourceHull_one_iff_resetLabelValid {n : ℕ} (e : SourceHull n) (x : M2Word n) :
    IsEvent (extendWord x) 1 e.event ↔ resetLabelValid x e := by
  simp only [isEvent_one_iff,SourceHull.event,resetLabelValid,extendWord_fin]

/-- Total signed source-hull validity, including reversed endpoints. -/
theorem sourceHull_one_hasDual {n : ℕ} (e : SourceHull n) :
    HasDual (fun x : M2Word n => decide (IsEvent (extendWord x) 1 e.event))
      (16 * Real.sqrt (eventHullWidth e.1 e.2.1 : ℝ)) := by
  by_cases ho : e.1.val ≤ e.2.1.val
  · have hw : pairWidth e.1 e.2.1 = eventHullWidth e.1 e.2.1 := by
      dsimp [pairWidth,eventHullWidth]; omega
    simpa only [hw,sourceHull_one_iff_resetLabelValid] using hasDual_resetLabelValid e
  · have hz (x : M2Word n) : ¬ IsEvent (extendWord x) 1 e.event := by
      intro h
      exact ho (event_start_le_finish h)
    exact (hasDual_const (fun x y => by simp only [hz,decide_false])).mono (by positivity)

/-- Ordered event starts are consecutive exactly when the middle physical window
contains no complete source event. This includes overlapping closed hulls. -/
theorem consecutiveEvent_iff_no_middle {x : ℕ → LazyLetter} {q : ℕ}
    {e f : SignedEvent} (he : IsEvent x q e) (hf : IsEvent x q f) (hef : e.start < f.start) :
    ConsecutiveEvent x q e f ↔ ¬ ∃ g, IsEvent x q g ∧ g.Within ⟨e.start+1,f.finish⟩ := by
  constructor
  · intro h ⟨g,hg,hgJ⟩
    have hgf : g.start < f.start := by
      by_contra hn
      have := event_finish_mono hf hg (by omega)
      exact (not_lt_of_ge this) hgJ.2
    exact h.2.2.2 g hg (by have := hgJ.1; dsimp at this; omega) hgf
  · intro h
    refine ⟨he,hf,hef,?_⟩
    intro g hg heg hgf
    exact h ⟨g,hg,by
      constructor
      · dsimp; omega
      · exact event_finish_strictMono hg hf hgf⟩

/-- Lastness checks the actual complete host suffix after the source start. -/
theorem isLastEvent_iff_no_tail {x : ℕ → LazyLetter} {J : Window} {q : ℕ}
    {e : SignedEvent} (he : IsEvent x q e) (heJ : e.Within J) :
    IsLastEvent x J q e ↔ ¬ ∃ f, IsEvent x q f ∧ f.Within ⟨e.start+1,J.hi⟩ := by
  constructor
  · intro h ⟨f,hf,hfJ⟩
    have hs : e.start < f.start := by have := hfJ.1; dsimp at this; omega
    exact h.2.2 f hf ⟨heJ.1.trans hs.le,hfJ.2⟩ hs
  · intro h
    refine ⟨he,heJ,?_⟩
    intro f hf hfJ hef
    exact h ⟨f,hf,by
      constructor
      · dsimp; omega
      · exact hfJ.2⟩

/-- Fixed public coefficient for all nonempty source-lift label validity. -/
noncomputable def liftOneValidityConstant : ℝ := 6 * (16 + eventOneWindowConstant)

/-- The shared nonempty validity coefficient is strictly positive. -/
theorem liftOneValidityConstant_pos : 0 < liftOneValidityConstant := by
  unfold liftOneValidityConstant
  have := eventOneWindowConstant_pos
  positivity

private theorem root_mono {c d : ℝ} {a b : ℕ} (hc : 0 ≤ c) (hcd : c ≤ d) (hab : a ≤ b) :
    c * Real.sqrt (a : ℝ) ≤ d * Real.sqrt (b : ℝ) :=
  (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hab)) hc).trans
    (mul_le_mul_of_nonneg_right hcd (Real.sqrt_nonneg _))

/-- Total physical consecutivity dual for two signed level-one source hulls. -/
theorem sourcePair_one_hasDual {n : ℕ} (e f : SourceHull n) :
    HasDual (fun x : M2Word n => decide (ConsecutiveEvent (extendWord x) 1 e.event f.event))
      (liftOneValidityConstant * Real.sqrt (eventPairWidth e.1 e.2.1 f.1 f.2.1 : ℝ)) := by
  let D := (16 + eventOneWindowConstant) *
    Real.sqrt (eventPairWidth e.1 e.2.1 f.1 f.2.1 : ℝ)
  let g : Fin 3 → M2Word n → Bool := fun p =>
    if p = 0 then fun x => decide (IsEvent (extendWord x) 1 e.event)
    else if p = 1 then fun x => decide (IsEvent (extendWord x) 1 f.event)
    else eventOneWindowExists ⟨e.event.start+1,f.event.finish⟩
  have hC := eventOneWindowConstant_pos
  have hg : ∀ p : Fin 3, HasDual (g p) D := by
    intro p
    fin_cases p
    · change HasDual (fun x : M2Word n => decide (IsEvent (extendWord x) 1 e.event)) D
      apply (sourceHull_one_hasDual e).mono
      exact root_mono (by norm_num) (by linarith)
        (by dsimp [eventHullWidth,eventPairWidth]; omega)
    · change HasDual (fun x : M2Word n => decide (IsEvent (extendWord x) 1 f.event)) D
      apply (sourceHull_one_hasDual f).mono
      exact root_mono (by norm_num) (by linarith)
        (by dsimp [eventHullWidth,eventPairWidth]; omega)
    · change HasDual (eventOneWindowExists ⟨e.event.start+1,f.event.finish⟩) D
      apply (eventOneWindowExists_hasDual _ (Nat.le_of_lt f.2.1.isLt)).mono
      exact root_mono hC.le (by linarith)
        (by dsimp [Window.length,eventPairWidth,SourceHull.event]; omega)
  have h := HasDual.combine (fun z : Fin 3 → Bool =>
    decide (z 0 = true ∧ z 1 = true ∧ e.event.start < f.event.start ∧ z 2 = false))
    (fun _ => show 0 ≤ D by dsimp [D]; positivity) hg
  have he := h.ofEq (g := fun x : M2Word n =>
      decide (ConsecutiveEvent (extendWord x) 1 e.event f.event)) (fun x => by
    apply Bool.decide_congr
    simp only [g,ite_true,decide_eq_true_eq]
    norm_num only [Fin.reduceEq,ite_false,ite_true]
    simp only [eventOneWindowExists,decide_eq_true_eq,decide_eq_false_iff_not]
    constructor
    · rintro ⟨he,hf,hef,hn⟩
      exact (consecutiveEvent_iff_no_middle he hf hef).mpr hn
    · intro h
      exact ⟨h.1,h.2.1,h.2.2.1,(consecutiveEvent_iff_no_middle h.1 h.2.1 h.2.2.1).mp h⟩)
  convert he using 1
  simp [liftOneValidityConstant,D]
  ring

/-- Total last-source dual checks the actual suffix through the host upper endpoint. -/
theorem sourceEnd_one_hasDual {n : ℕ} (J : Window) (hhi : J.hi ≤ n) (e : SourceHull n) :
    HasDual (fun x : M2Word n => decide (IsLastEvent (extendWord x) J 1 e.event))
      (liftOneValidityConstant * Real.sqrt ((J.hi-e.event.start : ℕ) : ℝ)) := by
  have hC := eventOneWindowConstant_pos
  by_cases heJ : e.event.Within J
  · have hv := (sourceHull_one_hasDual e).mono
      (root_mono (by norm_num) le_rfl (show eventHullWidth e.1 e.2.1 ≤ J.hi-e.event.start by
        have := heJ.2; dsimp [eventHullWidth,SourceHull.event] at *; omega))
    have hz := (eventOneWindowExists_hasDual (n := n) ⟨e.event.start+1,J.hi⟩ hhi).mono
      (root_mono hC.le le_rfl (show (Window.mk (e.event.start+1) J.hi).length ≤
        J.hi-e.event.start by dsimp [Window.length]; omega))
    have h := HasDual.combine₂ (fun u v : Bool => decide (u = true ∧ v = false))
      (by positivity) (by positivity) hv hz
    have he := h.ofEq (g := fun x : M2Word n =>
        decide (IsLastEvent (extendWord x) J 1 e.event)) (fun x => by
      apply Bool.decide_congr
      simp only [eventOneWindowExists,decide_eq_true_eq,decide_eq_false_iff_not]
      constructor
      · rintro ⟨he,hn⟩
        exact (isLastEvent_iff_no_tail he heJ).mpr hn
      · intro h
        exact ⟨h.1,(isLastEvent_iff_no_tail h.1 heJ).mp h⟩)
    apply he.mono
    have hs := Real.sqrt_nonneg ((J.hi-e.event.start : ℕ) : ℝ)
    unfold liftOneValidityConstant
    nlinarith
  · have hz (x : M2Word n) : ¬ IsLastEvent (extendWord x) J 1 e.event := fun h => heJ h.2.1
    exact (hasDual_const (fun x y => by simp only [hz,decide_false])).mono
      (mul_nonneg liftOneValidityConstant_pos.le (Real.sqrt_nonneg _))

/-- All nonempty final labels have total exact validity factors with their literal
physical span. EMPTY is deliberately left to its asymmetric E₁ factor. -/
theorem liftOneNonemptyValid_hasDual {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (p : EligibleLiftOutput n) (hne : p ≠ .empty) :
    HasDual (fun x : M2Word n => decide (p.Valid 1 J S x))
      (liftOneValidityConstant * Real.sqrt (eventOneOutputSpan J p : ℝ)) := by
  have hn (w : ℕ) : 0 ≤ liftOneValidityConstant * Real.sqrt (w : ℝ) :=
    mul_nonneg liftOneValidityConstant_pos.le (Real.sqrt_nonneg _)
  cases p with
  | fail => exact (hasDual_const (fun _ _ => rfl)).mono (hn _)
  | empty => exact (hne rfl).elim
  | pair e f =>
      by_cases hg : e.event.start ∈ S.starts ∧ e.event.Within J ∧ f.event.Within J ∧
          e.event.sign = f.event.sign
      · exact (sourcePair_one_hasDual e f).ofEq (fun x => by
          apply Bool.decide_congr
          constructor
          · intro h
            exact ⟨⟨hg.1,hg.2.1,hg.2.2.1,h⟩,hg.2.2.2⟩
          · intro h
            exact h.1.2.2.2)
      · have hz (x : M2Word n) : ¬ (EligibleLiftOutput.pair e f).Valid 1 J S x :=
          fun h => hg ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.2⟩
        exact (hasDual_const (fun x y => by simp only [hz,decide_false])).mono (hn _)
  | split e f =>
      by_cases hg : e.event.start ∈ S.starts ∧ e.event.Within J ∧ f.event.Within J ∧
          e.event.sign ≠ f.event.sign
      · exact (sourcePair_one_hasDual e f).ofEq (fun x => by
          apply Bool.decide_congr
          constructor
          · intro h
            exact ⟨⟨hg.1,hg.2.1,hg.2.2.1,h⟩,hg.2.2.2⟩
          · intro h
            exact h.1.2.2.2)
      · have hz (x : M2Word n) : ¬ (EligibleLiftOutput.split e f).Valid 1 J S x :=
          fun h => hg ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.2⟩
        exact (hasDual_const (fun x y => by simp only [hz,decide_false])).mono (hn _)
  | endEvent e =>
      by_cases hg : e.event.start ∈ S.starts
      · exact (sourceEnd_one_hasDual J hhi e).ofEq (fun x => by
          simp only [EligibleLiftOutput.Valid,hg,true_and])
      · have hz (x : M2Word n) : ¬ (EligibleLiftOutput.endEvent e).Valid 1 J S x :=
          fun h => hg h.1
        exact (hasDual_const (fun x y => by simp only [hz,decide_false])).mono (hn _)

/-- Actual PSD physical-query Gram factors for every nonempty final label. -/
theorem exists_liftOneNonemptyValidityGram {n : ℕ} (J : Window) (S : PublicMask)
    (hhi : J.hi ≤ n) (p : EligibleLiftOutput n) (hne : p ≠ .empty) :
    ∃ G : Matrix (GramIdxOn (M2Word n) (Fin n)) (GramIdxOn (M2Word n) (Fin n)) ℝ,
      G.PosSemidef ∧
      (∀ x y, gramROn id G x y =
        if decide (p.Valid 1 J S x) = decide (p.Valid 1 J S y) then 0 else 1) ∧
      ∀ b x, gramCostOn G b x ≤
        liftOneValidityConstant * Real.sqrt (eventOneOutputSpan J p : ℝ) :=
  MonoidProduct.Stock.PreparationOutput.exists_validityGram _
    (liftOneNonemptyValid_hasDual J S hhi p hne)

end MonoidProduct.FixedHeight
