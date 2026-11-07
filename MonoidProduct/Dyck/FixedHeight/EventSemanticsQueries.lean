import MonoidProduct.Dyck.FixedHeight.EventSemantics
import MonoidProduct.Dyck.M2.RootUpperBound

set_option linter.style.header false
set_option linter.unusedSectionVars false

namespace MonoidProduct.FixedHeight
open QuantumQueryComplexity
attribute [local instance] Classical.propDecidable

/-- Existence of a level-two event in the complete original physical word. -/
noncomputable def eventTwoExists (n : ℕ) (x : Word n) : Bool :=
  decide (∃ e, IsEvent (M2.extendWord x) 2 e ∧ e.Within (M2.hostWindow n))

/-- Physical level-two existence is exactly the established lazy M₂ zero test. -/
theorem eventTwoExists_eq_lazyZero (n : ℕ) (x : Word n) :
    eventTwoExists n x = M2.lazyZero n x := by
  unfold eventTwoExists M2.lazyZero
  apply Bool.decide_congr
  rw [← physicalProduct_two_zero_iff_event, physicalProduct_two, M2.windowProduct_host]

/-- Unconditional exact existence dual with cost `C √n` in physical input queries. -/
theorem eventTwoExists_hasDual (n : ℕ) :
    HasDual (eventTwoExists n) (M2.lazySqrtConstant * Real.sqrt (n : ℝ)) :=
  (M2.hasDual_lazyZero_sqrt n).ofEq (fun x => (eventTwoExists_eq_lazyZero n x).symm)

/-- Public offset inclusion of a literal contiguous window into the source word. -/
def physicalWindowEmb {n : ℕ} (J : M2.Window) (hJ : J.hi ≤ n) :
    Fin J.length → Fin n := fun q =>
  ⟨J.lo + q.val, by have := q.isLt; dsimp [M2.Window.length] at this; omega⟩

/-- Literal physical offsets are injective, so a subword dual incurs no query overhead. -/
theorem physicalWindowEmb_injective {n : ℕ} (J : M2.Window) (hJ : J.hi ≤ n) :
    Function.Injective (physicalWindowEmb J hJ) := by
  intro a b hab
  apply Fin.ext
  have := congrArg Fin.val hab
  dsimp [physicalWindowEmb] at this
  omega

/-- A finite physical window product is the lower product of its literal subword. -/
theorem physicalProduct_two_window {n : ℕ} (x : Word n) (J : M2.Window)
    (hJ : J.hi ≤ n) : physicalProduct 2 (M2.extendWord x) J =
      M2.lazyProduct J.length (fun q => x (physicalWindowEmb J hJ q)) := by
  rw [physicalProduct_two, M2.windowProduct_eq_lazyProduct]
  congr 1
  funext q
  exact M2.extendWord_fin x (physicalWindowEmb J hJ q)

/-- Full lower M₂ product on a public physical window has an unconditional
`144 C √width` dual on the original input oracle, without compressed indices. -/
theorem physicalProduct_two_hasDual {n : ℕ} (J : M2.Window) (hJ : J.hi ≤ n) :
    HasDual (fun x : Word n => physicalProduct 2 (M2.extendWord x) J)
      ((144 * M2.lazySqrtConstant) * Real.sqrt (J.length : ℝ)) := by
  have h := (M2.product_hasDual_sqrt J.length).alphaMap
    (show Function.Injective M2.lazyLetter by decide)
  have hp := h.pullback (physicalWindowEmb_injective J hJ)
  exact hp.ofEq (fun x => (physicalProduct_two_window x J hJ).symm)

/-- Lower zero testing on a public physical window has exact cost `C √width`;
the actual original-coordinate embedding is charged by dual pullback. -/
theorem physicalZero_two_hasDual {n : ℕ} (J : M2.Window) (hJ : J.hi ≤ n) :
    HasDual (fun x : Word n => decide (physicalProduct 2 (M2.extendWord x) J = DyckNF.zero))
      (M2.lazySqrtConstant * Real.sqrt (J.length : ℝ)) := by
  have h := (M2.hasDual_lazyZero_sqrt J.length).pullback (physicalWindowEmb_injective J hJ)
  exact h.ofEq (fun x => by
    simp only [pullbackFun, M2.lazyZero, physicalProduct_two_window x J hJ])

/-- Literal closed physical span; reversed endpoints have zero span. -/
def eventHullWidth {n : ℕ} (i j : Fin n) : ℕ := j.val + 1 - i.val

/-- Total signed level-two hull validity on arbitrary source inputs. -/
noncomputable def eventTwoValid {n : ℕ} (i j : Fin n) (b : Bool) (x : Word n) : Bool :=
  decide (IsEvent (M2.extendWord x) 2 ⟨i.val, j.val, b⟩)

/-- The five raw physical observations used by the validity test: two endpoint
signs and full, left-trimmed, and right-trimmed lower zero tests. -/
noncomputable def eventTwoFeatures {n : ℕ} (i j : Fin n) (b : Bool) :
    Fin 5 → Word n → Bool
  | 0, x => decide (x i = some b)
  | 1, x => decide (x j = some b)
  | 2, x => decide (physicalProduct 2 (M2.extendWord x) ⟨i.val, j.val + 1⟩ = DyckNF.zero)
  | 3, x => decide (physicalProduct 2 (M2.extendWord x) ⟨i.val + 1, j.val + 1⟩ = DyckNF.zero)
  | _, x => decide (physicalProduct 2 (M2.extendWord x) ⟨i.val, j.val⟩ = DyckNF.zero)

/-- Combining the actual physical observations decides signed event validity,
including all inputs where the proposed event does not exist. -/
theorem eventTwoValid_features {n : ℕ} (i j : Fin n) (hij : i ≤ j) (b : Bool)
    (x : Word n) : eventTwoValid i j b x =
      decide (eventTwoFeatures i j b 0 x = true ∧ eventTwoFeatures i j b 1 x = true ∧
        eventTwoFeatures i j b 2 x = true ∧ eventTwoFeatures i j b 3 x = false ∧
        eventTwoFeatures i j b 4 x = false) := by
  apply Bool.decide_congr
  simp only [isEvent_two_iff_minimalZeroHull, MinimalZeroHull, M2.extendWord_fin,
    eventTwoFeatures, decide_eq_true_eq, decide_eq_false_iff_not]
  exact and_iff_right hij

/-- An absolute coefficient for total signed-hull verification in physical queries. -/
noncomputable def eventTwoValidityConstant : ℝ := 10 * (2 + M2.lazySqrtConstant)

/-- The signed-hull coefficient is positive. -/
theorem eventTwoValidityConstant_pos : 0 < eventTwoValidityConstant := by
  unfold eventTwoValidityConstant
  have := M2.lazySqrtConstant_pos
  positivity

/-- Exact total signed-hull validity dual, with a square-root literal physical-span
cap and no event-membership premise or assumed compressed event oracle. -/
theorem eventTwoValid_hasDual {n : ℕ} (i j : Fin n) (b : Bool) :
    HasDual (eventTwoValid i j b)
      (eventTwoValidityConstant * Real.sqrt (eventHullWidth i j : ℝ)) := by
  by_cases hij : i ≤ j
  · have hw : 1 ≤ eventHullWidth i j := by dsimp [eventHullWidth]; omega
    have hs : 1 ≤ Real.sqrt (eventHullWidth i j : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast hw)
    let D := (2 + M2.lazySqrtConstant) * Real.sqrt (eventHullWidth i j : ℝ)
    have hD : 0 ≤ D := by dsimp [D]; have := M2.lazySqrtConstant_pos; positivity
    have htwo : (2 : ℝ) ≤ D := by
      dsimp [D]
      have := M2.lazySqrtConstant_pos
      nlinarith [Real.sqrt_nonneg (eventHullWidth i j : ℝ)]
    have hzero (J : M2.Window) (hn : J.hi ≤ n) (hlen : J.length ≤ eventHullWidth i j) :
        HasDual (fun x : Word n =>
          decide (physicalProduct 2 (M2.extendWord x) J = DyckNF.zero)) D := by
      apply (physicalZero_two_hasDual J hn).mono
      have hsq : Real.sqrt (J.length : ℝ) ≤ Real.sqrt (eventHullWidth i j : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hlen)
      dsimp [D]
      have := M2.lazySqrtConstant_pos
      nlinarith [Real.sqrt_nonneg (eventHullWidth i j : ℝ)]
    have hf : ∀ p : Fin 5, HasDual (eventTwoFeatures i j b p) D := by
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
    have he := h.ofEq (fun x => (eventTwoValid_features i j hij b x).symm)
    convert he using 1
    simp [eventTwoValidityConstant, D]
    ring
  · have hz (x : Word n) : eventTwoValid i j b x = false := by
      simp only [eventTwoValid, decide_eq_false_iff_not]
      intro he
      have := event_start_le_finish he
      exact hij this
    exact (hasDual_const (fun x y => (hz x).trans (hz y).symm)).mono
      (mul_nonneg eventTwoValidityConstant_pos.le (Real.sqrt_nonneg _))

private theorem queryCounts_of_physicalDual {n w : ℕ} {f : Word n → Bool}
    {C : ℝ} (hC : 0 ≤ C) (hw : 0 < w)
    (h : HasDual f (C * Real.sqrt (w : ℝ))) :
    ∃ q : ℕ, q ∈ QueryCounts (id : Word n → Word n) f (1 / 16) ∧
      (q : ℝ) ≤ (8192 * (1 + C)) * Real.sqrt (w : ℝ) := by
  obtain ⟨K, hK, P, hP⟩ := h.hasDualOn
  let _ := hK
  let _ := Classical.decEq K
  obtain ⟨q, hq, hcap⟩ := exists_algorithm_of_dualPairOn_uniform P hP
    (mul_nonneg hC (Real.sqrt_nonneg _))
  refine ⟨q, hq, ?_⟩
  have hs : 1 ≤ Real.sqrt (w : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast hw)
  norm_num [uniformExtractionConstant] at hcap
  nlinarith

/-- An attained native physical-query algorithm decides level-two existence
with error at most one sixteenth and a literal worst-case square-root cap. -/
theorem eventTwoExists_queryCounts (n : ℕ) :
    ∃ q : ℕ, q ∈ QueryCounts (id : Word n → Word n) (eventTwoExists n) (1 / 16) ∧
      (q : ℝ) ≤ (8192 * (1 + M2.lazySqrtConstant)) * Real.sqrt (n : ℝ) := by
  by_cases hn : n = 0
  · subst n
    refine ⟨0, mem_queryCounts (computesWithErrorOn_const id
      (eventTwoExists 0 (fun i : Fin 0 => Fin.elim0 i))
      (fun x => congrArg _ (Subsingleton.elim _ _)) (by norm_num)), ?_⟩
    simp
  · exact queryCounts_of_physicalDual M2.lazySqrtConstant_pos.le (Nat.pos_of_ne_zero hn)
      (eventTwoExists_hasDual n)

/-- An attained native algorithm checks any fixed signed hull on every input,
with error at most one sixteenth and a square-root physical-span query cap. -/
theorem eventTwoValid_queryCounts {n : ℕ} (i j : Fin n) (b : Bool) :
    ∃ q : ℕ, q ∈ QueryCounts (id : Word n → Word n) (eventTwoValid i j b) (1 / 16) ∧
      (q : ℝ) ≤ (8192 * (1 + eventTwoValidityConstant)) *
        Real.sqrt (eventHullWidth i j : ℝ) := by
  by_cases hij : i ≤ j
  · exact queryCounts_of_physicalDual eventTwoValidityConstant_pos.le
      (by dsimp [eventHullWidth]; omega) (eventTwoValid_hasDual i j b)
  · have hz (x : Word n) : eventTwoValid i j b x = false := by
      simp only [eventTwoValid, decide_eq_false_iff_not]
      intro he
      exact hij (event_start_le_finish he)
    refine ⟨0, mem_queryCounts (computesWithErrorOn_const id false hz (by norm_num)), ?_⟩
    have := eventTwoValidityConstant_pos
    norm_num only [Nat.cast_zero]
    positivity

/-- The literal parent span enclosing both proposed event hulls. -/
def eventPairWidth {n : ℕ} (i j k l : Fin n) : ℕ :=
  max j.val l.val + 1 - min i.val k.val

/-- Actual level-two consecutivity of two fixed signed physical hulls. -/
noncomputable def eventTwoPairValid {n : ℕ} (i j k l : Fin n) (a b : Bool)
    (x : Word n) : Bool :=
  decide (ConsecutiveEvent (M2.extendWord x) 2 ⟨i.val, j.val, a⟩ ⟨k.val, l.val, b⟩)

/-- Actual END validity relative to the entire finite physical host. -/
noncomputable def eventTwoEndValid {n : ℕ} (i j : Fin n) (b : Bool)
    (x : Word n) : Bool :=
  decide (IsLastEvent (M2.extendWord x) (M2.hostWindow n) 2 ⟨i.val, j.val, b⟩)

/-- Uniform coefficient for three physical observations in pair validity. -/
noncomputable def eventTwoPairConstant : ℝ :=
  6 * (eventTwoValidityConstant + M2.lazySqrtConstant)

/-- Uniform coefficient for hull validity and a full-host END exclusion test. -/
noncomputable def eventTwoEndConstant : ℝ :=
  2 * (eventTwoValidityConstant + M2.lazySqrtConstant)

private theorem validity_coefficients_pos :
    0 < eventTwoPairConstant ∧ 0 < eventTwoEndConstant := by
  have := eventTwoValidityConstant_pos
  have := M2.lazySqrtConstant_pos
  constructor
  · unfold eventTwoPairConstant; positivity
  · unfold eventTwoEndConstant; positivity

private theorem sqrt_cost_mono {c d : ℝ} {a b : ℕ}
    (hc : 0 ≤ c) (hcd : c ≤ d) (hab : a ≤ b) :
    c * Real.sqrt (a : ℝ) ≤ d * Real.sqrt (b : ℝ) := by
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hab)) hc).trans
    (mul_le_mul_of_nonneg_right hcd (Real.sqrt_nonneg _))

/-- Total pair-consecutivity dual on the original source word, bounded by the
square root of the enclosing literal physical span even when hulls overlap. -/
theorem eventTwoPairValid_hasDual {n : ℕ} (i j k l : Fin n) (a b : Bool) :
    HasDual (eventTwoPairValid i j k l a b)
      (eventTwoPairConstant * Real.sqrt (eventPairWidth i j k l : ℝ)) := by
  let D := (eventTwoValidityConstant + M2.lazySqrtConstant) *
    Real.sqrt (eventPairWidth i j k l : ℝ)
  let g : Fin 3 → Word n → Bool := fun p =>
    if p = 0 then eventTwoValid i j a else if p = 1 then eventTwoValid k l b else
      fun x => decide (physicalProduct 2 (M2.extendWord x) ⟨i.val + 1, l.val⟩ = DyckNF.zero)
  have hV := eventTwoValidityConstant_pos
  have hC := M2.lazySqrtConstant_pos
  have hg : ∀ p : Fin 3, HasDual (g p) D := by
    intro p
    fin_cases p
    · change HasDual (eventTwoValid i j a) D
      apply (eventTwoValid_hasDual i j a).mono
      exact sqrt_cost_mono hV.le (by linarith)
        (by dsimp [eventHullWidth, eventPairWidth]; omega)
    · change HasDual (eventTwoValid k l b) D
      apply (eventTwoValid_hasDual k l b).mono
      exact sqrt_cost_mono hV.le (by linarith)
        (by dsimp [eventHullWidth, eventPairWidth]; omega)
    · change HasDual (fun x : Word n => decide
        (physicalProduct 2 (M2.extendWord x) ⟨i.val + 1, l.val⟩ = DyckNF.zero)) D
      apply (physicalZero_two_hasDual ⟨i.val + 1, l.val⟩ (Nat.le_of_lt l.isLt)).mono
      exact sqrt_cost_mono hC.le (by linarith)
        (by dsimp [M2.Window.length, eventPairWidth]; omega)
  have h := HasDual.combine (fun z : Fin 3 → Bool =>
    decide (z 0 = true ∧ z 1 = true ∧ i.val < k.val ∧ z 2 = false))
    (fun _ => show 0 ≤ D by dsimp [D]; positivity) hg
  have he := h.ofEq (g := eventTwoPairValid i j k l a b) (fun x => by
    apply Bool.decide_congr
    simp [g, eventTwoValid, consecutiveEvent_two_iff_products,
      ← isEvent_two_iff_minimalZeroHull])
  convert he using 1
  simp [eventTwoPairConstant, D]
  ring

/-- Total END dual checks the complete physical suffix through the host end,
not an earlier capped-search boundary. Its span is `n - start`. -/
theorem eventTwoEndValid_hasDual {n : ℕ} (i j : Fin n) (b : Bool) :
    HasDual (eventTwoEndValid i j b)
      (eventTwoEndConstant * Real.sqrt ((n - i.val : ℕ) : ℝ)) := by
  have hV := eventTwoValidityConstant_pos
  have hC := M2.lazySqrtConstant_pos
  have hv := (eventTwoValid_hasDual i j b).mono
    (sqrt_cost_mono hV.le le_rfl (show eventHullWidth i j ≤ n - i.val by
      dsimp [eventHullWidth]; have := j.isLt; omega))
  have hz := (physicalZero_two_hasDual (n := n) ⟨i.val + 1, n⟩ le_rfl).mono
    (sqrt_cost_mono hC.le le_rfl (show (M2.Window.mk (i.val + 1) n).length ≤ n - i.val by
      dsimp [M2.Window.length]; omega))
  have h := HasDual.combine₂ (fun u v : Bool => decide (u = true ∧ v = false))
    (by positivity) (by positivity) hv hz
  have he := h.ofEq (g := eventTwoEndValid i j b) (fun x => by
    apply Bool.decide_congr
    simp only [eventTwoValid, isLastEvent_two_iff_products,
      ← isEvent_two_iff_minimalZeroHull, decide_eq_true_eq, decide_eq_false_iff_not]
    simp [SignedEvent.Within, M2.hostWindow, j.isLt])
  convert he using 1
  unfold eventTwoEndConstant
  ring

/-- Native all-input pair-consecutivity algorithm, error at most one sixteenth,
with a worst-case square-root enclosing-physical-span query cap. -/
theorem eventTwoPairValid_queryCounts {n : ℕ} (i j k l : Fin n) (a b : Bool) :
    ∃ q : ℕ, q ∈ QueryCounts (id : Word n → Word n)
      (eventTwoPairValid i j k l a b) (1 / 16) ∧
      (q : ℝ) ≤ (8192 * (1 + eventTwoPairConstant)) *
        Real.sqrt (eventPairWidth i j k l : ℝ) := by
  by_cases hw : 0 < eventPairWidth i j k l
  · exact queryCounts_of_physicalDual validity_coefficients_pos.1.le hw
      (eventTwoPairValid_hasDual i j k l a b)
  · have hz (x : Word n) : eventTwoPairValid i j k l a b x = false := by
      simp only [eventTwoPairValid, decide_eq_false_iff_not]
      intro h
      have hle := event_start_le_finish h.1
      dsimp at hle
      dsimp [eventPairWidth] at hw
      omega
    refine ⟨0, mem_queryCounts (computesWithErrorOn_const id false hz (by norm_num)), ?_⟩
    norm_num only [Nat.cast_zero]
    have := validity_coefficients_pos.1
    positivity

/-- Native all-input END algorithm, error at most one sixteenth, with the
literal worst-case square-root suffix-span query cap. -/
theorem eventTwoEndValid_queryCounts {n : ℕ} (i j : Fin n) (b : Bool) :
    ∃ q : ℕ, q ∈ QueryCounts (id : Word n → Word n)
      (eventTwoEndValid i j b) (1 / 16) ∧
      (q : ℝ) ≤ (8192 * (1 + eventTwoEndConstant)) *
        Real.sqrt ((n - i.val : ℕ) : ℝ) :=
  queryCounts_of_physicalDual validity_coefficients_pos.2.le (by have := i.isLt; omega)
    (eventTwoEndValid_hasDual i j b)

end MonoidProduct.FixedHeight
