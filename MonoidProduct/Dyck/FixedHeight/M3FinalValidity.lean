import MonoidProduct.Dyck.FixedHeight.M3BoundedTerminalPreparation
import MonoidProduct.Dyck.FixedHeight.EventSemanticsBoundary

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact physical validity for final M₃ measured outputs

Only actual signed level-two event hulls are accepted as nonterminal labels.
The terminal verifier checks both the fixed count cap and the complete reported
M₃ product. Both are total predicates on all physical inputs and labels.
-/
namespace MonoidProduct.FixedHeight
open QuantumQueryComplexity
attribute [local instance] Classical.propDecidable

/-- Map finite signed event endpoints to their exact forced singleton states. -/
def m3FinalHullLabel {n : ℕ} (e : SourceHull n) : M3.HullLabel n :=
  (e.1,e.2.1,hullInputThree e.2.2,hullOutputThree e.2.2)

/-- Only a measured signed hull is mapped to a nonterminal output; NONE remains failure. -/
def m3FinalHullOutput {n : ℕ} (e : Option (SourceHull n)) : M3.HullOutput n :=
  e.map (fun e => Sum.inl (m3FinalHullLabel e))

/-- Only a measured non-overflow capped product is mapped to a terminal output. -/
def m3FinalTerminalOutput {n : ℕ} (p : Option (DyckNF 3)) : M3.HullOutput n :=
  p.map Sum.inr

/-- Exact total signed-hull verification, rejecting every other state-pair encoding. -/
noncomputable def m3FinalHullValidity {n : ℕ} (p : M3.HullLabel n) (x : Word n) : Bool :=
  if p.2.2.1 = hullInputThree false ∧ p.2.2.2 = hullOutputThree false then
    eventTwoValid p.1 p.2.1 false x
  else if p.2.2.1 = hullInputThree true ∧ p.2.2.2 = hullOutputThree true then
    eventTwoValid p.1 p.2.1 true x
  else false

/-- Every signed finite source label uses precisely its original exact event test. -/
theorem m3FinalHullValidity_label {n : ℕ} (e : SourceHull n) (x : Word n) :
    m3FinalHullValidity (m3FinalHullLabel e) x = eventTwoValid e.1 e.2.1 e.2.2 x := by
  rcases e with ⟨i,j,b⟩
  cases b <;> norm_num [m3FinalHullValidity,m3FinalHullLabel,hullInputThree,hullOutputThree]

/-- The final validity flag retains actual signed-event checks and the exact bounded terminal. -/
noncomputable def m3FinalValidity {n : ℕ} (M : ℕ) : M3.HullOutput n → Word n → Bool
  | none, _ => false
  | some (.inl p), x => m3FinalHullValidity p x
  | some (.inr p), x => boundedTerminalValidity M (M2.hostWindow n) p x

/-- Span-dependent hull charges and a full-window fixed-cap terminal charge. -/
noncomputable def m3FinalValidityCost {n : ℕ} (M : ℕ) : M3.HullOutput n → ℝ
  | none => 0
  | some (.inl p) => eventTwoValidityConstant*Real.sqrt (eventHullWidth p.1 p.2.1:ℝ)
  | some (.inr _) => 2*boundedTerminalConstant M*Real.sqrt (n:ℝ)

/-- All exact-validity charges are nonnegative. -/
theorem m3FinalValidityCost_nonneg {n : ℕ} (M : ℕ) (o : M3.HullOutput n) :
    0 ≤ m3FinalValidityCost M o := by
  rcases o with _ | (p | p)
  · exact le_rfl
  · exact mul_nonneg eventTwoValidityConstant_pos.le (Real.sqrt_nonneg _)
  · exact mul_nonneg (mul_nonneg (by norm_num) (boundedTerminalConstant_nonneg M)) (Real.sqrt_nonneg _)

/-- Exact signed-hull verification has root physical-span cost on every input. -/
theorem m3FinalHullValidity_hasDual {n : ℕ} (p : M3.HullLabel n) :
    HasDual (m3FinalHullValidity p)
      (eventTwoValidityConstant*Real.sqrt (eventHullWidth p.1 p.2.1:ℝ)) := by
  unfold m3FinalHullValidity
  split_ifs
  · exact eventTwoValid_hasDual _ _ _
  · exact eventTwoValid_hasDual _ _ _
  · exact (hasDual_const (fun _ _ => rfl)).mono
      (mul_nonneg eventTwoValidityConstant_pos.le (Real.sqrt_nonneg _))

/-- Every final measured output has an unconditional exact physical validity dual. -/
theorem m3FinalValidity_hasDual {n : ℕ} (M : ℕ) (o : M3.HullOutput n) :
    HasDual (m3FinalValidity M o) (m3FinalValidityCost M o) := by
  rcases o with _ | (p | p)
  · exact hasDual_const (fun _ _ => rfl)
  · exact m3FinalHullValidity_hasDual p
  · have h := boundedTerminalValidity_hasDual (n:=n) M (M2.hostWindow n) le_rfl p
    convert h.ofEq (g:=m3FinalValidity M (some (.inr p))) (fun _ => rfl) using 1
    simp [m3FinalValidityCost,M2.hostWindow,M2.Window.length]

/-- A true measured signed event satisfies every concrete M₃ recursive hull condition. -/
theorem m3FinalHullLabel_outputValid {n : ℕ} (M : ℕ) (e : SourceHull n) (x : Word n)
    (he : IsEvent (M2.extendWord x) 2 e.event) :
    M3.hullOutputValid (finiteEventCount 2) M x (some (.inl (m3FinalHullLabel e))) :=
  eventHullLabel_outputValid M x e.event he e.2.1.isLt

/-- Every accepted final label is supported by the existing concrete boundary recursion. -/
theorem m3FinalValidity_sound {n : ℕ} (M : ℕ) (o : M3.HullOutput n) (x : Word n)
    (ho : m3FinalValidity M o x = true) :
    M3.hullOutputValid (finiteEventCount 2) M x o := by
  rcases o with _ | (p | p)
  · cases ho
  · change m3FinalHullValidity p x = true at ho
    unfold m3FinalHullValidity at ho
    split_ifs at ho with hfalse htrue
    · have he := of_decide_eq_true ho
      have h := m3FinalHullLabel_outputValid M (p.1,p.2.1,false) x he
      simpa only [m3FinalHullLabel,← hfalse.1,← hfalse.2] using h
    · have he := of_decide_eq_true ho
      have h := m3FinalHullLabel_outputValid M (p.1,p.2.1,true) x he
      simpa only [m3FinalHullLabel,← htrue.1,← htrue.2] using h
  · have h := of_decide_eq_true ho
    change levelTwoCount (M2.extendWord x) (M2.hostWindow n) < M ∧
      physicalProduct 3 (M2.extendWord x) (M2.hostWindow n) = p at h
    exact ⟨h.1,(M3.windowProduct_host x).symm.trans h.2⟩

/-- A family of actual finite PSD validity factors for all final measured labels. -/
theorem exists_m3FinalValidityGrams (n M : ℕ) :
    ∃ V : M3.HullOutput n → Matrix (GramIdxOn (Word n) (Fin n)) (GramIdxOn (Word n) (Fin n)) ℝ,
      (∀ o, (V o).PosSemidef) ∧
      (∀ o x y, gramROn id (V o) x y = if m3FinalValidity M o x = m3FinalValidity M o y then 0 else 1) ∧
      ∀ o side x, gramCostOn (V o) side x ≤ m3FinalValidityCost M o := by
  classical
  choose V hV hR hC using fun o : M3.HullOutput n =>
    MonoidProduct.Stock.PreparationOutput.exists_validityGram (m3FinalValidity M o)
      (m3FinalValidity_hasDual M o)
  exact ⟨V,hV,hR,hC⟩

end MonoidProduct.FixedHeight
