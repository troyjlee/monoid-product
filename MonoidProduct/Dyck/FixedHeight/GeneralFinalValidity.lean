import MonoidProduct.Dyck.FixedHeight.GeneralTerminalPreparation
import MonoidProduct.Dyck.FixedHeight.GeneralFinalValidityBoundary

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact physical validity for final M_(q+1) measured outputs

Only actual signed level-q event hulls are accepted as nonterminal labels.
The terminal verifier checks both the fixed count cap and the complete reported
M_(q+1) product. Both are total predicates on all physical inputs and labels.
-/
namespace MonoidProduct.FixedHeight.GeneralTerminal
variable {q : ℕ}
open QuantumQueryComplexity
attribute [local instance] Classical.propDecidable

/-- Map finite signed event endpoints to their exact forced singleton states. -/
def finalHullLabel (q : ℕ) {n : ℕ} (e : SourceHull n) : GeneralBoundary.HullLabel (q+1) n :=
  (e.1,e.2.1,generalHullInput q e.2.2,generalHullOutput q e.2.2)

/-- Only a measured signed hull is mapped to a nonterminal output; NONE remains failure. -/
def finalHullOutput (q : ℕ) {n : ℕ} (e : Option (SourceHull n)) : GeneralBoundary.HullOutput (q+1) n :=
  e.map (fun e => Sum.inl (finalHullLabel q e))

/-- Only a measured non-overflow capped product is mapped to a terminal output. -/
def finalTerminalOutput (q : ℕ) {n : ℕ} (p : Option (DyckNF (q+1))) : GeneralBoundary.HullOutput (q+1) n :=
  p.map Sum.inr

/-- Exact total signed-hull verification, rejecting every other state-pair encoding. -/
noncomputable def finalHullValidity (q : ℕ) {n : ℕ} (p : GeneralBoundary.HullLabel (q+1) n) (x : Word n) : Bool :=
  if p.2.2.1 = generalHullInput q false ∧ p.2.2.2 = generalHullOutput q false then
    eventValid q p.1 p.2.1 false x
  else if p.2.2.1 = generalHullInput q true ∧ p.2.2.2 = generalHullOutput q true then
    eventValid q p.1 p.2.1 true x
  else false

/-- Every signed finite source label uses precisely its original exact event test. -/
theorem finalHullValidity_label {n : ℕ} (e : SourceHull n) (x : Word n) :
    finalHullValidity q (finalHullLabel q e) x = eventValid q e.1 e.2.1 e.2.2 x := by
  rcases e with ⟨i,j,b⟩
  cases b <;> norm_num [finalHullValidity,finalHullLabel,generalHullInput,generalHullOutput]

/-- The final validity flag retains actual signed-event checks and the exact bounded terminal. -/
noncomputable def finalValidity (q : ℕ) {n : ℕ} (M : ℕ) : GeneralBoundary.HullOutput (q+1) n → Word n → Bool
  | none, _ => false
  | some (.inl p), x => finalHullValidity q p x
  | some (.inr p), x => boundedTerminalValidity q M (M2.hostWindow n) p x

/-- Span-dependent hull charges and a full-window fixed-cap terminal charge. -/
noncomputable def finalValidityCost (F : NativeBlockFamily q) (D : LowerProductDual q) {n : ℕ} (M : ℕ) : GeneralBoundary.HullOutput (q+1) n → ℝ
  | none => 0
  | some (.inl p) => eventValidityConstant D*Real.sqrt (eventHullWidth p.1 p.2.1:ℝ)
  | some (.inr _) => 2*boundedTerminalConstant F D M*Real.sqrt (n:ℝ)

/-- All exact-validity charges are nonnegative. -/
theorem finalValidityCost_nonneg (F : NativeBlockFamily q) (D : LowerProductDual q) {n : ℕ} (M : ℕ) (o : GeneralBoundary.HullOutput (q+1) n) :
    0 ≤ finalValidityCost F D M o := by
  rcases o with _ | (p | p)
  · exact le_rfl
  · exact mul_nonneg (eventValidityConstant_pos D).le (Real.sqrt_nonneg _)
  · exact mul_nonneg (mul_nonneg (by norm_num) (boundedTerminalConstant_nonneg F D M)) (Real.sqrt_nonneg _)

/-- Exact signed-hull verification has root physical-span cost on every input. -/
theorem finalHullValidity_hasDual (D : LowerProductDual q) {n : ℕ} (p : GeneralBoundary.HullLabel (q+1) n) :
    HasDual (finalHullValidity q p)
      (eventValidityConstant D*Real.sqrt (eventHullWidth p.1 p.2.1:ℝ)) := by
  unfold finalHullValidity
  split_ifs
  · exact eventValid_hasDual D _ _ _
  · exact eventValid_hasDual D _ _ _
  · exact (hasDual_const (fun _ _ => rfl)).mono
      (mul_nonneg (eventValidityConstant_pos D).le (Real.sqrt_nonneg _))

/-- Every final measured output has an lower-height conditional exact physical validity dual. -/
theorem finalValidity_hasDual (hq : 0 < q) (F : NativeBlockFamily q) (D : LowerProductDual q) {n : ℕ} (M : ℕ) (o : GeneralBoundary.HullOutput (q+1) n) :
    HasDual (finalValidity q M o) (finalValidityCost F D M o) := by
  rcases o with _ | (p | p)
  · exact hasDual_const (fun _ _ => rfl)
  · exact finalHullValidity_hasDual D p
  · have h := boundedTerminalValidity_hasDual (n:=n) hq F D M (M2.hostWindow n) le_rfl p
    convert h.ofEq (g:=finalValidity q M (some (.inr p))) (fun _ => rfl) using 1
    simp [finalValidityCost,M2.hostWindow,M2.Window.length]

/-- A true measured signed event satisfies every concrete M_(q+1) recursive hull condition. -/
theorem finalHullLabel_outputValid {n : ℕ} (M : ℕ) (e : SourceHull n) (x : Word n)
    (he : IsEvent (M2.extendWord x) q e.event) :
    GeneralBoundary.hullOutputValid (finiteEventCount q) M x (some (.inl (finalHullLabel q e))) :=
  eventHullLabel_outputValid M x e.event he e.2.1.isLt

/-- Every accepted final label is supported by the existing concrete boundary recursion. -/
theorem finalValidity_sound {n : ℕ} (M : ℕ) (o : GeneralBoundary.HullOutput (q+1) n) (x : Word n)
    (ho : finalValidity q M o x = true) :
    GeneralBoundary.hullOutputValid (finiteEventCount q) M x o := by
  rcases o with _ | (p | p)
  · cases ho
  · change finalHullValidity q p x = true at ho
    unfold finalHullValidity at ho
    split_ifs at ho with hfalse htrue
    · have he := of_decide_eq_true ho
      have h := finalHullLabel_outputValid M (p.1,p.2.1,false) x he
      simpa only [finalHullLabel,← hfalse.1,← hfalse.2] using h
    · have he := of_decide_eq_true ho
      have h := finalHullLabel_outputValid M (p.1,p.2.1,true) x he
      simpa only [finalHullLabel,← htrue.1,← htrue.2] using h
  · have h := of_decide_eq_true ho
    change eventLevelCount q (M2.extendWord x) (M2.hostWindow n) < M ∧
      physicalProduct (q+1) (M2.extendWord x) (M2.hostWindow n) = p at h
    exact ⟨h.1,(GeneralBoundary.windowProduct_host x).symm.trans h.2⟩

/-- A family of actual finite PSD validity factors for all final measured labels. -/
theorem exists_finalValidityGrams (hq : 0 < q) (F : NativeBlockFamily q) (D : LowerProductDual q) (n M : ℕ) :
    ∃ V : GeneralBoundary.HullOutput (q+1) n → Matrix (GramIdxOn (Word n) (Fin n)) (GramIdxOn (Word n) (Fin n)) ℝ,
      (∀ o, (V o).PosSemidef) ∧
      (∀ o x y, gramROn id (V o) x y = if finalValidity q M o x = finalValidity q M o y then 0 else 1) ∧
      ∀ o side x, gramCostOn (V o) side x ≤ finalValidityCost F D M o := by
  classical
  choose V hV hR hC using fun o : GeneralBoundary.HullOutput (q+1) n =>
    MonoidProduct.Stock.PreparationOutput.exists_validityGram (finalValidity q M o)
      (finalValidity_hasDual hq F D M o)
  exact ⟨V,hV,hR,hC⟩

/-- A uniform root coefficient dominating every precise span-dependent charge. -/
noncomputable def finalValidityRootConstant (F : NativeBlockFamily q) (D : LowerProductDual q)
    (M : ℕ) : ℝ := eventValidityConstant D + 2 * boundedTerminalConstant F D M

/-- Every measured label has the same root cap, while its definition retains
its smaller physical-span charge for more precise expected-cost analysis. -/
theorem finalValidityCost_le_root (F : NativeBlockFamily q) (D : LowerProductDual q)
    {n : ℕ} (M : ℕ) (o : GeneralBoundary.HullOutput (q+1) n) :
    finalValidityCost F D M o ≤ finalValidityRootConstant F D M * Real.sqrt (n:ℝ) := by
  have he := (eventValidityConstant_pos D).le
  have ht := boundedTerminalConstant_nonneg F D M
  rcases o with _ | (p | p)
  · change 0 ≤ _
    unfold finalValidityRootConstant
    positivity
  · have hw : eventHullWidth p.1 p.2.1 ≤ n := by
      unfold eventHullWidth
      have := p.2.1.isLt
      omega
    have hh := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (show (eventHullWidth p.1 p.2.1:ℝ) ≤ n by exact_mod_cast hw)) he
    change eventValidityConstant D * _ ≤ _
    unfold finalValidityRootConstant
    nlinarith [mul_nonneg ht (Real.sqrt_nonneg (n:ℝ))]
  · change 2 * boundedTerminalConstant F D M * _ ≤ _
    unfold finalValidityRootConstant
    nlinarith [mul_nonneg he (Real.sqrt_nonneg (n:ℝ))]

/-- At a fixed count cap at most 512, exact final validation has coefficient
linear in the lower native preparation and product-dual coefficients. -/
theorem finalValidityRootConstant_le_fixed (F : NativeBlockFamily q) (D : LowerProductDual q)
    (M : ℕ) (hM : M ≤ 512) :
    finalValidityRootConstant F D M ≤
      (20 + 21200 * (5:ℝ)^512) * (F.coefficient + D.coefficient + 1) := by
  have ht := boundedTerminalConstant_le_fixed F D M hM
  have he : eventValidityConstant D ≤ 20 * (F.coefficient + D.coefficient + 1) := by
    unfold eventValidityConstant
    linarith [F.nonneg]
  unfold finalValidityRootConstant
  calc
    _ ≤ 20 * (F.coefficient + D.coefficient + 1) +
        2 * (10600 * (F.coefficient + D.coefficient + 1) * (5:ℝ)^512) :=
      add_le_add he (mul_le_mul_of_nonneg_left ht (by norm_num))
    _ = _ := by ring

/-- Expected exact validation charge for any normalized measured-label law.
The bound charges every label, including malformed or overflow outputs. -/
theorem finalValidity_expected_cost (F : NativeBlockFamily q) (D : LowerProductDual q)
    {n : ℕ} (M : ℕ) (w : GeneralBoundary.HullOutput (q+1) n → ℝ)
    (hw : ∀ o, 0 ≤ w o) (hsum : ∑ o, w o = 1) :
    (∑ o, w o * finalValidityCost F D M o) ≤
      finalValidityRootConstant F D M * Real.sqrt (n:ℝ) := by
  calc
    _ ≤ ∑ o, w o * (finalValidityRootConstant F D M * Real.sqrt (n:ℝ)) :=
      Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left
        (finalValidityCost_le_root F D M o) (hw o)
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Exact expected-charge decomposition retains the physical hull-span moment
and terminal probability separately, for count-envelope analysis in the sampler. -/
theorem finalValidity_expected_decomposition (F : NativeBlockFamily q) (D : LowerProductDual q)
    {n : ℕ} (M : ℕ) (w : GeneralBoundary.HullOutput (q+1) n → ℝ) :
    (∑ o, w o * finalValidityCost F D M o) =
      eventValidityConstant D *
        (∑ p : GeneralBoundary.HullLabel (q+1) n,
          w (some (.inl p)) * Real.sqrt (eventHullWidth p.1 p.2.1:ℝ)) +
      (2 * boundedTerminalConstant F D M * Real.sqrt (n:ℝ)) *
        (∑ p : DyckNF (q+1), w (some (.inr p))) := by
  simp only [Fintype.sum_option, Fintype.sum_sum_type, finalValidityCost,
    mul_zero, zero_add, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro p _ <;> ring

/-- Separate hull-span and terminal-mass estimates transport directly to the
expected physical validity charge without weakening their count envelopes. -/
theorem finalValidity_expected_of_moments (F : NativeBlockFamily q) (D : LowerProductDual q)
    {n : ℕ} (M : ℕ) (w : GeneralBoundary.HullOutput (q+1) n → ℝ) (H T : ℝ)
    (hH : (∑ p : GeneralBoundary.HullLabel (q+1) n,
      w (some (.inl p)) * Real.sqrt (eventHullWidth p.1 p.2.1:ℝ)) ≤ H)
    (hT : (∑ p : DyckNF (q+1), w (some (.inr p))) ≤ T) :
    (∑ o, w o * finalValidityCost F D M o) ≤
      eventValidityConstant D * H +
        (2 * boundedTerminalConstant F D M * Real.sqrt (n:ℝ)) * T := by
  rw [finalValidity_expected_decomposition]
  exact add_le_add (mul_le_mul_of_nonneg_left hH (eventValidityConstant_pos D).le)
    (mul_le_mul_of_nonneg_left hT (by positivity [boundedTerminalConstant_nonneg F D M]))

end MonoidProduct.FixedHeight.GeneralTerminal
