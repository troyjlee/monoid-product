import MonoidProduct.Dyck.FixedHeight.M3FinalSamplerCharge

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! # Exact first-NO terminal gating in the final M₃ sampler -/
namespace MonoidProduct.FixedHeight
open MonoidProduct.Infix.CappedQueryStopped
open MonoidProduct.Infix.CappedQueryStopped.Preparation
open MonoidProduct.M2 EligibleTwoPhysicalStage
attribute [local instance] Classical.decEq

/-- Injective embedding of bounded terminal products into the common final alphabet. -/
theorem m3FinalTerminalOutput_injective (n : ℕ) :
    Function.Injective (m3FinalTerminalOutput (n:=n)) :=
  Option.map_injective Sum.inr_injective

/-- Terminal relabeling preserves the actual capped evaluator's exact output law. -/
theorem m3FinalTerminal_prob (M n : ℕ) (x : Word n) (q : Option (DyckNF 3)) :
    (m3FinalTerminal M n).prob x (m3FinalTerminalOutput q) =
      (boundedTerminalPreparation (n:=n) M (hostWindow n) le_rfl).prob x q := by
  exact relabel_prob_of_injective _ _ (m3FinalTerminalOutput_injective n) x q

/-- A hull continuation cannot invent a full-product terminal label on an error path. -/
theorem m3FinalHulls_terminal_prob {n : ℕ}
    (P : Preparation (Fin n) LazyLetter (Option (SourceHull n))) (x : Word n) (q : DyckNF 3) :
    (m3FinalHulls P).prob x (some (.inr q)) = 0 := by
  classical
  rw [m3FinalHulls,relabel_prob]
  apply Finset.sum_eq_zero
  intro o _
  cases o <;> simp [m3FinalHullOutput]

/-- A terminal label can occur only at measured stop index zero. In particular,
missing sampled hulls and finite schedule exhaustion never invoke a terminal. -/
theorem m3FinalFinish_terminal_prob {n t : ℕ} (M : ℕ)
    (hulls : Fin t → Preparation (Fin n) LazyLetter (Option (SourceHull n)))
    (i : Fin (t+1)) (x : Word n) (q : DyckNF 3) :
    (m3FinalFinish M hulls i).prob x (some (.inr q)) =
      if i.val = 0 then (m3FinalTerminal M n).prob x (some (.inr q)) else 0 := by
  rw [m3FinalFinish]
  split_ifs
  · rfl
  · exact m3FinalHulls_terminal_prob _ x q
  · simp [pure_prob]

/-- The total sampler's terminal probability is exactly the actual first-NO mass
multiplied by the native terminal probability, with no independent success bound. -/
theorem m3FinalSampler_terminal_prob {n : ℕ} (M : ℕ) (F : EligibleTwoDetectorFamily)
    (p : Parameters n) (D : ℕ)
    (hulls : Fin (p.scaleDepth D) → Preparation (Fin n) LazyLetter (Option (SourceHull n)))
    (x : Word n) (q : DyckNF 3) :
    (m3FinalSampler M F p D hulls).prob x (some (.inr q)) =
      (boundedScalePreparation F p D).prob x 0*(m3FinalTerminal M n).prob x (some (.inr q)) := by
  classical
  rw [m3FinalSampler_prob]
  simp_rw [m3FinalFinish_terminal_prob]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    have hv : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [hv]
  · simp

/-- The actual event used to purify final labels: exact validity and recursive progress. -/
def m3FinalGood {n : ℕ} (M : ℕ) (x : Word n) (o : M3.HullOutput n) : Prop :=
  m3FinalValidity M o x = true ∧ M3.HullProgress (finiteEventCount 2) M x o

/-- Below the fixed count cap, the native terminal returns the actual complete
M₃ product with its unconditional 15/16 success guarantee. -/
theorem m3FinalTerminal_correct (M n : ℕ) (x : Word n)
    (hsmall : finiteEventCount 2 x < M) :
    1-(1/16:ℝ) ≤ (m3FinalTerminal M n).prob x (some (.inr (lazyProduct 3 n x))) := by
  have h := boundedTerminalPreparation_small (n:=n) M (hostWindow n) le_rfl x hsmall
  have hp : physicalProduct 3 (extendWord x) (hostWindow n) = lazyProduct 3 n x :=
    M3.windowProduct_host x
  rw [hp] at h
  exact h.trans_eq (m3FinalTerminal_prob M n x (some (lazyProduct 3 n x))).symm

/-- Every small-count input has at least 15/16 actual valid-and-progress mass in
the terminal branch; terminals have zero continuation by definition. -/
theorem m3FinalTerminal_good_mass (M n : ℕ) (x : Word n)
    (hsmall : finiteEventCount 2 x < M) :
    1-(1/16:ℝ) ≤ prepEventMass (m3FinalTerminal M n) x (m3FinalGood M x) := by
  apply (m3FinalTerminal_correct M n x hsmall).trans
  apply prepEventMass_ge_label
  refine ⟨?_,True.intro⟩
  change decide (levelTwoCount (extendWord x) (hostWindow n) < M ∧
    physicalProduct 3 (extendWord x) (hostWindow n) = lazyProduct 3 n x) = true
  exact decide_eq_true ⟨hsmall,M3.windowProduct_host x⟩

/-- Conditional good mass is averaged over the real measured stopping law. -/
theorem m3FinalSampler_good_mass {n : ℕ} (M : ℕ) (F : EligibleTwoDetectorFamily)
    (p : Parameters n) (D : ℕ)
    (hulls : Fin (p.scaleDepth D) → Preparation (Fin n) LazyLetter (Option (SourceHull n)))
    (x : Word n) : prepEventMass (m3FinalSampler M F p D hulls) x (m3FinalGood M x) =
      ∑ i, (boundedScalePreparation F p D).prob x i*
        prepEventMass (m3FinalFinish M hulls i) x (m3FinalGood M x) := by
  rw [m3FinalSampler,prepEventMass_relabel,m3FinalSamplerHistory,prepEventMass_bind]
  apply Finset.sum_congr rfl
  intro i _
  rw [prepEventMass_relabel]

/-- The first NO alone supplies its actual probability times terminal success on
small-count inputs, irrespective of all other hull-branch outcomes. -/
theorem m3FinalSampler_good_mass_terminal {n : ℕ} (M : ℕ) (F : EligibleTwoDetectorFamily)
    (p : Parameters n) (D : ℕ)
    (hulls : Fin (p.scaleDepth D) → Preparation (Fin n) LazyLetter (Option (SourceHull n)))
    (x : Word n) (hsmall : finiteEventCount 2 x < M) :
    (boundedScalePreparation F p D).prob x 0*(1-(1/16:ℝ)) ≤
      prepEventMass (m3FinalSampler M F p D hulls) x (m3FinalGood M x) := by
  rw [m3FinalSampler_good_mass]
  have h := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun i => (boundedScalePreparation F p D).prob x i*
      prepEventMass (m3FinalFinish M hulls i) x (m3FinalGood M x))
    (fun i _ => mul_nonneg ((boundedScalePreparation F p D).prob_nonneg x i)
      (prepEventMass_bounds _ _ _).1) (Finset.mem_univ 0)
  apply le_trans ?_ h
  simp only [m3FinalFinish,Fin.val_zero,if_pos rfl]
  exact mul_le_mul_of_nonneg_left (m3FinalTerminal_good_mass M n x hsmall)
    ((boundedScalePreparation F p D).prob_nonneg x 0)

end MonoidProduct.FixedHeight
